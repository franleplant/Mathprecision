//! The public exact real number type.

use crate::algebraic::Alg;
use crate::cr::CR;
use crate::field::Frac;
use crate::float;
use crate::gens::{self, GenId};
use crate::poly;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Pow, Signed, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::str::FromStr;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

/// Errors reported by fallible operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The divisor is exactly zero.
    DivisionByZero,
    /// Argument outside the (real) domain of the function.
    Domain(&'static str),
    /// The value involves uncertified generators (e.g. `ln(1 + π)`) and could
    /// not be separated from zero within the configured precision limit.
    Undecidable,
    /// Malformed input to [`Real::from_str`].
    Parse,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DivisionByZero => write!(f, "division by zero"),
            Self::Domain(s) => write!(f, "domain error: {s}"),
            Self::Undecidable => write!(f, "comparison undecidable for uncertified value within precision limit"),
            Self::Parse => write!(f, "could not parse number"),
        }
    }
}
impl std::error::Error for Error {}

/// An exact real number.
///
/// Each value carries a canonical symbolic form (an element of a field of
/// rational functions in algebraically independent transcendental generators
/// over the real algebraic numbers) and a lazily-evaluated arbitrary-precision
/// approximation.  The symbolic form decides equality exactly; the
/// approximation then determines signs and digits, and is guaranteed to
/// succeed for certified values (see crate docs).
/// Deferred computation of a canonical symbolic form.
type Thunk = Box<dyn FnOnce() -> Frac + Send>;

/// The symbolic form of a [`Real`], computed on first use.
struct Sym {
    cell: OnceLock<Arc<Frac>>,
    thunk: Mutex<Option<Thunk>>,
}

/// Largest decimal exponent accepted by the parser.
pub const MAX_DECIMAL_EXPONENT: u64 = 1_000_000;

/// Largest `|e|` accepted by [`Real::powi`] for a general base.
pub const MAX_POWI_EXPONENT: u64 = 1 << 24;

/// Lazy chains longer than this are forced (bounds recursion depth both of
/// symbolic forcing and of approximation evaluation).
const MAX_LAZY_DEPTH: u32 = 1000;

/// Largest cost (see `Real::binary`) for which a field operation is computed
/// exactly.
const MAX_FIELD_OP_COST: usize = 250_000;

/// Precision (bits) of the cheap numerical sign test tried before any
/// symbolic work.
const QUICK_SIGN_BITS: i64 = 128;

/// An exact real number.
///
/// Every value carries a lazily refined approximation; its canonical symbolic
/// form is only built when an exact answer needs it (a comparison that the
/// approximation cannot separate, an equality test, or an inspection method).
#[derive(Clone)]
pub struct Real {
    s: Arc<Sym>,
    cr: CR,
    depth: u32,
    /// Built from rationals by field operations only (so the symbolic form is
    /// cheap to compute and rational).
    rat: bool,
}

/// Result type of the fallible operations of [`Real`].
pub type Result<T> = std::result::Result<T, Error>;

/// `-uncertified_limit()` as a precision exponent, saturating at `-i64::MAX`.
fn neg_limit() -> i64 {
    -i64::try_from(crate::uncertified_limit()).unwrap_or(i64::MAX)
}

/// The sign of `c1·m1 / (c2·m2)` when numerator and denominator are single
/// terms over positive generators (e.g. `exp(x)`, `π^2/3`): structural, with
/// no numerical work.
fn monomial_sign(f: &Frac) -> Option<i32> {
    let (m1, c1) = f.num.single_term()?;
    let (m2, c2) = f.den.single_term()?;
    let positive = m1.0.iter().chain(&m2.0).all(|(g, _)| gens::info(*g).positive);
    positive.then(|| c1.signum() * c2.signum())
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

impl Real {
    /// A value whose (already canonical) symbolic form is known.
    fn eager(f: Frac, cr: CR) -> Self {
        let cr = f.as_constant().map_or(cr, |c| c.cr());
        let rat = f.as_constant().is_some_and(|c| c.as_rational().is_some());
        let cell = OnceLock::new();
        let _ = cell.set(Arc::new(f));
        Self { s: Arc::new(Sym { cell, thunk: Mutex::new(None) }), cr, depth: 0, rat }
    }

    /// A value whose symbolic form is computed by `thunk` when first needed.
    fn lazy(cr: CR, depth: u32, rat: bool, thunk: impl FnOnce() -> Frac + Send + 'static) -> Self {
        if depth > MAX_LAZY_DEPTH {
            // Force now and restart the chain from a shallow approximation.
            let f = gens::simplify(thunk());
            let cr = gens::frac_cr(&f);
            return Self::eager(f, cr);
        }
        let s = Sym { cell: OnceLock::new(), thunk: Mutex::new(Some(Box::new(thunk))) };
        Self { s: Arc::new(s), cr, depth, rat }
    }

    /// The canonical symbolic form (computed on first use).
    fn f(&self) -> &Frac {
        if self.depth > crate::DEEP_RECURSION && !crate::on_big_stack() && self.s.cell.get().is_none() {
            crate::with_big_stack(|| {
                self.f();
            });
        }
        self.s.cell.get_or_init(|| {
            let thunk = self.s.thunk.lock().unwrap_or_else(PoisonError::into_inner).take();
            // The thunk is only missing if an earlier attempt to compute the
            // symbolic form panicked (the cell is then still empty).
            let thunk = thunk.expect("computing the symbolic form panicked earlier");
            Arc::new(gens::simplify(thunk()))
        })
    }

    fn from_alg(a: Alg) -> Self {
        let cr = a.cr();
        Self::eager(Frac::constant(a), cr)
    }

    fn from_gen(g: GenId) -> Self {
        let cr = gens::info(g).cr.clone();
        Self::eager(Frac::generator(g), cr)
    }

    /// A lazy unary operation; `field` says whether it maps rationals to
    /// rationals (negation, integer powers).
    fn unary(&self, cr: CR, field: bool, op: impl FnOnce(&Frac) -> Frac + Send + 'static) -> Self {
        let a = self.clone();
        Self::lazy(cr, self.depth + 1, field && self.rat, move || op(a.f()))
    }

    /// A lazy field operation (`+ - * /`).
    ///
    /// The exact result is computed only while its cost stays within
    /// [`MAX_FIELD_OP_COST`]: the sum of the operands' term counts for an
    /// `additive` operation on two polynomials (linear work), else their
    /// product.  Beyond that the result becomes a fresh *uncertified*
    /// generator carrying its numeric value.  That keeps every operation
    /// bounded at the price of possibly `Undecidable` comparisons for such
    /// huge expressions, and is sound.
    fn binary(&self, o: &Self, cr: CR, additive: bool, op: impl FnOnce(&Frac, &Frac) -> Frac + Send + 'static) -> Self {
        let (a, b) = (self.clone(), o.clone());
        let rcr = cr.clone();
        Self::lazy(cr, self.depth.max(o.depth) + 1, self.rat && o.rat, move || {
            let (fa, fb) = (a.f(), b.f());
            let cost = if additive && fa.as_poly().is_some() && fb.as_poly().is_some() {
                fa.size().saturating_add(fb.size())
            } else {
                fa.size().saturating_mul(fb.size())
            };
            if cost > MAX_FIELD_OP_COST {
                return Frac::generator(gens::fresh_opaque(rcr));
            }
            op(fa, fb)
        })
    }

    // ----- constructors ---------------------------------------------------

    /// The number 0.
    #[must_use]
    pub fn zero() -> Self {
        Self::from(0)
    }
    /// The number 1.
    #[must_use]
    pub fn one() -> Self {
        Self::from(1)
    }
    /// The rational number `n / d`.
    ///
    /// # Panics
    ///
    /// Panics if `d` is zero.
    #[must_use]
    pub fn rational(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Self {
        let d = d.into();
        assert!(!d.is_zero(), "zero denominator");
        Self::from(BigRational::new(n.into(), d))
    }
    /// π.
    #[must_use]
    pub fn pi() -> Self {
        Self::from_gen(gens::pi())
    }
    /// τ = 2π.
    #[must_use]
    pub fn tau() -> Self {
        Self::pi() * Self::from(2)
    }
    /// Euler's number e.
    #[must_use]
    pub fn e() -> Self {
        Self::one().exp()
    }
    /// The exact value of a finite `f64` (`None` for NaN/infinity).
    #[must_use]
    pub fn from_f64(v: f64) -> Option<Self> {
        if !v.is_finite() {
            return None;
        }
        let bits = v.to_bits();
        let neg = bits >> 63 == 1;
        let ex = ((bits >> 52) & 0x7ff).cast_signed(); // 11-bit field: exact
        let frac = bits & ((1u64 << 52) - 1);
        let (m, e) = if ex == 0 { (frac, -1074) } else { (frac | (1u64 << 52), ex - 1075) };
        let m = if neg { -BigInt::from(m) } else { BigInt::from(m) };
        Some(Self::from(dy(&m, e)))
    }
    /// All real roots of the integer polynomial `c[0] + c[1] x + ...`, sorted.
    #[must_use]
    pub fn roots_of_poly(coeffs: &[BigInt]) -> Vec<Self> {
        Alg::roots_of(&poly::trim(coeffs.to_vec())).into_iter().map(Self::from_alg).collect()
    }
    /// All real roots of `c[0] + c[1] x + ...`, sorted.
    #[must_use]
    pub fn roots_of(coeffs: &[i64]) -> Vec<Self> {
        Self::roots_of_poly(&coeffs.iter().map(|&c| BigInt::from(c)).collect::<Vec<_>>())
    }

    // ----- inspection -----------------------------------------------------

    /// The canonical symbolic form, e.g. `"2·π + log(2)"`.
    #[must_use]
    pub fn symbolic(&self) -> String {
        self.f().to_string()
    }
    /// Whether every generator is certified algebraically independent
    /// (then all comparisons are decided).
    #[must_use]
    pub fn is_certified(&self) -> bool {
        self.f().is_certified()
    }
    /// Exactly zero?
    ///
    /// # Panics
    ///
    /// Panics if undecidable (uncertified values only); see [`Real::try_is_zero`].
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.try_is_zero().expect("zero test undecidable")
    }
    /// Exactly zero?  A formally zero value is zero; otherwise the sign is
    /// decided as in [`Real::try_signum`].
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] for an uncertified value that could not be
    /// separated from zero.
    pub fn try_is_zero(&self) -> Result<bool> {
        Ok(self.try_signum()? == 0)
    }
    /// If the number is rational, returns it.
    ///
    /// Exact for certified values (`None` then means irrational).  For
    /// uncertified values `None` only means "not formally rational": a value
    /// such as `ln(1+π) + ln(1-π+π²) - ln(1+π³)` is zero but is not recognized as such.
    #[must_use]
    pub fn to_rational(&self) -> Option<BigRational> {
        self.f().as_constant()?.as_rational().cloned()
    }
    /// Whether the number is rational.
    #[must_use]
    pub fn is_rational(&self) -> bool {
        self.to_rational().is_some()
    }
    /// Whether the number is known to be algebraic (a constant of the field).
    /// For certified values this is exact: non-constant certified values are
    /// transcendental (under Schanuel's conjecture).  For uncertified values
    /// `false` only means "not formally algebraic".
    #[must_use]
    pub fn is_algebraic(&self) -> bool {
        self.f().as_constant().is_some()
    }
    /// For algebraic numbers: a square-free integer polynomial having it as a root.
    #[must_use]
    pub fn algebraic_polynomial(&self) -> Option<Vec<BigInt>> {
        Some(self.f().as_constant()?.poly())
    }
    /// An approximation `a` with `|self - a| < 2^-bits`.
    ///
    /// # Panics
    ///
    /// Panics if `self` contains `exp` of an argument of about 1e15 or more
    /// (see [`Real::is_huge`]).
    #[must_use]
    pub fn approx(&self, bits: u32) -> BigRational {
        self.cr.approx_rational(-i64::from(bits))
    }

    /// Whether `self` contains `exp` of an argument too large to approximate
    /// (about 1e15 or more).  Such values are still compared, rounded and
    /// printed exactly when their symbolic form decides the answer (e.g.
    /// `exp(1e16) - exp(1e16)` is exactly 0); otherwise those operations
    /// return [`Error::Undecidable`] and [`Real::approx`] panics.
    #[must_use]
    pub fn is_huge(&self) -> bool {
        self.cr.is_huge()
    }

    // ----- comparison -----------------------------------------------------

    /// Exact sign (-1, 0 or 1).
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if `self` is uncertified and could not be
    /// separated from zero within [`crate::uncertified_limit`].
    pub fn try_signum(&self) -> Result<i32> {
        // Cheap and rigorous: most signs are settled by a modest approximation,
        // without building the symbolic form at all.
        // Numbers containing exp of a huge argument cannot be approximated;
        // only the symbolic tests below apply to them.
        let huge = self.cr.is_huge();
        if !huge && let Some(s) = self.cr.sign_limited(-QUICK_SIGN_BITS).filter(|s| *s != 0) {
            return Ok(s);
        }
        if self.f().is_zero() {
            return Ok(0);
        }
        if let Some(s) = monomial_sign(self.f()) {
            return Ok(s);
        }
        if let Some(c) = self.f().as_constant() {
            return Ok(c.signum());
        }
        if huge {
            return Err(Error::Undecidable);
        }
        if self.f().is_certified() {
            return Ok(self.cr.sign_nonzero());
        }
        self.cr.sign_limited(neg_limit()).ok_or(Error::Undecidable)
    }
    /// Exact sign (-1, 0 or 1).
    ///
    /// # Panics
    ///
    /// Panics if the sign is undecidable (uncertified values only); see
    /// [`Real::try_signum`].
    #[must_use]
    pub fn signum(&self) -> i32 {
        self.try_signum().expect("sign undecidable")
    }
    /// Exact comparison.
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if `self - o` is uncertified and could not be
    /// separated from zero.
    pub fn try_cmp(&self, o: &Self) -> Result<Ordering> {
        Ok((self - o).try_signum()?.cmp(&0))
    }
    /// Exact comparison.
    ///
    /// # Panics
    ///
    /// Panics if the comparison is undecidable (uncertified values only); see
    /// [`Real::try_cmp`].
    #[must_use]
    pub fn cmp_exact(&self, o: &Self) -> Ordering {
        self.try_cmp(o).expect("comparison undecidable")
    }
    /// Exact equality test.
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if `self - o` is uncertified and could not be
    /// separated from zero.
    pub fn try_eq(&self, o: &Self) -> Result<bool> {
        Ok(self.try_cmp(o)? == Ordering::Equal)
    }
    /// Absolute value.
    ///
    /// # Panics
    ///
    /// Panics if the sign is undecidable (uncertified values only).
    #[must_use]
    pub fn abs(&self) -> Self {
        self.try_abs().expect("sign undecidable")
    }
    /// Absolute value; errors only if the sign is undecidable.
    fn try_abs(&self) -> Result<Self> {
        Ok(if self.try_signum()? < 0 { -self } else { self.clone() })
    }
    /// The larger of `self` and `o`.
    ///
    /// # Panics
    ///
    /// Panics if the comparison is undecidable (uncertified values only).
    #[must_use]
    pub fn max(&self, o: &Self) -> Self {
        if self.cmp_exact(o) == Ordering::Less { o.clone() } else { self.clone() }
    }
    /// The smaller of `self` and `o`.
    ///
    /// # Panics
    ///
    /// Panics if the comparison is undecidable (uncertified values only).
    #[must_use]
    pub fn min(&self, o: &Self) -> Self {
        if self.cmp_exact(o) == Ordering::Greater { o.clone() } else { self.clone() }
    }

    /// Exact floor.
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if `self` is uncertified and too close to an
    /// integer to decide within the precision limit.
    pub fn try_floor(&self) -> Result<BigInt> {
        if self.cr.is_huge() {
            return self.to_rational().map(|r| r.floor().to_integer()).ok_or(Error::Undecidable);
        }
        let a = self.cr.appr(-4);
        let mut k = num_integer::Integer::div_floor(&a, &BigInt::from(16));
        loop {
            let kr = Self::from(k.clone());
            if (self - &kr).try_signum()? < 0 {
                k -= 1;
                continue;
            }
            if (self - &(kr + Self::one())).try_signum()? >= 0 {
                k += 1;
                continue;
            }
            return Ok(k);
        }
    }
    /// Exact floor.
    ///
    /// # Panics
    ///
    /// Panics if undecidable (uncertified values only); see [`Real::try_floor`].
    #[must_use]
    pub fn floor(&self) -> BigInt {
        self.try_floor().expect("undecidable")
    }
    /// Exact ceiling.
    ///
    /// # Panics
    ///
    /// Panics if undecidable (uncertified values only); see [`Real::try_floor`].
    #[must_use]
    pub fn ceil(&self) -> BigInt {
        -(-self).floor()
    }

    /// Integer part (rounding toward zero).
    ///
    /// # Errors
    ///
    /// As [`Real::try_floor`].
    pub fn try_trunc(&self) -> Result<BigInt> {
        if self.try_signum()? >= 0 { self.try_floor() } else { Ok(-(-self).try_floor()?) }
    }
    /// Nearest integer, ties away from zero (like `f64::round`).
    ///
    /// # Errors
    ///
    /// As [`Real::try_floor`].
    pub fn try_round(&self) -> Result<BigInt> {
        let half = Self::from(rat(1, 2));
        if self.try_signum()? >= 0 { (self + half).try_floor() } else { Ok(-(-self + half).try_floor()?) }
    }
    /// Nearest integer, ties to even.
    ///
    /// # Errors
    ///
    /// As [`Real::try_floor`].
    pub fn try_round_half_even(&self) -> Result<BigInt> {
        self.round_scaled(&BigInt::one())
    }
    /// Integer part (rounding toward zero).
    ///
    /// # Panics
    ///
    /// Panics if undecidable (uncertified values only); see [`Real::try_trunc`].
    #[must_use]
    pub fn trunc(&self) -> BigInt {
        self.try_trunc().expect("undecidable")
    }
    /// Nearest integer, ties away from zero.
    ///
    /// # Panics
    ///
    /// Panics if undecidable (uncertified values only); see [`Real::try_round`].
    #[must_use]
    pub fn round(&self) -> BigInt {
        self.try_round().expect("undecidable")
    }
    /// Fractional part `self - trunc(self)` (same sign as `self`).
    ///
    /// # Panics
    ///
    /// Panics if undecidable (uncertified values only).
    #[must_use]
    pub fn fract(&self) -> Self {
        self - Self::from(self.trunc())
    }

    // ----- arithmetic -----------------------------------------------------

    /// Exact division `self / o`.
    ///
    /// # Errors
    ///
    /// [`Error::DivisionByZero`] if `o` is zero; [`Error::Undecidable`] if `o`
    /// is uncertified and could not be separated from zero.
    pub fn checked_div(&self, o: &Self) -> Result<Self> {
        // Decide that the divisor is non-zero (numerically when possible).
        if o.try_signum()? == 0 {
            return Err(Error::DivisionByZero);
        }
        Ok(self.binary(o, self.cr.div(&o.cr), false, Frac::div))
    }
    /// The reciprocal `1 / self`.
    ///
    /// # Errors
    ///
    /// As [`Real::checked_div`] with divisor `self`.
    pub fn recip(&self) -> Result<Self> {
        Self::one().checked_div(self)
    }
    /// Integer power (negative exponents require a non-zero base).
    ///
    /// # Errors
    ///
    /// For `e < 0`: as [`Real::recip`]. [`Error::Domain`] if `|e|` exceeds
    /// [`MAX_POWI_EXPONENT`] (exact powers of that size would not fit in
    /// memory), unless the base is exactly `0`, `1` or `-1`.
    pub fn powi(&self, e: i64) -> Result<Self> {
        if e.unsigned_abs() > MAX_POWI_EXPONENT {
            // (error path only, so forcing the symbolic form here is fine)
            let small = self.to_rational().is_some_and(|q| q.is_zero() || q.abs().is_one());
            if !small {
                return Err(Error::Domain("exponent too large"));
            }
            let q = self.to_rational().unwrap_or_default();
            return Ok(if q.is_zero() {
                if e < 0 {
                    return Err(Error::DivisionByZero);
                }
                Self::zero()
            } else if q.is_negative() && e % 2 != 0 {
                -Self::one()
            } else {
                Self::one()
            });
        }
        if e < 0 {
            let n = e.checked_neg().ok_or(Error::Domain("exponent too large"))?;
            return self.recip()?.powi(n);
        }
        Ok(self.unary(self.cr.powi(e), true, move |f| f.powi(e)))
    }

    /// The real `n`-th root (n >= 1). Even roots require `self >= 0`.
    ///
    /// # Errors
    ///
    /// [`Error::Domain`] for an even root of a negative number;
    /// [`Error::Undecidable`] if the sign of `self` is undecidable.
    ///
    /// # Panics
    ///
    /// Panics if `n == 0`.
    pub fn nth_root(&self, n: u32) -> Result<Self> {
        assert!(n >= 1);
        if n == 1 {
            return Ok(self.clone());
        }
        let s = self.try_signum()?;
        if s == 0 {
            return Ok(Self::zero());
        }
        if s < 0 {
            if n.is_multiple_of(2) {
                return Err(Error::Domain("even root of a negative number"));
            }
            return Ok(-(-self).nth_root(n)?);
        }
        let cr = if n == 2 { self.cr.sqrt() } else { self.cr.ln().mul(&CR::from_rational(rat(1, i64::from(n)))).exp() };
        let rcr = cr.clone();
        Ok(self.unary(cr, false, move |f| {
            f.as_constant().map_or_else(
                || gens::root_frac(f, n, Some(rcr)),
                |c| Frac::constant(c.nth_root(n).expect("positive algebraic numbers have real roots")),
            )
        }))
    }
    /// The non-negative square root.
    ///
    /// # Errors
    ///
    /// As [`Real::nth_root`] with `n = 2`.
    pub fn sqrt(&self) -> Result<Self> {
        self.nth_root(2)
    }
    /// The real cube root.
    ///
    /// # Panics
    ///
    /// Panics if the sign of `self` is undecidable (uncertified values only).
    #[must_use]
    pub fn cbrt(&self) -> Self {
        self.nth_root(3).expect("cube root is total")
    }
    /// `self^q` for a rational exponent `q = a/b`: `(self^(1/b))^a`.
    ///
    /// # Errors
    ///
    /// [`Error::Domain`] if `b` does not fit in `u32` or `a` in `i64`, and
    /// otherwise as [`Real::nth_root`] and [`Real::powi`].
    pub fn pow_rational(&self, q: &BigRational) -> Result<Self> {
        let b = q.denom().to_u32().ok_or(Error::Domain("exponent denominator too large"))?;
        let a = q.numer().to_i64().ok_or(Error::Domain("exponent numerator too large"))?;
        self.nth_root(b)?.powi(a)
    }
    /// `self^y`.  Rational `y` uses [`Real::pow_rational`]; otherwise requires `self > 0`.
    ///
    /// # Errors
    ///
    /// As [`Real::pow_rational`] for rational `y`, otherwise as [`Real::ln`].
    pub fn pow(&self, y: &Self) -> Result<Self> {
        if let Some(q) = y.to_rational() {
            return self.pow_rational(&q);
        }
        Ok((y * &self.ln()?).exp())
    }

    /// The exponential function `e^self`.
    #[must_use]
    pub fn exp(&self) -> Self {
        let cr = self.cr.exp();
        let rcr = cr.clone();
        self.unary(cr, false, move |f| gens::exp_frac(f, &rcr))
    }
    /// Natural logarithm (requires `self > 0`).
    ///
    /// # Errors
    ///
    /// [`Error::Domain`] if `self <= 0`; [`Error::Undecidable`] if the sign of
    /// `self` is undecidable.
    pub fn ln(&self) -> Result<Self> {
        if self.try_signum()? <= 0 {
            return Err(Error::Domain("logarithm of a non-positive number"));
        }
        let cr = self.cr.ln();
        let rcr = cr.clone();
        Ok(self.unary(cr, false, move |f| gens::ln_frac(f, &rcr)))
    }
    /// Logarithm in base `b`.
    ///
    /// # Errors
    ///
    /// As [`Real::ln`] for `self` and `b`; [`Error::DivisionByZero`] if `b == 1`,
    /// or [`Error::Undecidable`] if `ln(b)` cannot be separated from zero.
    pub fn log(&self, b: &Self) -> Result<Self> {
        self.ln()?.checked_div(&b.ln()?)
    }
    /// Logarithm in base 2.
    ///
    /// # Errors
    ///
    /// As [`Real::ln`].
    pub fn log2(&self) -> Result<Self> {
        self.log(&Self::from(2))
    }
    /// Logarithm in base 10.
    ///
    /// # Errors
    ///
    /// As [`Real::ln`].
    pub fn log10(&self) -> Result<Self> {
        self.log(&Self::from(10))
    }

    /// Cosine.
    #[must_use]
    pub fn cos(&self) -> Self {
        let cr = self.cr.cos();
        let rcr = cr.clone();
        self.unary(cr, false, move |f| match gens::trig_frac(f) {
            Some((c, _)) => c,
            None => Frac::generator(gens::opaque("cos", 0, f, rcr)),
        })
    }
    /// Sine.
    #[must_use]
    pub fn sin(&self) -> Self {
        let cr = self.cr.sin();
        let rcr = cr.clone();
        self.unary(cr, false, move |f| match gens::trig_frac(f) {
            Some((_, s)) => s,
            None => Frac::generator(gens::opaque("sin", 0, f, rcr)),
        })
    }
    /// Tangent.
    ///
    /// # Errors
    ///
    /// As [`Real::checked_div`] with divisor `cos(self)`.
    pub fn tan(&self) -> Result<Self> {
        self.sin().checked_div(&self.cos())
    }
    /// Arctangent, in `(-π/2, π/2)`.
    #[must_use]
    pub fn atan(&self) -> Self {
        let cr = self.cr.atan();
        let (x, rcr) = (self.clone(), cr.clone());
        self.unary(cr, false, move |f| {
            if f.is_zero() {
                return Frac::int(0);
            }
            if let Some(c) = f.as_constant().filter(|c| c.as_rational().is_none()) {
                // atan of an irrational algebraic number is a rational multiple of
                // π only in special cases; find a candidate numerically and verify.
                let approx = x.cr.atan().div(&CR::pi()).approx_rational(-60);
                let eps = BigRational::new(BigInt::one(), BigInt::one() << 50usize);
                let q = crate::algebraic::simplest_between(&(&approx - &eps), &(&approx + &eps));
                if *q.denom() <= BigInt::from(120) {
                    let (sa, ca) = (Alg::cos_pi(&(rat(1, 2) - q.clone())), Alg::cos_pi(&q));
                    if sa.eq_exact(&c.mul(&ca)) {
                        return (Self::pi() * Self::from(q)).f().clone();
                    }
                }
            }
            gens::atan_frac(f, &rcr)
        })
    }
    /// Four-quadrant arctangent of `self / x` (`self` is `y`), in `(-π, π]`;
    /// `atan2(0, 0) = 0`.
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if a needed sign is undecidable (uncertified
    /// values only).
    pub fn atan2(&self, x: &Self) -> Result<Self> {
        let (sy, sx) = (self.try_signum()?, x.try_signum()?);
        Ok(match (sx, sy) {
            (0, 0) => Self::zero(),
            (0, s) => Self::pi() * Self::from(rat(i64::from(s), 2)),
            (1, _) => self.checked_div(x)?.atan(),
            (_, s) => self.checked_div(x)?.atan() + if s >= 0 { Self::pi() } else { -Self::pi() },
        })
    }
    /// `sqrt(self² + o²)`.
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if the sign of the sum is undecidable
    /// (uncertified values only).
    pub fn hypot(&self, o: &Self) -> Result<Self> {
        (self * self + o * o).sqrt()
    }
    /// `(sin self, cos self)`.
    #[must_use]
    pub fn sin_cos(&self) -> (Self, Self) {
        (self.sin(), self.cos())
    }
    /// `2^self`.
    #[must_use]
    pub fn exp2(&self) -> Self {
        let two = BigRational::from_integer(BigInt::from(2));
        let ln2 = Self::eager(gens::ln_rational(&two), CR::ln2());
        (self * ln2).exp()
    }
    /// `e^self - 1` (exact, so no cancellation concerns).
    #[must_use]
    pub fn exp_m1(&self) -> Self {
        self.exp() - Self::one()
    }
    /// `ln(1 + self)`.
    ///
    /// # Errors
    ///
    /// As [`Real::ln`] for `1 + self`.
    pub fn ln_1p(&self) -> Result<Self> {
        (self + Self::one()).ln()
    }
    /// Degrees to radians.
    #[must_use]
    pub fn to_radians(&self) -> Self {
        self * Self::pi() / Self::from(180)
    }
    /// Radians to degrees.
    #[must_use]
    pub fn to_degrees(&self) -> Self {
        self * Self::from(180) / Self::pi()
    }

    /// Arcsine, in `[-π/2, π/2]`.
    ///
    /// # Errors
    ///
    /// [`Error::Domain`] if `|self| > 1`; [`Error::Undecidable`] if a needed
    /// comparison is undecidable (uncertified values only).
    pub fn asin(&self) -> Result<Self> {
        let one = Self::one();
        match self.try_abs()?.try_cmp(&one)? {
            Ordering::Greater => Err(Error::Domain("asin argument outside [-1, 1]")),
            Ordering::Equal => Ok(Self::pi() * Self::from(rat(i64::from(self.try_signum()?), 2))),
            Ordering::Less => Ok((self.checked_div(&(one - self * self).sqrt()?)?).atan()),
        }
    }
    /// Arccosine, in `[0, π]`.
    ///
    /// # Errors
    ///
    /// As [`Real::asin`].
    pub fn acos(&self) -> Result<Self> {
        Ok(Self::pi() * Self::from(rat(1, 2)) - self.asin()?)
    }
    /// Hyperbolic sine.
    ///
    /// # Panics
    ///
    /// Panics if `self` is uncertified and the sign of `e^self` cannot be
    /// decided within the precision limit (only for huge `|self|`).
    #[must_use]
    pub fn sinh(&self) -> Self {
        let e = self.exp();
        (e.clone() - e.recip().unwrap()) * Self::from(rat(1, 2))
    }
    /// Hyperbolic cosine.
    ///
    /// # Panics
    ///
    /// Panics if `self` is uncertified and the sign of `e^self` cannot be
    /// decided within the precision limit (only for huge `|self|`).
    #[must_use]
    pub fn cosh(&self) -> Self {
        let e = self.exp();
        (e.clone() + e.recip().unwrap()) * Self::from(rat(1, 2))
    }
    /// Hyperbolic tangent.
    ///
    /// # Panics
    ///
    /// Panics if the sign of the divisor `e^(2·self) + 1` is undecidable;
    /// since that divisor exceeds 1 this does not happen in practice.
    #[must_use]
    pub fn tanh(&self) -> Self {
        let e2 = (self * Self::from(2)).exp();
        (e2.clone() - Self::one()).checked_div(&(e2 + Self::one())).unwrap()
    }
    /// Inverse hyperbolic sine.
    ///
    /// # Panics
    ///
    /// Panics if `self` is uncertified and the sign of `self + sqrt(self² + 1)`
    /// cannot be decided within the precision limit (only for huge negative
    /// `self`).
    #[must_use]
    pub fn asinh(&self) -> Self {
        (self + (self * self + Self::one()).sqrt().unwrap()).ln().unwrap()
    }
    /// Inverse hyperbolic cosine (requires `self >= 1`).
    ///
    /// # Errors
    ///
    /// [`Error::Domain`] if `self < 1`; [`Error::Undecidable`] if a needed
    /// comparison is undecidable (uncertified values only).
    pub fn acosh(&self) -> Result<Self> {
        if self.try_cmp(&Self::one())? == Ordering::Less {
            return Err(Error::Domain("acosh argument < 1"));
        }
        (self + (self * self - Self::one()).sqrt()?).ln()
    }
    /// Inverse hyperbolic tangent (requires `|self| < 1`).
    ///
    /// # Errors
    ///
    /// [`Error::Domain`] if `|self| >= 1`; [`Error::Undecidable`] if a needed
    /// comparison is undecidable (uncertified values only).
    pub fn atanh(&self) -> Result<Self> {
        if self.try_abs()?.try_cmp(&Self::one())? != Ordering::Less {
            return Err(Error::Domain("atanh argument outside (-1, 1)"));
        }
        Ok(((Self::one() + self).checked_div(&(Self::one() - self))?).ln()? * Self::from(rat(1, 2)))
    }

    // ----- output -----------------------------------------------------------

    /// Round `self · scale` with `round`, which must be monotone and
    /// piecewise constant (a rounding function).  The approximation is refined
    /// from absolute precision `start` until both ends of the enclosure round
    /// alike; only if that takes long is the exact symbolic form consulted
    /// (rational values are then rounded exactly, and for uncertified values
    /// the search stops at the precision limit).
    fn round_with<T: PartialEq>(
        &self,
        scale: &BigRational,
        start: i64,
        round: impl Fn(&BigRational) -> T,
    ) -> Result<T> {
        if self.cr.is_huge() {
            return self.to_rational().map(|r| round(&(r * scale))).ok_or(Error::Undecidable);
        }
        let y = if scale.is_one() { self.cr.clone() } else { self.cr.mul(&CR::from_rational(scale.clone())) };
        let mut p = start;
        let mut certified = None;
        loop {
            let a = y.appr(p);
            let lo = round(&dy(&(&a - 1), p));
            if lo == round(&dy(&(&a + 1), p)) {
                return Ok(lo);
            }
            if p < start - 256 {
                let certified = *certified.get_or_insert_with(|| self.is_certified() || self.is_algebraic());
                if let Some(r) = self.to_rational() {
                    return Ok(round(&(r * scale)));
                }
                if !certified && p < neg_limit() {
                    return Err(Error::Undecidable);
                }
            }
            p -= 32 + (start - p) / 2;
        }
    }

    /// Correctly rounded (to nearest, ties to even) `f64`.
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if `self` is uncertified and lies too close to a
    /// rounding boundary to decide within [`crate::uncertified_limit`].  Never
    /// for certified values.
    pub fn try_to_f64(&self) -> Result<f64> {
        let start = if self.cr.is_huge() { 0 } else { self.cr.msd(-1100).unwrap_or(-1100) - 60 };
        let v = self.round_with(&BigRational::one(), start, float::rational_to_f64)?;
        Ok(if v == 0.0 { self.zero_sign(0.0) } else { v })
    }
    /// Correctly rounded (to nearest, ties to even) `f64`.
    ///
    /// # Panics
    ///
    /// Panics if undecidable (uncertified values only); see [`Real::try_to_f64`].
    #[must_use]
    pub fn to_f64(&self) -> f64 {
        self.try_to_f64().expect("f64 rounding undecidable")
    }
    /// Correctly rounded (to nearest, ties to even) `f32`.
    ///
    /// # Errors
    ///
    /// As [`Real::try_to_f64`].
    pub fn try_to_f32(&self) -> Result<f32> {
        let start = if self.cr.is_huge() { 0 } else { self.cr.msd(-200).unwrap_or(-200) - 40 };
        let v = self.round_with(&BigRational::one(), start, float::rational_to_f32)?;
        Ok(if v == 0.0 { self.zero_sign(0.0) } else { v })
    }
    /// Correctly rounded (to nearest, ties to even) `f32`.
    ///
    /// # Panics
    ///
    /// Panics if undecidable (uncertified values only); see [`Real::try_to_f32`].
    #[must_use]
    pub fn to_f32(&self) -> f32 {
        self.try_to_f32().expect("f32 rounding undecidable")
    }
    /// `±zero` with the sign of `self` (`+0` for zero, or if the sign of a
    /// tiny uncertified value is undecidable).
    fn zero_sign<F: Neg<Output = F>>(&self, zero: F) -> F {
        if self.try_signum().is_ok_and(|s| s < 0) { -zero } else { zero }
    }

    /// The value rounded (ties to even) to `digits` digits after the decimal
    /// point.  Exact: the result is the correctly rounded decimal.
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if `self` is uncertified and too close to a
    /// rounding boundary to decide within the precision limit.
    pub fn try_to_decimal(&self, digits: usize) -> Result<String> {
        let scale = Pow::pow(BigInt::from(10), digits);
        let n = self.round_scaled(&scale)?;
        let s = float::format_scaled(&n, digits);
        // like f64 formatting, a negative value that rounds to zero keeps its sign
        Ok(if n.is_zero() && self.try_signum().is_ok_and(|s| s < 0) { format!("-{s}") } else { s })
    }
    /// The value rounded (ties to even) to `digits` digits after the decimal
    /// point.
    ///
    /// # Panics
    ///
    /// Panics if undecidable (uncertified values only); see
    /// [`Real::try_to_decimal`].
    #[must_use]
    pub fn to_decimal(&self, digits: usize) -> String {
        self.try_to_decimal(digits).expect("undecidable")
    }

    /// `round_half_even(self * scale)`
    fn round_scaled(&self, scale: &BigInt) -> Result<BigInt> {
        self.round_with(&BigRational::from_integer(scale.clone()), -8, float::round_half_even)
    }

    /// Scientific notation with `sig` significant digits, correctly rounded,
    /// e.g. `3.14159e0`.
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if `self` is uncertified and a needed comparison
    /// or rounding is undecidable within the precision limit;
    /// [`Error::Domain`] if `sig` is `0` or exceeds `i64::MAX`, or if the
    /// decimal exponent exceeds [`MAX_POWI_EXPONENT`].
    pub fn try_to_scientific(&self, sig: usize) -> Result<String> {
        if sig == 0 {
            return Err(Error::Domain("at least one significant digit is required"));
        }
        let s = self.try_signum()?;
        if s == 0 {
            return Ok(format!("{}e0", float::format_scaled(&BigInt::zero(), sig - 1)));
        }
        if self.cr.is_huge() {
            return Err(Error::Undecidable);
        }
        let x = self.abs();
        // find k with 10^k <= x < 10^(k+1)
        let m = x.cr.msd_unbounded();
        // reason: only an initial estimate of log10(x), corrected by the loop
        // below; |m| * log10(2) fits in i64, so precision loss is harmless.
        #[allow(clippy::cast_precision_loss, clippy::cast_possible_truncation)]
        let mut k = ((m as f64 - 1.0) * std::f64::consts::LOG10_2).floor() as i64;
        let ten = Self::from(10);
        loop {
            let pk = ten.powi(k)?;
            if x.try_cmp(&pk)? == Ordering::Less {
                k -= 1;
                continue;
            }
            if x.try_cmp(&(&pk * &ten))? != Ordering::Less {
                k += 1;
                continue;
            }
            break;
        }
        // digits = round(x * 10^(sig-1-k))
        let e = i64::try_from(sig).map_err(|_| Error::Domain("too many significant digits"))? - 1 - k;
        let scaled = &x * &ten.powi(e)?;
        let mut n = scaled.round_scaled(&BigInt::one())?;
        if n == Pow::pow(BigInt::from(10), sig) {
            n /= 10;
            k += 1;
        }
        let body = float::format_scaled(&n, sig - 1);
        Ok(format!("{}{}e{}", if s < 0 { "-" } else { "" }, body, k))
    }
    /// Scientific notation with `sig` significant digits, correctly rounded.
    ///
    /// # Panics
    ///
    /// Panics if `sig == 0` or if undecidable (uncertified values only); see
    /// [`Real::try_to_scientific`].
    #[must_use]
    pub fn to_scientific(&self, sig: usize) -> String {
        self.try_to_scientific(sig).expect("undecidable")
    }
}

/// The exact rational `a * 2^p`.
fn dy(a: &BigInt, p: i64) -> BigRational {
    if p >= 0 {
        BigRational::from_integer(a << p.unsigned_abs())
    } else {
        BigRational::new(a.clone(), BigInt::one() << p.unsigned_abs())
    }
}

// ----- conversions --------------------------------------------------------

impl From<BigRational> for Real {
    fn from(r: BigRational) -> Self {
        Self::from_alg(Alg::Rat(r))
    }
}
impl From<BigInt> for Real {
    fn from(n: BigInt) -> Self {
        Self::from(BigRational::from_integer(n))
    }
}
macro_rules! from_int {
    ($($t:ty),*) => {$(
        impl From<$t> for Real {
            fn from(n: $t) -> Real { Real::from(BigInt::from(n)) }
        }
    )*};
}
from_int!(i8, i16, i32, i64, i128, u8, u16, u32, u64, u128, isize, usize);

impl FromStr for Real {
    type Err = Error;
    /// Parses exact decimals (`-12.5e-3`) and fractions (`7/3`).
    ///
    /// The effective decimal exponent (the written exponent minus the number
    /// of fractional digits) is limited to ±[`MAX_DECIMAL_EXPONENT`]: the
    /// value is stored exactly, so `1e999999999` would need gigabytes.
    fn from_str(s: &str) -> Result<Self> {
        let s = s.trim();
        if let Some((a, b)) = s.split_once('/') {
            let n: BigInt = a.trim().parse().map_err(|_| Error::Parse)?;
            let d: BigInt = b.trim().parse().map_err(|_| Error::Parse)?;
            if d.is_zero() {
                return Err(Error::DivisionByZero);
            }
            return Ok(Self::from(BigRational::new(n, d)));
        }
        let (mant, exp) = match s.find(['e', 'E']) {
            Some(i) => (&s[..i], s[i + 1..].parse::<i64>().map_err(|_| Error::Parse)?),
            None => (s, 0),
        };
        let (neg, mant) =
            mant.strip_prefix('-').map_or_else(|| (false, mant.strip_prefix('+').unwrap_or(mant)), |m| (true, m));
        let (ip, fp) = mant.split_once('.').unwrap_or((mant, ""));
        if ip.is_empty() && fp.is_empty() {
            return Err(Error::Parse);
        }
        if !ip.chars().chain(fp.chars()).all(|c| c.is_ascii_digit()) {
            return Err(Error::Parse);
        }
        let digits: BigInt = format!("0{ip}{fp}").parse().map_err(|_| Error::Parse)?;
        // Bound the effective exponent (written exponent minus fractional
        // digits): it also bounds the cost of reducing the fraction, which is
        // superlinear in its size.
        let e10 = i64::try_from(fp.len()).ok().and_then(|n| exp.checked_sub(n)).ok_or(Error::Parse)?;
        if e10.unsigned_abs() > MAX_DECIMAL_EXPONENT {
            return Err(Error::Parse);
        }
        let ten = BigInt::from(10);
        let r = if e10 >= 0 {
            BigRational::from_integer(digits * ten.pow(u32::try_from(e10).map_err(|_| Error::Parse)?))
        } else {
            BigRational::new(digits, ten.pow(u32::try_from(e10.unsigned_abs()).map_err(|_| Error::Parse)?))
        };
        Ok(Self::from(if neg { -r } else { r }))
    }
}

// ----- operators ------------------------------------------------------------

impl Neg for &Real {
    type Output = Real;
    fn neg(self) -> Real {
        self.unary(self.cr.neg(), true, Frac::neg)
    }
}
impl Neg for Real {
    type Output = Self;
    fn neg(self) -> Self {
        -&self
    }
}

fn add(a: &Real, b: &Real) -> Real {
    a.binary(b, a.cr.add(&b.cr), true, Frac::add)
}
fn sub(a: &Real, b: &Real) -> Real {
    a.binary(b, a.cr.sub(&b.cr), true, Frac::sub)
}
fn mul(a: &Real, b: &Real) -> Real {
    a.binary(b, a.cr.mul(&b.cr), false, Frac::mul)
}
fn div(a: &Real, b: &Real) -> Real {
    a.checked_div(b).unwrap_or_else(|e| panic!("{e}"))
}

macro_rules! binop {
    ($tr:ident, $m:ident, $f:ident) => {
        impl $tr<&Real> for &Real {
            type Output = Real;
            fn $m(self, o: &Real) -> Real {
                $f(self, o)
            }
        }
        impl $tr<Real> for &Real {
            type Output = Real;
            fn $m(self, o: Real) -> Real {
                $f(self, &o)
            }
        }
        impl $tr<&Real> for Real {
            type Output = Real;
            fn $m(self, o: &Real) -> Real {
                $f(&self, o)
            }
        }
        impl $tr<Real> for Real {
            type Output = Real;
            fn $m(self, o: Real) -> Real {
                $f(&self, &o)
            }
        }
        impl $tr<i64> for Real {
            type Output = Real;
            fn $m(self, o: i64) -> Real {
                $f(&self, &Real::from(o))
            }
        }
        impl $tr<i64> for &Real {
            type Output = Real;
            fn $m(self, o: i64) -> Real {
                $f(self, &Real::from(o))
            }
        }
        impl $tr<Real> for i64 {
            type Output = Real;
            fn $m(self, o: Real) -> Real {
                $f(&Real::from(self), &o)
            }
        }
        impl $tr<&Real> for i64 {
            type Output = Real;
            fn $m(self, o: &Real) -> Real {
                $f(&Real::from(self), o)
            }
        }
    };
}
binop!(Add, add, add);
binop!(Sub, sub, sub);
binop!(Mul, mul, mul);
binop!(Div, div, div);

macro_rules! assignop {
    ($tr:ident, $m:ident, $f:ident) => {
        impl std::ops::$tr<&Real> for Real {
            fn $m(&mut self, o: &Real) {
                *self = $f(self, o);
            }
        }
        impl std::ops::$tr<Real> for Real {
            fn $m(&mut self, o: Real) {
                *self = $f(self, &o);
            }
        }
        impl std::ops::$tr<i64> for Real {
            fn $m(&mut self, o: i64) {
                *self = $f(self, &Real::from(o));
            }
        }
    };
}
assignop!(AddAssign, add_assign, add);
assignop!(SubAssign, sub_assign, sub);
assignop!(MulAssign, mul_assign, mul);
assignop!(DivAssign, div_assign, div);

impl std::iter::Sum for Real {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::zero(), |a, b| a + b)
    }
}
impl<'a> std::iter::Sum<&'a Self> for Real {
    fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.fold(Self::zero(), |a, b| a + b)
    }
}
impl std::iter::Product for Real {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::one(), |a, b| a * b)
    }
}
impl<'a> std::iter::Product<&'a Self> for Real {
    fn product<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.fold(Self::one(), |a, b| a * b)
    }
}

/// Zero.
impl Default for Real {
    fn default() -> Self {
        Self::zero()
    }
}

/// The exact value of a finite `f64`.
impl TryFrom<f64> for Real {
    type Error = Error;
    fn try_from(v: f64) -> Result<Self> {
        Self::from_f64(v).ok_or(Error::Domain("not a finite number"))
    }
}
/// The exact value of a finite `f32`.
impl TryFrom<f32> for Real {
    type Error = Error;
    fn try_from(v: f32) -> Result<Self> {
        Self::from_f64(f64::from(v)).ok_or(Error::Domain("not a finite number"))
    }
}

/// Exact equality. Panics if undecidable (only possible for uncertified values).
impl PartialEq for Real {
    fn eq(&self, o: &Self) -> bool {
        self.try_eq(o).expect("equality undecidable for uncertified values")
    }
}
/// Exact equality is an equivalence relation (it never answers wrongly; it
/// panics instead when undecidable, like the comparison operators).
impl Eq for Real {}

/// Exact ordering.  Never `None`: an undecidable comparison (uncertified
/// values only) panics rather than making `<`, `>`, `<=` and `>=` all
/// silently false.  Use [`Real::try_cmp`] to handle that case.
impl PartialOrd for Real {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// Exact total order (see [`PartialOrd`]); enables `sort()` and ordered maps.
impl Ord for Real {
    fn cmp(&self, o: &Self) -> Ordering {
        self.cmp_exact(o)
    }
}

/// Hash consistent with exact equality: equal numbers have the same correctly
/// rounded `f64`, so its bits are hashed (`-0.0` folded into `0.0`).  Values
/// whose rounding is undecidable (uncertified values within the precision
/// limit of an `f64` rounding boundary, and [`Real::is_huge`] values) all
/// hash alike; distinct values may of course collide.
///
/// Caveat: an uncertified value whose own rounding is undecidable hashes to
/// that shared bucket even if it is formally equal to a certified value that
/// rounds normally.  Hash certified values (or values of one kind) when the
/// key set may contain such edge cases.
impl std::hash::Hash for Real {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let bits = self.try_to_f64().map_or(0, |v| if v == 0.0 { 0 } else { v.to_bits() });
        state.write_u64(bits);
    }
}

/// Printed for values containing `exp` of an argument too large to evaluate
/// (about 1e15 or more) that are not exactly rational.
const UNAPPROXIMABLE: &str = "<exp overflow>";

impl fmt::Display for Real {
    /// `{}` prints values built from rationals by field operations exactly
    /// when their decimal expansion terminates, and everything else (including
    /// rational values reached through roots or transcendental functions, such
    /// as `sqrt(4)`) correctly rounded to 20 decimals; `{:.N}` prints exactly N
    /// correctly-rounded decimals.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Values built from rationals by field operations print exactly when
        // their expansion terminates (cheap to decide); others use 20 digits.
        let exact = if self.rat { self.to_rational() } else { None };
        let digits = f.precision().unwrap_or_else(|| exact.map_or(20, |r| terminating_digits(&r)));
        if self.cr.is_huge() && self.to_rational().is_none() {
            return f.pad(UNAPPROXIMABLE);
        }
        let s = self.try_to_decimal(digits).unwrap_or_else(|_| {
            // undecidable rounding (uncertified values): an approximation, marked `~`
            let bits = u32::try_from(digits).unwrap_or(u32::MAX / 4).saturating_mul(4).saturating_add(8);
            let scaled = self.approx(bits) * BigRational::from_integer(Pow::pow(BigInt::from(10), digits));
            format!("~{}", float::format_scaled(&float::round_half_even(&scaled), digits))
        });
        pad_number(f, &s)
    }
}

/// `{:e}`: scientific notation with `N + 1` significant digits for `{:.Ne}`
/// (default 21), correctly rounded.
impl fmt::LowerExp for Real {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sig = f.precision().map_or(21, |p| p.saturating_add(1));
        let s = match self.try_to_scientific(sig) {
            Ok(s) => s,
            Err(Error::Undecidable) if self.cr.is_huge() => return f.pad(UNAPPROXIMABLE),
            Err(Error::Undecidable) => {
                // undecidable rounding (uncertified values): like `Display`, print
                // an approximation marked `~` instead of failing the formatter
                let extra = i64::try_from(sig).unwrap_or(i64::MAX / 8).saturating_mul(4).saturating_add(8);
                let approx = self
                    .cr
                    .msd(neg_limit())
                    .map_or_else(Self::zero, |m| Self::from(self.cr.approx_rational(m.saturating_sub(extra))));
                format!("~{}", approx.try_to_scientific(sig).map_err(|_| fmt::Error)?)
            }
            Err(_) => return Err(fmt::Error),
        };
        pad_number(f, &s)
    }
}

/// Apply width, fill, alignment, `+` and `0` flags to a formatted number.
fn pad_number(f: &mut fmt::Formatter<'_>, s: &str) -> fmt::Result {
    let (approx, s) = s.strip_prefix('~').map_or((false, s), |rest| (true, rest));
    let (nonneg, digits) = s.strip_prefix('-').map_or((true, s), |rest| (false, rest));
    if approx {
        f.write_str("~")?;
    }
    f.pad_integral(nonneg, "", digits)
}

/// Number of decimals of `r` if its decimal expansion terminates, else 20.
fn terminating_digits(r: &BigRational) -> usize {
    let mut d = r.denom().clone();
    let mut k2 = 0usize;
    let mut k5 = 0usize;
    while (&d % 2u32).is_zero() {
        d /= 2u32;
        k2 += 1;
    }
    while (&d % 5u32).is_zero() {
        d /= 5u32;
        k5 += 1;
    }
    if d.is_one() { k2.max(k5) } else { 20 }
}

impl fmt::Debug for Real {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.cr.is_huge() {
            return write!(f, "Real({} ≈ {UNAPPROXIMABLE})", self.symbolic());
        }
        let approx = self.cr.approx_rational(-64).to_f64().unwrap_or(f64::NAN);
        write!(f, "Real({} ≈ {approx:e})", self.symbolic())
    }
}

#[allow(dead_code)]
fn _unused(x: &BigInt) -> bool {
    x.is_positive()
}
