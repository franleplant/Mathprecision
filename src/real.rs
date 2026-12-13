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
use std::sync::Arc;

/// Errors reported by fallible operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The divisor is exactly zero.
    DivisionByZero,
    /// Argument outside the (real) domain of the function.
    Domain(&'static str),
    /// The value involves uncertified generators (e.g. `sin(1)`) and could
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
#[derive(Clone)]
pub struct Real {
    f: Arc<Frac>,
    cr: CR,
}

/// Result type of the fallible operations of [`Real`].
pub type Result<T> = std::result::Result<T, Error>;

/// `-uncertified_limit()` as a precision exponent, saturating at `-i64::MAX`.
fn neg_limit() -> i64 {
    -i64::try_from(crate::uncertified_limit()).unwrap_or(i64::MAX)
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

impl Real {
    fn make(f: Frac, cr: CR) -> Self {
        let f = gens::simplify(f);
        let cr = f.as_constant().map_or(cr, |c| c.cr());
        Self { f: Arc::new(f), cr }
    }

    fn from_alg(a: Alg) -> Self {
        let cr = a.cr();
        Self { f: Arc::new(Frac::constant(a)), cr }
    }

    fn from_gen(g: GenId) -> Self {
        let cr = gens::info(g).cr.clone();
        Self { f: Arc::new(Frac::generator(g)), cr }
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
        self.f.to_string()
    }
    /// Whether every generator is certified algebraically independent
    /// (then all comparisons are decided).
    #[must_use]
    pub fn is_certified(&self) -> bool {
        self.f.is_certified()
    }
    /// Exactly zero?
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.f.is_zero()
    }
    /// If the number is rational, returns it.
    #[must_use]
    pub fn to_rational(&self) -> Option<BigRational> {
        self.f.as_constant()?.as_rational().cloned()
    }
    /// Whether the number is rational.
    #[must_use]
    pub fn is_rational(&self) -> bool {
        self.to_rational().is_some()
    }
    /// Whether the number is known to be algebraic (a constant of the field).
    /// For certified values this is exact: non-constant certified values are
    /// transcendental.
    #[must_use]
    pub fn is_algebraic(&self) -> bool {
        self.f.as_constant().is_some()
    }
    /// For algebraic numbers: a square-free integer polynomial having it as a root.
    #[must_use]
    pub fn algebraic_polynomial(&self) -> Option<Vec<BigInt>> {
        Some(self.f.as_constant()?.poly())
    }
    /// An approximation `a` with `|self - a| < 2^-bits`.
    #[must_use]
    pub fn approx(&self, bits: u32) -> BigRational {
        self.cr.approx_rational(-i64::from(bits))
    }

    // ----- comparison -----------------------------------------------------

    /// Exact sign (-1, 0 or 1).
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if `self` is uncertified and could not be
    /// separated from zero within [`crate::uncertified_limit`].
    pub fn try_signum(&self) -> Result<i32> {
        if self.f.is_zero() {
            return Ok(0);
        }
        if let Some(c) = self.f.as_constant() {
            return Ok(c.signum());
        }
        if self.f.is_certified() {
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

    // ----- arithmetic -----------------------------------------------------

    /// Exact division `self / o`.
    ///
    /// # Errors
    ///
    /// [`Error::DivisionByZero`] if `o` is zero; [`Error::Undecidable`] if `o`
    /// is uncertified and could not be separated from zero.
    pub fn checked_div(&self, o: &Self) -> Result<Self> {
        if o.f.is_zero() {
            return Err(Error::DivisionByZero);
        }
        if !o.f.is_certified() && o.f.as_constant().is_none() {
            // make sure the divisor is really non-zero before inverting
            if o.try_signum()? == 0 {
                return Err(Error::DivisionByZero);
            }
        }
        Ok(Self::make(self.f.div(&o.f), self.cr.div(&o.cr)))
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
    /// For `e < 0`: as [`Real::recip`], or [`Error::Domain`] if `e == i64::MIN`.
    pub fn powi(&self, e: i64) -> Result<Self> {
        if e < 0 {
            let n = e.checked_neg().ok_or(Error::Domain("exponent too large"))?;
            return self.recip()?.powi(n);
        }
        Ok(Self::make(self.f.powi(e), self.cr.powi(e)))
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
        if let Some(c) = self.f.as_constant() {
            return Ok(Self::from_alg(c.nth_root(n).unwrap()));
        }
        let cr = if n == 2 { self.cr.sqrt() } else { self.cr.ln().mul(&CR::from_rational(rat(1, i64::from(n)))).exp() };
        let f = gens::root_frac(&self.f, n, Some(cr.clone()));
        Ok(Self::make(f, cr))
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
        Self::make(gens::exp_frac(&self.f, &cr), cr)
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
        Ok(Self::make(gens::ln_frac(&self.f, &cr), cr))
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
        match gens::trig_frac(&self.f) {
            Some((c, _)) => Self::make(c, cr),
            None => Self::from_gen(gens::opaque("cos", 0, &self.f, cr)),
        }
    }
    /// Sine.
    #[must_use]
    pub fn sin(&self) -> Self {
        let cr = self.cr.sin();
        match gens::trig_frac(&self.f) {
            Some((_, s)) => Self::make(s, cr),
            None => Self::from_gen(gens::opaque("sin", 0, &self.f, cr)),
        }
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
        if self.f.is_zero() {
            return Self::zero();
        }
        if let Some(c) = self.f.as_constant().filter(|c| c.as_rational().is_none()) {
            // atan of an irrational algebraic number is a rational multiple of
            // π only in special cases; find a candidate numerically and verify.
            let approx = self.cr.atan().div(&CR::pi()).approx_rational(-60);
            let eps = BigRational::new(BigInt::one(), BigInt::one() << 50usize);
            let q = crate::algebraic::simplest_between(&(&approx - &eps), &(&approx + &eps));
            if *q.denom() <= BigInt::from(120) {
                let (sa, ca) = (Alg::cos_pi(&(rat(1, 2) - q.clone())), Alg::cos_pi(&q));
                if sa.eq_exact(&c.mul(&ca)) {
                    return Self::pi() * Self::from(q);
                }
            }
        }
        let cr = self.cr.atan();
        Self::make(gens::atan_frac(&self.f, &cr), cr)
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

    /// Correctly rounded (to nearest, ties to even) `f64`.
    ///
    /// Exact for every certified value; for uncertified values the result is
    /// correct unless the value lies within `2^-limit` of a rounding boundary.
    #[must_use]
    pub fn to_f64(&self) -> f64 {
        if let Some(r) = self.to_rational() {
            return float::rational_to_f64(&r);
        }
        let certified = self.is_certified() || self.is_algebraic();
        let limit = neg_limit();
        let m = self.cr.msd(-1100).unwrap_or(-1100);
        let mut p = m - 60;
        loop {
            let a = self.cr.appr(p);
            let lo = float::dyadic_to_f64(&(&a - 1), p);
            let hi = float::dyadic_to_f64(&(&a + 1), p);
            // reason: exact comparison of correctly rounded results is intended.
            #[allow(clippy::float_cmp)]
            if lo == hi {
                if lo == 0.0 {
                    return if self.try_signum().is_ok_and(|s| s < 0) { -0.0 } else { 0.0 };
                }
                return lo;
            }
            if !certified && p < limit {
                return float::dyadic_to_f64(&a, p);
            }
            p -= 32 + (m - p) / 2;
        }
    }
    /// Correctly rounded `f32` (via exact rational rounding).
    #[must_use]
    pub fn to_f32(&self) -> f32 {
        if let Some(r) = self.to_rational() {
            return rational_to_f32(&r);
        }
        let limit = neg_limit();
        let certified = self.is_certified() || self.is_algebraic();
        let m = self.cr.msd(-200).unwrap_or(-200);
        let mut p = m - 40;
        loop {
            let a = self.cr.appr(p);
            let lo = rational_to_f32(&dy(&(&a - 1), p));
            let hi = rational_to_f32(&dy(&(&a + 1), p));
            // reason: exact comparison of correctly rounded results is intended.
            #[allow(clippy::float_cmp)]
            if lo == hi {
                if lo == 0.0 {
                    // the interval may straddle 0 (lo = -0.0, hi = +0.0)
                    return if self.try_signum().is_ok_and(|s| s < 0) { -0.0 } else { 0.0 };
                }
                return lo;
            }
            if !certified && p < limit {
                return rational_to_f32(&dy(&a, p));
            }
            p -= 32;
        }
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
        Ok(float::format_scaled(&n, digits))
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
        if let Some(r) = self.to_rational() {
            return Ok(float::round_half_even(&(r * BigRational::from_integer(scale.clone()))));
        }
        let certified = self.is_certified() || self.is_algebraic();
        let y = self.cr.mul(&CR::from_int(scale.clone()));
        let limit = neg_limit();
        let mut p = -8;
        loop {
            let a = y.appr(p);
            let lo = float::round_half_even(&dy(&(&a - 1), p));
            let hi = float::round_half_even(&dy(&(&a + 1), p));
            if lo == hi {
                return Ok(lo);
            }
            if !certified && p < limit {
                return Err(Error::Undecidable);
            }
            p *= 2;
        }
    }

    /// Scientific notation with `sig` significant digits, correctly rounded,
    /// e.g. `3.14159e0`.
    ///
    /// # Errors
    ///
    /// [`Error::Undecidable`] if `self` is uncertified and a needed comparison
    /// or rounding is undecidable within the precision limit;
    /// [`Error::Domain`] if `sig` exceeds `i64::MAX`.
    ///
    /// # Panics
    ///
    /// Panics if `sig == 0`.
    pub fn try_to_scientific(&self, sig: usize) -> Result<String> {
        assert!(sig >= 1);
        let s = self.try_signum()?;
        if s == 0 {
            return Ok(format!("{}e0", float::format_scaled(&BigInt::zero(), sig - 1)));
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
            let pk = ten.powi(k).unwrap();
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
        let scaled = &x * &ten.powi(e).unwrap();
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

fn rational_to_f32(r: &BigRational) -> f32 {
    // Round to f32 exactly: scale so that the result has 24 significant bits.
    let neg = r.is_negative();
    let a = r.abs();
    if a.is_zero() {
        return 0.0;
    }
    let mut e = float::bits_diff(a.numer(), a.denom());
    let pow = |k: i64| dy(&BigInt::one(), k);
    if a < pow(e) {
        e -= 1;
    }
    if e > 128 {
        return if neg { f32::NEG_INFINITY } else { f32::INFINITY };
    }
    let qe = (e - 23).max(-149);
    let q = float::round_half_even(&(&a / pow(qe)));
    let qe = i32::try_from(qe).expect("qe in [-149, 105]");
    let v = q.to_f64().unwrap() * 2f64.powi(qe); // exact: q < 2^25, power of two
    // reason: the value is representable in f32 (or overflows to infinity),
    // so this narrowing is exact.
    #[allow(clippy::cast_possible_truncation)]
    let v = v as f32;
    if neg { -v } else { v }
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
        let e10 = i64::try_from(fp.len()).ok().and_then(|n| exp.checked_sub(n)).ok_or(Error::Parse)?;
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
        Real::make(self.f.neg(), self.cr.neg())
    }
}
impl Neg for Real {
    type Output = Self;
    fn neg(self) -> Self {
        -&self
    }
}

fn add(a: &Real, b: &Real) -> Real {
    Real::make(a.f.add(&b.f), a.cr.add(&b.cr))
}
fn sub(a: &Real, b: &Real) -> Real {
    Real::make(a.f.sub(&b.f), a.cr.sub(&b.cr))
}
fn mul(a: &Real, b: &Real) -> Real {
    Real::make(a.f.mul(&b.f), a.cr.mul(&b.cr))
}
fn div(a: &Real, b: &Real) -> Real {
    a.checked_div(b).unwrap_or_else(|e| panic!("{e}"))
}

macro_rules! binop {
    ($tr:ident, $m:ident, $f:ident) => {
        impl $tr<&Real> for &Real {
            type Output = Real;
            fn $m(self, o: &Real) -> Real { $f(self, o) }
        }
        impl $tr<Real> for &Real {
            type Output = Real;
            fn $m(self, o: Real) -> Real { $f(self, &o) }
        }
        impl $tr<&Real> for Real {
            type Output = Real;
            fn $m(self, o: &Real) -> Real { $f(&self, o) }
        }
        impl $tr<Real> for Real {
            type Output = Real;
            fn $m(self, o: Real) -> Real { $f(&self, &o) }
        }
        impl $tr<i64> for Real {
            type Output = Real;
            fn $m(self, o: i64) -> Real { $f(&self, &Real::from(o)) }
        }
        impl $tr<i64> for &Real {
            type Output = Real;
            fn $m(self, o: i64) -> Real { $f(self, &Real::from(o)) }
        }
        impl $tr<Real> for i64 {
            type Output = Real;
            fn $m(self, o: Real) -> Real { $f(&Real::from(self), &o) }
        }
        impl $tr<&Real> for i64 {
            type Output = Real;
            fn $m(self, o: &Real) -> Real { $f(&Real::from(self), o) }
        }
    };
}
binop!(Add, add, add);
binop!(Sub, sub, sub);
binop!(Mul, mul, mul);
binop!(Div, div, div);

impl std::iter::Sum for Real {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::zero(), |a, b| a + b)
    }
}
impl std::iter::Product for Real {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::one(), |a, b| a * b)
    }
}

/// Exact equality. Panics if undecidable (only possible for uncertified values).
impl PartialEq for Real {
    fn eq(&self, o: &Self) -> bool {
        self.try_eq(o).expect("equality undecidable for uncertified values")
    }
}
/// Exact ordering; `None` only when undecidable (uncertified values).
impl PartialOrd for Real {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        self.try_cmp(o).ok()
    }
}

impl fmt::Display for Real {
    /// `{}` prints exact rationals with terminating expansions exactly and
    /// everything else correctly rounded to 20 decimals; `{:.N}` prints
    /// exactly N correctly-rounded decimals.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let digits = f.precision().unwrap_or_else(|| self.to_rational().map_or(20, |r| terminating_digits(&r)));
        match self.try_to_decimal(digits) {
            Ok(s) => f.write_str(&s),
            Err(_) => write!(f, "~{:.*}", digits, self.to_f64()),
        }
    }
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
        let approx = self.cr.approx_rational(-64).to_f64().unwrap_or(f64::NAN);
        write!(f, "Real({} ≈ {approx:e})", self.symbolic())
    }
}

#[allow(dead_code)]
fn _unused(x: &BigInt) -> bool {
    x.is_positive()
}
