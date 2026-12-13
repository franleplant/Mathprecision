//! The public exact real number type.

use crate::algebraic::Alg;
use crate::cr::CR;
use crate::field::{Frac, Monomial, Poly};
use crate::float;
use crate::gens::{self, GenId};
use crate::poly;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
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
            Error::DivisionByZero => write!(f, "division by zero"),
            Error::Domain(s) => write!(f, "domain error: {s}"),
            Error::Undecidable => write!(f, "comparison undecidable for uncertified value within precision limit"),
            Error::Parse => write!(f, "could not parse number"),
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

pub type Result<T> = std::result::Result<T, Error>;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

impl Real {
    fn make(f: Frac, cr: CR) -> Real {
        let cr = match f.as_constant() {
            Some(c) => c.cr(),
            None => cr,
        };
        Real { f: Arc::new(f), cr }
    }

    fn from_alg(a: Alg) -> Real {
        let cr = a.cr();
        Real { f: Arc::new(Frac::constant(a)), cr }
    }

    fn from_gen(g: GenId) -> Real {
        let cr = gens::info(g).cr.clone();
        Real { f: Arc::new(Frac::generator(g)), cr }
    }

    // ----- constructors ---------------------------------------------------

    pub fn zero() -> Real {
        Real::from(0)
    }
    pub fn one() -> Real {
        Real::from(1)
    }
    /// The rational number `n / d`.
    pub fn rational(n: impl Into<BigInt>, d: impl Into<BigInt>) -> Real {
        let d = d.into();
        assert!(!d.is_zero(), "zero denominator");
        Real::from(BigRational::new(n.into(), d))
    }
    /// π.
    pub fn pi() -> Real {
        Real::from_gen(gens::pi())
    }
    /// Euler's number e.
    pub fn e() -> Real {
        Real::one().exp()
    }
    /// The exact value of a finite `f64` (`None` for NaN/infinity).
    pub fn from_f64(v: f64) -> Option<Real> {
        if !v.is_finite() {
            return None;
        }
        let bits = v.to_bits();
        let neg = bits >> 63 == 1;
        let ex = ((bits >> 52) & 0x7ff) as i64;
        let frac = bits & ((1u64 << 52) - 1);
        let (m, e) = if ex == 0 { (frac, -1074) } else { (frac | (1u64 << 52), ex - 1075) };
        let m = if neg { -BigInt::from(m) } else { BigInt::from(m) };
        let r = if e >= 0 {
            BigRational::from_integer(m << (e as usize))
        } else {
            BigRational::new(m, BigInt::one() << ((-e) as usize))
        };
        Some(Real::from(r))
    }
    /// All real roots of the integer polynomial `c[0] + c[1] x + ...`, sorted.
    pub fn roots_of_poly(coeffs: &[BigInt]) -> Vec<Real> {
        Alg::roots_of(&poly::trim(coeffs.to_vec())).into_iter().map(Real::from_alg).collect()
    }
    /// All real roots of `c[0] + c[1] x + ...`, sorted.
    pub fn roots_of(coeffs: &[i64]) -> Vec<Real> {
        Real::roots_of_poly(&coeffs.iter().map(|&c| BigInt::from(c)).collect::<Vec<_>>())
    }

    // ----- inspection -----------------------------------------------------

    /// The canonical symbolic form, e.g. `"2·π + log(2)"`.
    pub fn symbolic(&self) -> String {
        self.f.to_string()
    }
    /// Whether every generator is certified algebraically independent
    /// (then all comparisons are decided).
    pub fn is_certified(&self) -> bool {
        self.f.is_certified()
    }
    /// Exactly zero?
    pub fn is_zero(&self) -> bool {
        self.f.is_zero()
    }
    /// If the number is rational, returns it.
    pub fn to_rational(&self) -> Option<BigRational> {
        self.f.as_constant()?.as_rational().cloned()
    }
    pub fn is_rational(&self) -> bool {
        self.to_rational().is_some()
    }
    /// Whether the number is known to be algebraic (a constant of the field).
    /// For certified values this is exact: non-constant certified values are
    /// transcendental.
    pub fn is_algebraic(&self) -> bool {
        self.f.as_constant().is_some()
    }
    /// For algebraic numbers: a square-free integer polynomial having it as a root.
    pub fn algebraic_polynomial(&self) -> Option<Vec<BigInt>> {
        Some(self.f.as_constant()?.poly())
    }
    /// An approximation `a` with `|self - a| < 2^-bits`.
    pub fn approx(&self, bits: u32) -> BigRational {
        self.cr.approx_rational(-(bits as i64))
    }

    // ----- comparison -----------------------------------------------------

    /// Exact sign. Errors only for uncertified values that could not be
    /// separated from zero.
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
        self.cr.sign_limited(-(crate::uncertified_limit() as i64)).ok_or(Error::Undecidable)
    }
    /// Exact sign (-1, 0 or 1). Panics if undecidable (uncertified values only).
    pub fn signum(&self) -> i32 {
        self.try_signum().expect("sign undecidable")
    }
    /// Exact comparison.
    pub fn try_cmp(&self, o: &Real) -> Result<Ordering> {
        Ok((self - o).try_signum()?.cmp(&0))
    }
    /// Exact comparison; panics if undecidable (uncertified values only).
    pub fn cmp_exact(&self, o: &Real) -> Ordering {
        self.try_cmp(o).expect("comparison undecidable")
    }
    pub fn try_eq(&self, o: &Real) -> Result<bool> {
        Ok(self.try_cmp(o)? == Ordering::Equal)
    }
    pub fn abs(&self) -> Real {
        if self.signum() < 0 { -self } else { self.clone() }
    }
    pub fn max(&self, o: &Real) -> Real {
        if self.cmp_exact(o) == Ordering::Less { o.clone() } else { self.clone() }
    }
    pub fn min(&self, o: &Real) -> Real {
        if self.cmp_exact(o) == Ordering::Greater { o.clone() } else { self.clone() }
    }

    /// Exact floor.
    pub fn try_floor(&self) -> Result<BigInt> {
        let a = self.cr.appr(-4);
        let mut k = num_integer::Integer::div_floor(&a, &BigInt::from(16));
        loop {
            let kr = Real::from(k.clone());
            if (self - &kr).try_signum()? < 0 {
                k -= 1;
                continue;
            }
            if (self - &(kr + Real::one())).try_signum()? >= 0 {
                k += 1;
                continue;
            }
            return Ok(k);
        }
    }
    pub fn floor(&self) -> BigInt {
        self.try_floor().expect("undecidable")
    }
    pub fn ceil(&self) -> BigInt {
        -(-self).floor()
    }

    // ----- arithmetic -----------------------------------------------------

    pub fn checked_div(&self, o: &Real) -> Result<Real> {
        if o.f.is_zero() {
            return Err(Error::DivisionByZero);
        }
        if !o.f.is_certified() && o.f.as_constant().is_none() {
            // make sure the divisor is really non-zero before inverting
            if o.try_signum()? == 0 {
                return Err(Error::DivisionByZero);
            }
        }
        Ok(Real::make(self.f.div(&o.f), self.cr.div(&o.cr)))
    }
    pub fn recip(&self) -> Result<Real> {
        Real::one().checked_div(self)
    }
    /// Integer power (negative exponents require a non-zero base).
    pub fn powi(&self, e: i64) -> Result<Real> {
        if e < 0 {
            return self.recip()?.powi(-e);
        }
        Ok(Real::make(self.f.powi(e), self.cr.powi(e)))
    }

    /// The real `n`-th root (n >= 1). Even roots require `self >= 0`.
    pub fn nth_root(&self, n: u32) -> Result<Real> {
        assert!(n >= 1);
        if n == 1 {
            return Ok(self.clone());
        }
        let s = self.try_signum()?;
        if s == 0 {
            return Ok(Real::zero());
        }
        if s < 0 {
            if n % 2 == 0 {
                return Err(Error::Domain("even root of a negative number"));
            }
            return Ok(-(-self).nth_root(n)?);
        }
        if let Some(c) = self.f.as_constant() {
            return Ok(Real::from_alg(c.nth_root(n).unwrap()));
        }
        let cr = if n == 2 { self.cr.sqrt() } else { self.cr.ln().mul(&CR::from_rational(rat(1, n as i64))).exp() };
        if let Some((m, c)) = self.f.as_poly().and_then(|p| p.single_term()) {
            if m.0.iter().all(|(g, _)| gens::info(*g).positive) && c.signum() > 0 {
                let q = rat(1, n as i64);
                let f = Frac::from_poly(Poly::term(m.pow(&q), c.nth_root(n).unwrap()));
                return Ok(Real::make(f, cr));
            }
        }
        let g = gens::opaque("root", n as i64, &self.f, cr);
        Ok(Real::from_gen(g))
    }
    pub fn sqrt(&self) -> Result<Real> {
        self.nth_root(2)
    }
    pub fn cbrt(&self) -> Real {
        self.nth_root(3).expect("cube root is total")
    }
    /// `self^q` for a rational exponent `q = a/b`: `(self^(1/b))^a`.
    pub fn pow_rational(&self, q: &BigRational) -> Result<Real> {
        let b = q.denom().to_u32().ok_or(Error::Domain("exponent denominator too large"))?;
        let a = q.numer().to_i64().ok_or(Error::Domain("exponent numerator too large"))?;
        self.nth_root(b)?.powi(a)
    }
    /// `self^y`.  Rational `y` uses [`Real::pow_rational`]; otherwise requires `self > 0`.
    pub fn pow(&self, y: &Real) -> Result<Real> {
        if let Some(q) = y.to_rational() {
            return self.pow_rational(&q);
        }
        Ok((y * &self.ln()?).exp())
    }

    pub fn exp(&self) -> Real {
        let cr = self.cr.exp();
        match gens::exp_of(&self.f) {
            Some(f) => Real::make(f, cr),
            None => Real::from_gen(gens::opaque("exp", 0, &self.f, cr)),
        }
    }
    /// Natural logarithm (requires `self > 0`).
    pub fn ln(&self) -> Result<Real> {
        if self.try_signum()? <= 0 {
            return Err(Error::Domain("logarithm of a non-positive number"));
        }
        let cr = self.cr.ln();
        Ok(match gens::ln_of(&self.f) {
            Some(f) => Real::make(f, cr),
            None => Real::from_gen(gens::opaque("log", 0, &self.f, cr)),
        })
    }
    /// Logarithm in base `b`.
    pub fn log(&self, b: &Real) -> Result<Real> {
        self.ln()?.checked_div(&b.ln()?)
    }
    pub fn log2(&self) -> Result<Real> {
        self.log(&Real::from(2))
    }
    pub fn log10(&self) -> Result<Real> {
        self.log(&Real::from(10))
    }

    /// If `self = q·π` with `q` rational, returns `q`.
    fn rational_multiple_of_pi(&self) -> Option<BigRational> {
        if self.f.is_zero() {
            return Some(BigRational::zero());
        }
        let (m, c) = self.f.as_poly()?.single_term()?;
        if m == Monomial::generator(gens::pi()) { c.as_rational().cloned() } else { None }
    }

    /// cos(qπ) as an exact algebraic number.
    fn cos_rational_pi(q: &BigRational) -> Real {
        let b = q.denom().to_usize().expect("denominator too large");
        let a = q.numer().clone();
        // cos(qπ) is a root of T_b(x) - cos(aπ) = T_b(x) - (-1)^a
        let mut p = poly::chebyshev_t(b);
        let s = if a.is_odd_int() { -1 } else { 1 };
        p[0] -= BigInt::from(s);
        let cr = CR::pi().mul(&CR::from_rational(q.clone())).cos();
        Real::from_alg(Alg::from_poly_cr(&p, cr))
    }

    pub fn cos(&self) -> Real {
        if let Some(q) = self.rational_multiple_of_pi() {
            return Real::cos_rational_pi(&q);
        }
        Real::from_gen(gens::opaque("cos", 0, &self.f, self.cr.cos()))
    }
    pub fn sin(&self) -> Real {
        if let Some(q) = self.rational_multiple_of_pi() {
            return Real::cos_rational_pi(&(rat(1, 2) - q));
        }
        Real::from_gen(gens::opaque("sin", 0, &self.f, self.cr.sin()))
    }
    pub fn tan(&self) -> Result<Real> {
        self.sin().checked_div(&self.cos())
    }
    pub fn atan(&self) -> Real {
        if self.f.is_zero() {
            return Real::zero();
        }
        if let Some(c) = self.f.as_constant() {
            // atan of an algebraic number is a rational multiple of π only in
            // special cases; find a candidate numerically and verify exactly.
            let approx = self.cr.atan().div(&CR::pi()).approx_rational(-60);
            let eps = BigRational::new(BigInt::one(), BigInt::one() << 50usize);
            let q = crate::algebraic::simplest_between(&(&approx - &eps), &(&approx + &eps));
            if *q.denom() <= BigInt::from(120) {
                let qpi = Real::pi() * Real::from(q.clone());
                let (s, co) = (qpi.sin(), qpi.cos());
                let (sa, ca) = (s.f.as_constant().unwrap(), co.f.as_constant().unwrap());
                if sa.eq_exact(&c.mul(&ca)) {
                    return qpi;
                }
            }
        }
        Real::from_gen(gens::opaque("atan", 0, &self.f, self.cr.atan()))
    }
    pub fn asin(&self) -> Result<Real> {
        let one = Real::one();
        match self.abs().try_cmp(&one)? {
            Ordering::Greater => Err(Error::Domain("asin argument outside [-1, 1]")),
            Ordering::Equal => Ok(Real::pi() * Real::from(rat(self.signum() as i64, 2))),
            Ordering::Less => Ok((self.checked_div(&(one - self * self).sqrt()?)?).atan()),
        }
    }
    pub fn acos(&self) -> Result<Real> {
        Ok(Real::pi() * Real::from(rat(1, 2)) - self.asin()?)
    }
    pub fn sinh(&self) -> Real {
        let e = self.exp();
        (e.clone() - e.recip().unwrap()) * Real::from(rat(1, 2))
    }
    pub fn cosh(&self) -> Real {
        let e = self.exp();
        (e.clone() + e.recip().unwrap()) * Real::from(rat(1, 2))
    }
    pub fn tanh(&self) -> Real {
        let e2 = (self * Real::from(2)).exp();
        (e2.clone() - Real::one()).checked_div(&(e2 + Real::one())).unwrap()
    }
    pub fn asinh(&self) -> Real {
        (self + (self * self + Real::one()).sqrt().unwrap()).ln().unwrap()
    }
    pub fn acosh(&self) -> Result<Real> {
        if self.try_cmp(&Real::one())? == Ordering::Less {
            return Err(Error::Domain("acosh argument < 1"));
        }
        (self + (self * self - Real::one()).sqrt()?).ln()
    }
    pub fn atanh(&self) -> Result<Real> {
        if self.abs().try_cmp(&Real::one())? != Ordering::Less {
            return Err(Error::Domain("atanh argument outside (-1, 1)"));
        }
        Ok(((Real::one() + self).checked_div(&(Real::one() - self))?).ln()? * Real::from(rat(1, 2)))
    }

    // ----- output -----------------------------------------------------------

    /// Correctly rounded (to nearest, ties to even) `f64`.
    ///
    /// Exact for every certified value; for uncertified values the result is
    /// correct unless the value lies within `2^-limit` of a rounding boundary.
    pub fn to_f64(&self) -> f64 {
        if let Some(r) = self.to_rational() {
            return float::rational_to_f64(&r);
        }
        let certified = self.is_certified() || self.is_algebraic();
        let limit = -(crate::uncertified_limit() as i64);
        let m = self.cr.msd(-1100).unwrap_or(-1100);
        let mut p = m - 60;
        loop {
            let a = self.cr.appr(p);
            let lo = float::dyadic_to_f64(&(&a - 1), p);
            let hi = float::dyadic_to_f64(&(&a + 1), p);
            if lo == hi {
                if lo == 0.0 {
                    return if self.signum() < 0 { -0.0 } else { 0.0 };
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
    pub fn to_f32(&self) -> f32 {
        if let Some(r) = self.to_rational() {
            return rational_to_f32(&r);
        }
        let limit = -(crate::uncertified_limit() as i64);
        let certified = self.is_certified() || self.is_algebraic();
        let m = self.cr.msd(-200).unwrap_or(-200);
        let mut p = m - 40;
        loop {
            let a = self.cr.appr(p);
            let lo = rational_to_f32(&dy(&(&a - 1), p));
            let hi = rational_to_f32(&dy(&(&a + 1), p));
            if lo == hi {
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
    pub fn try_to_decimal(&self, digits: usize) -> Result<String> {
        let scale = BigInt::from(10).pow(digits as u32);
        let n = self.round_scaled(&scale)?;
        Ok(float::format_scaled(&n, digits))
    }
    pub fn to_decimal(&self, digits: usize) -> String {
        self.try_to_decimal(digits).expect("undecidable")
    }

    /// round_half_even(self * scale)
    fn round_scaled(&self, scale: &BigInt) -> Result<BigInt> {
        if let Some(r) = self.to_rational() {
            return Ok(float::round_half_even(&(r * BigRational::from_integer(scale.clone()))));
        }
        let certified = self.is_certified() || self.is_algebraic();
        let y = self.cr.mul(&CR::from_int(scale.clone()));
        let limit = -(crate::uncertified_limit() as i64);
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
    pub fn try_to_scientific(&self, sig: usize) -> Result<String> {
        assert!(sig >= 1);
        let s = self.try_signum()?;
        if s == 0 {
            return Ok(format!("{}e0", float::format_scaled(&BigInt::zero(), sig - 1)));
        }
        let x = self.abs();
        // find k with 10^k <= x < 10^(k+1)
        let m = x.cr.msd_unbounded();
        let mut k = ((m as f64 - 1.0) * std::f64::consts::LOG10_2).floor() as i64;
        let ten = Real::from(10);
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
        let e = sig as i64 - 1 - k;
        let scaled = &x * &ten.powi(e).unwrap();
        let mut n = scaled.round_scaled(&BigInt::one())?;
        if n == BigInt::from(10).pow(sig as u32) {
            n /= 10;
            k += 1;
        }
        let body = float::format_scaled(&n, sig - 1);
        Ok(format!("{}{}e{}", if s < 0 { "-" } else { "" }, body, k))
    }
    pub fn to_scientific(&self, sig: usize) -> String {
        self.try_to_scientific(sig).expect("undecidable")
    }
}

fn dy(a: &BigInt, p: i64) -> BigRational {
    if p >= 0 {
        BigRational::from_integer(a << (p as usize))
    } else {
        BigRational::new(a.clone(), BigInt::one() << ((-p) as usize))
    }
}

fn rational_to_f32(r: &BigRational) -> f32 {
    // Round to f32 exactly: scale so that the result has 24 significant bits.
    let neg = r.is_negative();
    let a = r.abs();
    if a.is_zero() {
        return 0.0;
    }
    let mut e = a.numer().bits() as i64 - a.denom().bits() as i64;
    let two = BigRational::from_integer(BigInt::from(2));
    let pow = |k: i64| if k >= 0 { two.pow(k as i32) } else { BigRational::one() / two.pow((-k) as i32) };
    if a < pow(e) {
        e -= 1;
    }
    if e > 128 {
        return if neg { f32::NEG_INFINITY } else { f32::INFINITY };
    }
    let qe = (e - 23).max(-149);
    let q = float::round_half_even(&(&a / pow(qe)));
    let v = q.to_f64().unwrap() * 2f64.powi(qe as i32); // exact: q < 2^25, power of two
    let v = v as f32; // exact (value representable in f32 or overflow)
    if neg { -v } else { v }
}

trait OddInt {
    fn is_odd_int(&self) -> bool;
}
impl OddInt for BigInt {
    fn is_odd_int(&self) -> bool {
        num_integer::Integer::is_odd(self)
    }
}

// ----- conversions --------------------------------------------------------

impl From<BigRational> for Real {
    fn from(r: BigRational) -> Real {
        Real::from_alg(Alg::Rat(r))
    }
}
impl From<BigInt> for Real {
    fn from(n: BigInt) -> Real {
        Real::from(BigRational::from_integer(n))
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
    fn from_str(s: &str) -> Result<Real> {
        let s = s.trim();
        if let Some((a, b)) = s.split_once('/') {
            let n: BigInt = a.trim().parse().map_err(|_| Error::Parse)?;
            let d: BigInt = b.trim().parse().map_err(|_| Error::Parse)?;
            if d.is_zero() {
                return Err(Error::DivisionByZero);
            }
            return Ok(Real::from(BigRational::new(n, d)));
        }
        let (mant, exp) = match s.find(['e', 'E']) {
            Some(i) => (&s[..i], s[i + 1..].parse::<i64>().map_err(|_| Error::Parse)?),
            None => (s, 0),
        };
        let (neg, mant) = match mant.strip_prefix('-') {
            Some(m) => (true, m),
            None => (false, mant.strip_prefix('+').unwrap_or(mant)),
        };
        let (ip, fp) = mant.split_once('.').unwrap_or((mant, ""));
        if ip.is_empty() && fp.is_empty() {
            return Err(Error::Parse);
        }
        if !ip.chars().chain(fp.chars()).all(|c| c.is_ascii_digit()) {
            return Err(Error::Parse);
        }
        let digits: BigInt = format!("0{ip}{fp}").parse().map_err(|_| Error::Parse)?;
        let e10 = exp - fp.len() as i64;
        let ten = BigInt::from(10);
        let r = if e10 >= 0 {
            BigRational::from_integer(digits * ten.pow(e10 as u32))
        } else {
            BigRational::new(digits, ten.pow((-e10) as u32))
        };
        Ok(Real::from(if neg { -r } else { r }))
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
    type Output = Real;
    fn neg(self) -> Real {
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
    fn sum<I: Iterator<Item = Real>>(iter: I) -> Real {
        iter.fold(Real::zero(), |a, b| a + b)
    }
}
impl std::iter::Product for Real {
    fn product<I: Iterator<Item = Real>>(iter: I) -> Real {
        iter.fold(Real::one(), |a, b| a * b)
    }
}

/// Exact equality. Panics if undecidable (only possible for uncertified values).
impl PartialEq for Real {
    fn eq(&self, o: &Real) -> bool {
        self.try_eq(o).expect("equality undecidable for uncertified values")
    }
}
/// Exact ordering; `None` only when undecidable (uncertified values).
impl PartialOrd for Real {
    fn partial_cmp(&self, o: &Real) -> Option<Ordering> {
        self.try_cmp(o).ok()
    }
}

impl fmt::Display for Real {
    /// `{}` prints exact rationals with terminating expansions exactly and
    /// everything else correctly rounded to 20 decimals; `{:.N}` prints
    /// exactly N correctly-rounded decimals.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let digits = match f.precision() {
            Some(d) => d,
            None => {
                if let Some(r) = self.to_rational() {
                    // terminating decimal?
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
                } else {
                    20
                }
            }
        };
        match self.try_to_decimal(digits) {
            Ok(s) => f.write_str(&s),
            Err(_) => write!(f, "~{:.*}", digits, self.to_f64()),
        }
    }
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
