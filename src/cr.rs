//! Constructive ("computable") real numbers.
//!
//! A [`CR`] is a lazily evaluated expression DAG.  Every node can produce an
//! approximation at any requested precision: `appr(p)` returns an integer `n`
//! such that `|x - n * 2^p| < 2^p`.  Smaller (more negative) `p` means more
//! precision.  Approximations are cached per node, so asking again for the
//! same or lower precision is cheap.
//!
//! This layer alone is the classic "unlimited precision" representation: it can
//! always produce more digits, but it can never prove that a number is exactly
//! zero.  Exactness is provided on top of it by the symbolic layer
//! (`field`/`gens`/`algebraic`), which decides zero-ness; the numeric layer is
//! then only ever asked to determine the sign of numbers already known to be
//! non-zero, which always terminates.

use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::fmt;
use std::sync::{Arc, Mutex, OnceLock};

/// A computable real number.
#[derive(Clone)]
pub struct CR(Arc<Node>);

/// Largest `exp` argument (in absolute value) that is evaluated numerically.
const EXP_ARG_LIMIT: i64 = 1_000_000_000_000_000;
// reason: 1e15 is exactly representable as f64.
#[allow(clippy::cast_precision_loss)]
const EXP_ARG_LIMIT_F: f64 = EXP_ARG_LIMIT as f64;

struct Node {
    kind: Kind,
    /// Height of the expression tree below this node.
    depth: u32,
    /// Whether approximating this node may exceed the `exp` argument limit
    /// (it contains `exp(x)` with `x` around 1e15 or more).
    huge: bool,
    cache: Mutex<Option<(i64, BigInt)>>,
    /// Lazily computed argument reduction data for transcendental functions.
    reduced: OnceLock<Reduced>,
}

enum Reduced {
    /// exp(x) = 2^k * exp(y)
    Exp(i64, CR),
    /// ln(x) = k*ln2 + 2*atanh(z)
    Ln(i64, CR),
    /// x = k*pi/2 + y
    Trig(i64, CR),
    /// atan(x) = offset + 4*atan(y)    (offset is +-pi/2 or 0)
    Atan(i32, CR),
}

enum Kind {
    Int(BigInt),
    Rational(BigRational),
    Shift(CR, i64),
    Add(CR, CR),
    Neg(CR),
    Mul(CR, CR),
    Inv(CR),
    Sqrt(CR),
    Exp(CR),
    Ln(CR),
    Sin(CR),
    Cos(CR),
    Atan(CR),
    Pi,
    Ln2,
    /// A real root of an integer polynomial, located by an isolating interval.
    Root(Arc<RootData>),
}

/// Data for an algebraic root refined by bisection.
pub struct RootData {
    poly: Vec<BigInt>,
    /// (lo, hi, sign of poly at lo); the root lies in [lo, hi].
    state: Mutex<(BigRational, BigRational, i32)>,
}

// ---------------------------------------------------------------------------
// integer helpers

/// Number of bits of |n| (0 for 0).
pub(crate) fn bitlen(n: &BigInt) -> i64 {
    i64::try_from(n.bits()).expect("bit length exceeds i64::MAX")
}

/// `n * 2^k`, rounded to the nearest integer (ties away from zero, irrelevant).
pub(crate) fn shift_round(n: &BigInt, k: i64) -> BigInt {
    if k >= 0 {
        n << k
    } else {
        let k = -k;
        let half = BigInt::one() << (k - 1);
        (n + half).div_floor(&(BigInt::one() << k))
    }
}

/// Rounded division `n / d` (d != 0).
pub(crate) fn round_div(n: &BigInt, d: &BigInt) -> BigInt {
    let (n, d): (BigInt, BigInt) = if d.is_negative() { (-n, -d) } else { (n.clone(), d.clone()) };
    let two = BigInt::from(2);
    (&two * n + &d).div_floor(&(&two * d))
}

fn pow2(k: i64) -> BigInt {
    BigInt::one() << k
}

fn rat_appr(r: &BigRational, p: i64) -> BigInt {
    // round(r * 2^-p)
    if p <= 0 { round_div(&(r.numer() << -p), r.denom()) } else { round_div(r.numer(), &(r.denom() << p)) }
}

/// Guard bits for a series with roughly `n` terms.
fn guard(p: i64) -> i64 {
    let n = p.unsigned_abs() + 64;
    (64 - i64::from(n.leading_zeros())) + 6
}

// ---------------------------------------------------------------------------

impl CR {
    fn new(kind: Kind) -> Self {
        let depth = match &kind {
            Kind::Int(_) | Kind::Rational(_) | Kind::Pi | Kind::Ln2 | Kind::Root(_) => 0,
            Kind::Shift(a, _)
            | Kind::Neg(a)
            | Kind::Inv(a)
            | Kind::Sqrt(a)
            | Kind::Exp(a)
            | Kind::Ln(a)
            | Kind::Sin(a)
            | Kind::Cos(a)
            | Kind::Atan(a) => a.0.depth + 1,
            Kind::Add(a, b) | Kind::Mul(a, b) => a.0.depth.max(b.0.depth) + 1,
        };
        let huge = match &kind {
            Kind::Int(_) | Kind::Rational(_) | Kind::Pi | Kind::Ln2 | Kind::Root(_) => false,
            // Decided once, at construction: |appr(0) - x| < 1, and evaluation
            // refuses arguments whose appr(-4)/16 exceeds 1e15.
            Kind::Exp(a) => a.0.huge || a.appr(0) > BigInt::from(EXP_ARG_LIMIT - 2),
            Kind::Shift(a, _)
            | Kind::Neg(a)
            | Kind::Inv(a)
            | Kind::Sqrt(a)
            | Kind::Ln(a)
            | Kind::Sin(a)
            | Kind::Cos(a)
            | Kind::Atan(a) => a.0.huge,
            Kind::Add(a, b) | Kind::Mul(a, b) => a.0.huge || b.0.huge,
        };
        Self(Arc::new(Node { kind, depth, huge, cache: Mutex::new(None), reduced: OnceLock::new() }))
    }

    /// Whether approximating this number may panic because it contains an
    /// exponential of an argument too large to evaluate (about 1e15 or more).
    /// Such numbers can still be handled symbolically.
    #[must_use]
    pub fn is_huge(&self) -> bool {
        self.0.huge
    }

    /// The exact integer `n`.
    pub fn from_int(n: impl Into<BigInt>) -> Self {
        Self::new(Kind::Int(n.into()))
    }

    /// The exact rational `r`.
    #[must_use]
    pub fn from_rational(r: BigRational) -> Self {
        if r.is_integer() { Self::new(Kind::Int(r.to_integer())) } else { Self::new(Kind::Rational(r)) }
    }

    /// The constant pi (shared, cached node).
    pub fn pi() -> Self {
        static PI: OnceLock<CR> = OnceLock::new();
        PI.get_or_init(|| Self::new(Kind::Pi)).clone()
    }

    /// The constant ln 2 (shared, cached node).
    pub fn ln2() -> Self {
        static LN2: OnceLock<CR> = OnceLock::new();
        LN2.get_or_init(|| Self::new(Kind::Ln2)).clone()
    }

    /// Sum `self + o`.
    #[must_use]
    pub fn add(&self, o: &Self) -> Self {
        Self::new(Kind::Add(self.clone(), o.clone()))
    }
    /// Difference `self - o`.
    #[must_use]
    pub fn sub(&self, o: &Self) -> Self {
        self.add(&o.neg())
    }
    /// Negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self::new(Kind::Neg(self.clone()))
    }
    /// Product `self * o`.
    #[must_use]
    pub fn mul(&self, o: &Self) -> Self {
        Self::new(Kind::Mul(self.clone(), o.clone()))
    }
    /// Reciprocal. Diverges (never terminates when evaluated) if `self == 0`.
    #[must_use]
    pub fn inv(&self) -> Self {
        Self::new(Kind::Inv(self.clone()))
    }
    /// Quotient `self / o`. Diverges when evaluated if `o == 0`.
    #[must_use]
    pub fn div(&self, o: &Self) -> Self {
        self.mul(&o.inv())
    }
    /// `self * 2^k`.
    #[must_use]
    pub fn shift(&self, k: i64) -> Self {
        Self::new(Kind::Shift(self.clone(), k))
    }
    /// Square root; requires `self >= 0`.
    #[must_use]
    pub fn sqrt(&self) -> Self {
        Self::new(Kind::Sqrt(self.clone()))
    }
    /// Exponential function.
    #[must_use]
    pub fn exp(&self) -> Self {
        Self::new(Kind::Exp(self.clone()))
    }
    /// Natural logarithm; requires `self > 0`.
    #[must_use]
    pub fn ln(&self) -> Self {
        Self::new(Kind::Ln(self.clone()))
    }
    /// Sine.
    #[must_use]
    pub fn sin(&self) -> Self {
        Self::new(Kind::Sin(self.clone()))
    }
    /// Cosine.
    #[must_use]
    pub fn cos(&self) -> Self {
        Self::new(Kind::Cos(self.clone()))
    }
    /// Arctangent.
    #[must_use]
    pub fn atan(&self) -> Self {
        Self::new(Kind::Atan(self.clone()))
    }

    /// Integer power by repeated squaring.
    #[must_use]
    pub fn powi(&self, e: i64) -> Self {
        if e < 0 {
            return self.inv().powi_u(e.unsigned_abs());
        }
        self.powi_u(e.unsigned_abs())
    }

    fn powi_u(&self, mut e: u64) -> Self {
        let mut result = Self::from_int(1);
        let mut base = self.clone();
        let mut first = true;
        while e > 0 {
            if e & 1 == 1 {
                result = if first { base.clone() } else { result.mul(&base) };
                first = false;
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        result
    }

    /// `self^q` for rational `q`; for non-integer `q` requires `self > 0`.
    ///
    /// # Panics
    ///
    /// Panics if `q` has denominator 2 and its numerator does not fit in an
    /// `i64`.
    #[must_use]
    pub fn pow_rational(&self, q: &BigRational) -> Self {
        if q.is_integer()
            && let Some(e) = q.to_integer().to_i64()
        {
            return self.powi(e);
        }
        if *q.denom() == BigInt::from(2) {
            let s = self.sqrt();
            return s.powi(q.numer().to_i64().expect("exponent too large"));
        }
        self.ln().mul(&Self::from_rational(q.clone())).exp()
    }

    /// A real root of `poly` known to be the unique root in `(lo, hi]`, with
    /// `poly(hi) != 0` (or `lo == hi`).  `lo` may itself be a (different)
    /// root, as happens for adjacent isolating intervals.
    #[must_use]
    pub fn root(poly: Vec<BigInt>, lo: BigRational, hi: BigRational) -> Self {
        let mut s = poly_sign_at(&poly, &lo);
        if s == 0 && lo != hi {
            // The polynomial has the sign opposite to poly(hi) just right of
            // lo, i.e. on (lo, root); bisect against that sign so we converge
            // to the root inside the interval rather than to lo.
            s = -poly_sign_at(&poly, &hi);
        }
        Self::new(Kind::Root(Arc::new(RootData { poly, state: Mutex::new((lo, hi, s)) })))
    }

    /// Returns `n` with `|self - n*2^p| < 2^p`.
    ///
    /// # Panics
    ///
    /// Panics if the node's cache mutex is poisoned, or if evaluation hits a
    /// domain error (square root of a negative number, logarithm of a
    /// non-positive number, exponential of a huge argument).
    #[must_use]
    pub fn appr(&self, p: i64) -> BigInt {
        if self.0.depth > crate::DEEP_RECURSION {
            return crate::with_big_stack(|| self.appr_inner(p));
        }
        self.appr_inner(p)
    }

    fn appr_inner(&self, p: i64) -> BigInt {
        {
            let c = self.0.cache.lock().unwrap();
            if let Some((cp, ca)) = c.as_ref() {
                if *cp == p {
                    return ca.clone();
                }
                if *cp < p {
                    return shift_round(ca, cp - p);
                }
            }
        }
        let v = self.eval(p);
        let mut c = self.0.cache.lock().unwrap();
        match c.as_ref() {
            Some((cp, _)) if *cp <= p => {}
            _ => *c = Some((p, v.clone())),
        }
        v
    }

    /// Like `appr` but as a rational interval center `n * 2^p` (convenience).
    #[must_use]
    pub fn approx_rational(&self, p: i64) -> BigRational {
        let n = self.appr(p);
        if p >= 0 { BigRational::from_integer(n << p) } else { BigRational::new(n, pow2(-p)) }
    }

    /// The most significant bit position: returns `m` with
    /// `2^(m-1) < |x| < 2^(m+2)`, searching down to precision `limit`.
    /// Returns `None` if `|x| < 2^(limit+1)` (roughly) — i.e. not yet found.
    ///
    /// # Panics
    ///
    /// Panics under the same conditions as [`CR::appr`].
    #[must_use]
    pub fn msd(&self, limit: i64) -> Option<i64> {
        let mut p: i64 = 0;
        let mut step: i64 = 16;
        if let Some((cp, _)) = self.0.cache.lock().unwrap().as_ref() {
            p = (*cp).min(0);
        }
        loop {
            let q = p.max(limit);
            let a = self.appr(q);
            if a.abs() >= BigInt::from(2) {
                return Some(q + bitlen(&a) - 1);
            }
            if q <= limit {
                return None;
            }
            p -= step;
            step *= 2;
        }
    }

    /// `msd` without a limit: diverges if `x == 0`.
    ///
    /// # Panics
    ///
    /// Panics under the same conditions as [`CR::appr`], or if `x` cannot be
    /// separated from zero at precision `i64::MIN / 4` (for `x == 0` the
    /// search exhausts memory long before that).
    #[must_use]
    pub fn msd_unbounded(&self) -> i64 {
        self.msd(i64::MIN / 4).expect("unreachable")
    }

    /// Sign of the number, searching down to precision `limit`; `None` if
    /// `|x|` could not be separated from zero at that precision.
    #[must_use]
    pub fn sign_limited(&self, limit: i64) -> Option<i32> {
        let m = self.msd(limit)?;
        // |x| > 2^(m-1), so x·2^-(m-1) has magnitude > 1 and any `appr(m-1)`
        // (within 1 of it) is non-zero with the sign of x.  msd evaluated at a
        // precision <= m-1, so this is answered from the cache.
        let a = self.appr(m - 1);
        Some(if a.is_positive() { 1 } else { -1 })
    }

    /// Sign of a number known to be non-zero (diverges if it is zero).
    ///
    /// # Panics
    ///
    /// Panics under the same conditions as [`CR::msd_unbounded`].
    #[must_use]
    pub fn sign_nonzero(&self) -> i32 {
        self.sign_limited(i64::MIN / 4).unwrap()
    }

    fn eval(&self, p: i64) -> BigInt {
        match &self.0.kind {
            Kind::Int(n) => shift_round(n, -p),
            Kind::Rational(r) => rat_appr(r, p),
            Kind::Shift(x, k) => x.appr(p - k),
            Kind::Neg(x) => -x.appr(p),
            Kind::Add(a, b) => shift_round(&(a.appr(p - 2) + b.appr(p - 2)), -2),
            Kind::Mul(x, y) => eval_mul(x, y, p),
            Kind::Inv(x) => eval_inv(x, p),
            Kind::Sqrt(x) => eval_sqrt(x, p),
            Kind::Exp(x) => self.eval_exp(x, p),
            Kind::Ln(x) => self.eval_ln(x, p),
            Kind::Sin(x) => self.eval_trig(x, p, true),
            Kind::Cos(x) => self.eval_trig(x, p, false),
            Kind::Atan(x) => self.eval_atan(x, p),
            Kind::Pi => eval_pi(p),
            Kind::Ln2 => eval_ln2(p),
            Kind::Root(r) => eval_root(r, p),
        }
    }

    fn eval_exp(&self, x: &Self, p: i64) -> BigInt {
        // Very negative arguments: exp(x) < 2^(x/ln 2) is far below any
        // precision that can actually be requested, so the answer is 0.
        let xf = x.appr(-4).to_f64().unwrap_or(f64::INFINITY) / 16.0;
        if xf < -1e15 {
            // reason: -1.4e15 < p is checked against a float bound well inside i64
            #[allow(clippy::cast_precision_loss)]
            let p_f = p as f64;
            assert!(p_f > xf * std::f64::consts::LOG2_E + 2.0, "exp argument too large");
            return BigInt::zero();
        }
        let red = self.0.reduced.get_or_init(|| {
            let a = x.appr(-4);
            let xf = a.to_f64().unwrap_or(f64::INFINITY) / 16.0;
            assert!(xf.is_finite() && xf.abs() <= EXP_ARG_LIMIT_F, "exp argument too large");
            // reason: |xf| <= 1e15 (asserted above), so the rounded quotient is far
            // inside the i64 range.
            #[allow(clippy::cast_possible_truncation)]
            let k = (xf / std::f64::consts::LN_2).round() as i64;
            let y = x.sub(&Self::ln2().mul(&Self::from_int(k)));
            Reduced::Exp(k, y)
        });
        let Reduced::Exp(k, y) = red else { unreachable!() };
        let q = p - k; // precision wanted for exp(y), |y| < 0.45
        if q >= 1 {
            return BigInt::zero();
        }
        let g = guard(q);
        let w = q - g;
        let yy = y.appr(w);
        let one = pow2(-w);
        let mut sum = one.clone();
        let mut term = one;
        let mut n: u64 = 1;
        loop {
            term = shift_round(&(&term * &yy), w);
            term /= BigInt::from(n);
            if term.is_zero() {
                break;
            }
            sum += &term;
            n += 1;
        }
        shift_round(&sum, -g)
    }

    fn eval_ln(&self, x: &Self, p: i64) -> BigInt {
        let red = self.0.reduced.get_or_init(|| {
            let m = x.msd_unbounded();
            let a = x.appr(m - 4);
            assert!(a.is_positive(), "logarithm of a non-positive number");
            let k = bitlen(&a) + (m - 4) - 1;
            let u = x.shift(-k);
            let one = Self::from_int(1);
            let z = u.sub(&one).mul(&u.add(&one).inv());
            Reduced::Ln(k, z)
        });
        let Reduced::Ln(k, z) = red else { unreachable!() };
        let kbits = 64 - i64::from((k.unsigned_abs()).leading_zeros());
        let g = guard(p) + 2;
        let w = p - g;
        let zz = z.appr(w);
        // 2*atanh(z) = 2 * sum z^(2n+1)/(2n+1)
        let z2 = shift_round(&(&zz * &zz), w);
        let mut power = zz;
        let mut sum = BigInt::zero();
        let mut n: u64 = 0;
        loop {
            let t: BigInt = &power / BigInt::from(2 * n + 1);
            if t.is_zero() {
                break;
            }
            sum += t;
            power = shift_round(&(&power * &z2), w);
            n += 1;
        }
        let mut total = sum * 2;
        if *k != 0 {
            let kl = Self::ln2().appr(w - kbits) * BigInt::from(*k);
            total += shift_round(&kl, -kbits);
        }
        shift_round(&total, -g)
    }

    fn trig_reduce(&self, x: &Self) -> &Reduced {
        self.0.reduced.get_or_init(|| {
            // k = round(x / (π/2)) computed exactly with big integers
            let q = x.mul(&Self::pi().inv()).shift(1);
            let k = shift_round(&q.appr(-4), -4);
            let y = x.sub(&Self::pi().shift(-1).mul(&Self::from_int(k.clone())));
            let k4 = num_integer::Integer::mod_floor(&k, &BigInt::from(4)).to_i64().unwrap();
            Reduced::Trig(k4, y)
        })
    }

    fn eval_trig(&self, x: &Self, p: i64, is_sin: bool) -> BigInt {
        let Reduced::Trig(k, y) = self.trig_reduce(x) else { unreachable!() };
        let k = k.rem_euclid(4);
        // sin(y + k pi/2), cos(y + k pi/2)
        let (use_sin, negate) = match (is_sin, k) {
            (true, 0) | (false, 3) => (true, false),
            (true, 1) | (false, 0) => (false, false),
            (true, 2) | (false, 1) => (true, true),
            (true, 3) | (false, 2) => (false, true),
            _ => unreachable!("k is reduced mod 4"),
        };
        if p >= 1 {
            return BigInt::zero();
        }
        let g = guard(p);
        let w = p - g;
        let yy = y.appr(w);
        let y2 = shift_round(&(&yy * &yy), w);
        let (mut term, mut n) = if use_sin { (yy, 1u64) } else { (pow2(-w), 0u64) };
        let mut sum = BigInt::zero();
        let mut sign_pos = true;
        loop {
            if term.is_zero() {
                break;
            }
            if sign_pos {
                sum += &term;
            } else {
                sum -= &term;
            }
            sign_pos = !sign_pos;
            term = shift_round(&(&term * &y2), w);
            term /= BigInt::from((n + 1) * (n + 2));
            n += 2;
        }
        let r = shift_round(&sum, -g);
        if negate { -r } else { r }
    }

    fn eval_atan(&self, x: &Self, p: i64) -> BigInt {
        let red = self.0.reduced.get_or_init(|| {
            let a = x.appr(-4);
            let (off, t) = if a > BigInt::from(16) {
                (1, x.inv().neg())
            } else if a < BigInt::from(-16) {
                (-1, x.inv().neg())
            } else {
                (0, x.clone())
            };
            // two halvings: atan t = 2 atan(t / (1 + sqrt(1+t^2)))
            let one = Self::from_int(1);
            let h = |t: &Self| t.mul(&one.add(&one.add(&t.mul(t)).sqrt()).inv());
            Reduced::Atan(off, h(&h(&t)))
        });
        let Reduced::Atan(off, y) = red else { unreachable!() };
        let g = guard(p) + 3;
        let w = p - g;
        let yy = y.appr(w);
        let y2 = shift_round(&(&yy * &yy), w);
        let mut power = yy;
        let mut sum = BigInt::zero();
        let mut n: u64 = 0;
        loop {
            let t: BigInt = &power / BigInt::from(2 * n + 1);
            if t.is_zero() {
                break;
            }
            if n.is_multiple_of(2) {
                sum += t;
            } else {
                sum -= t;
            }
            power = shift_round(&(&power * &y2), w);
            n += 1;
        }
        let mut total = sum * 4;
        if *off != 0 {
            // pi/2 at precision w: appr of pi at precision w+1
            let hp = Self::pi().appr(w + 1);
            if *off > 0 {
                total += hp;
            } else {
                total -= hp;
            }
        }
        shift_round(&total, -g)
    }
}

fn eval_mul(x: &CR, y: &CR, p: i64) -> BigInt {
    let q0 = p.div_euclid(2) - 2;
    let ax = x.appr(q0);
    let ux = q0 + bitlen(&(ax.abs() + 1u32));
    let qy = p - ux - 4;
    let ay = y.appr(qy);
    let uy = qy + bitlen(&(ay.abs() + 1u32));
    let px = p - uy - 3;
    let py = p - ux - 3;
    let xx = x.appr(px);
    let yy = y.appr(py);
    shift_round(&(xx * yy), px + py - p)
}

fn eval_inv(x: &CR, p: i64) -> BigInt {
    let m = x.msd_unbounded();
    if p > 1 - m {
        return BigInt::zero();
    }
    let q = (p + 2 * m - 4).min(m - 2);
    let a = x.appr(q);
    // round(2^(-p-q) / a)
    let e = -p - q;
    if e >= 0 { round_div(&pow2(e), &a) } else { round_div(&BigInt::one(), &(a << -e)) }
}

fn eval_sqrt(x: &CR, p: i64) -> BigInt {
    let Some(m) = x.msd(2 * p - 2) else {
        return BigInt::zero();
    };
    let mut q = (p - 3 + m.div_euclid(2)).min(m - 2);
    if (q - 2 * p + 4).rem_euclid(2) == 1 {
        q -= 1;
    }
    let a = x.appr(q);
    assert!(!a.is_negative(), "square root of a negative number");
    let shift = q - 2 * p + 4;
    debug_assert!(shift >= 0);
    let n: BigInt = a << shift;
    let r = n.sqrt();
    shift_round(&r, -2)
}

/// atan(1/n) * 2^-w, truncated series; error bounded by 2*terms units.
fn atan_inv(n: u64, w: i64) -> BigInt {
    let n_big = BigInt::from(n);
    let n2 = BigInt::from(n * n);
    let mut power = pow2(-w) / &n_big;
    let mut sum = BigInt::zero();
    let mut k: u64 = 0;
    loop {
        let t: BigInt = &power / BigInt::from(2 * k + 1);
        if t.is_zero() {
            break;
        }
        if k.is_multiple_of(2) {
            sum += t;
        } else {
            sum -= t;
        }
        power /= &n2;
        k += 1;
    }
    sum
}

fn eval_pi(p: i64) -> BigInt {
    if p > 0 {
        // error < 2^-p + 1/2 <= 1 unit after the rounding shift
        return shift_round(&eval_pi(0), -p);
    }
    let g = guard(p) + 6;
    let w = p - g;
    let s = atan_inv(5, w) * 16 - atan_inv(239, w) * 4;
    shift_round(&s, -g)
}

fn eval_ln2(p: i64) -> BigInt {
    if p > 0 {
        return shift_round(&eval_ln2(0), -p);
    }
    // ln 2 = 2 atanh(1/3)
    let g = guard(p) + 3;
    let w = p - g;
    let mut power = pow2(-w) / 3;
    let mut sum = BigInt::zero();
    let mut k: u64 = 0;
    loop {
        let t: BigInt = &power / BigInt::from(2 * k + 1);
        if t.is_zero() {
            break;
        }
        sum += t;
        power /= 9;
        k += 1;
    }
    shift_round(&(sum * 2), -g)
}

/// sign of poly(r) for rational r.
pub(crate) fn poly_sign_at(poly: &[BigInt], r: &BigRational) -> i32 {
    // evaluate numerator: sum c_i n^i d^(deg-i)
    let n = r.numer();
    let d = r.denom();
    let deg = poly.len().saturating_sub(1);
    let mut acc = BigInt::zero();
    let mut dpow = BigInt::one();
    // Horner in homogeneous form: acc = acc*n + c_i * d^(deg-i), going from high degree
    let mut dpows = Vec::with_capacity(deg + 1);
    for _ in 0..=deg {
        dpows.push(dpow.clone());
        dpow *= d;
    }
    for i in (0..poly.len()).rev() {
        acc = acc * n + &poly[i] * &dpows[deg - i];
    }
    match acc.sign() {
        Sign::Plus => 1,
        Sign::Minus => -1,
        Sign::NoSign => 0,
    }
}

fn eval_root(r: &RootData, p: i64) -> BigInt {
    let width_target =
        if p >= 0 { BigRational::from_integer(pow2(p)) } else { BigRational::new(BigInt::one(), pow2(-p)) };
    let (lo, hi) = {
        let mut st = r.state.lock().unwrap();
        let two = BigRational::from_integer(BigInt::from(2));
        while &st.1 - &st.0 >= width_target {
            let mid = (&st.0 + &st.1) / &two;
            let s = poly_sign_at(&r.poly, &mid);
            if s == 0 {
                st.0 = mid.clone();
                st.1 = mid;
                break;
            } else if s == st.2 {
                st.0 = mid;
            } else {
                st.1 = mid;
            }
        }
        (st.0.clone(), st.1.clone())
    };
    let two = BigRational::from_integer(BigInt::from(2));
    rat_appr(&((lo + hi) / two), p)
}

impl fmt::Debug for CR {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let a = self.approx_rational(-64);
        write!(f, "CR(~{})", a.to_f64().unwrap_or(f64::NAN))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn close(x: &CR, v: f64) {
        let a = x.approx_rational(-60).to_f64().unwrap();
        assert!((a - v).abs() <= 1e-12 * v.abs().max(1.0), "{a} vs {v}");
    }

    #[test]
    fn basics() {
        close(&CR::pi(), std::f64::consts::PI);
        close(&CR::ln2(), std::f64::consts::LN_2);
        close(&CR::from_int(2).sqrt(), std::f64::consts::SQRT_2);
        close(&CR::from_int(1).exp(), std::f64::consts::E);
        close(&CR::from_int(-3).exp(), (-3f64).exp());
        close(&CR::from_int(10).ln(), 10f64.ln());
        close(&CR::from_rational(BigRational::new(1.into(), 7.into())).ln(), (1.0f64 / 7.0).ln());
        close(&CR::from_int(1).sin(), 1f64.sin());
        close(&CR::from_int(5).cos(), 5f64.cos());
        close(&CR::from_int(3).atan(), 3f64.atan());
        close(&CR::from_int(-1).atan(), (-1f64).atan());
        close(&CR::from_int(7).inv(), 1.0 / 7.0);
        close(&CR::from_int(3).mul(&CR::pi()), 3.0 * std::f64::consts::PI);
    }

    #[test]
    fn high_precision_pi() {
        // first 50 decimals of pi
        let a = CR::pi().appr(-200);
        let digits = (a * BigInt::from(10).pow(50)) >> 200usize;
        assert_eq!(digits.to_string(), "314159265358979323846264338327950288419716939937510");
    }
}
