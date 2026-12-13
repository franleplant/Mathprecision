//! Exact real algebraic numbers.
//!
//! An irrational real algebraic number is stored as a square-free primitive
//! integer polynomial having it as a root, together with a [`CR`] that
//! approximates it.  Because the polynomial has finitely many roots, a
//! sufficiently good approximation isolates the number from the other roots
//! (checked exactly with Sturm sequences), so equality, sign and all field
//! operations are decidable — no conjecture is involved here.
//!
//! Invariant: [`Alg::Irr`] values are never rational; rational values are
//! always represented as [`Alg::Rat`].  In particular `Irr` is never zero.

use crate::cr::CR;
use crate::poly::{self, IPoly};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::fmt;
use std::sync::{Arc, OnceLock};

#[derive(Clone)]
pub enum Alg {
    Rat(BigRational),
    Irr(Arc<AlgNum>),
}

pub struct AlgNum {
    poly: IPoly,
    cr: CR,
    sturm: OnceLock<Vec<IPoly>>,
    iso: OnceLock<(BigRational, BigRational)>,
}

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// Simplest rational (smallest denominator) in the closed interval [lo, hi].
pub fn simplest_between(lo: &BigRational, hi: &BigRational) -> BigRational {
    simplest_between_bounded(lo, hi, None).expect("unbounded search always succeeds")
}

/// The simplest rational in `[lo, hi]`, or `None` if its denominator would exceed
/// `max_den`. Iterative continued-fraction walk on integer pairs (no gcds).
pub fn simplest_between_bounded(lo: &BigRational, hi: &BigRational, max_den: Option<&BigInt>) -> Option<BigRational> {
    debug_assert!(lo <= hi);
    if !lo.is_positive() && !hi.is_negative() {
        return Some(BigRational::zero());
    }
    if hi.is_negative() {
        return simplest_between_bounded(&-hi, &-lo, max_den).map(|r| -r);
    }
    // 0 < lo <= hi. Interval [a/b, c/d].
    let (mut a, mut b) = (lo.numer().clone(), lo.denom().clone());
    let (mut c, mut d) = (hi.numer().clone(), hi.denom().clone());
    // Convergents p/q of the terms collected so far.
    let (mut p0, mut q0) = (BigInt::zero(), BigInt::one());
    let (mut p1, mut q1) = (BigInt::one(), BigInt::zero());
    loop {
        let (f, r) = a.div_mod_floor(&b);
        let last = if r.is_zero() {
            Some(f.clone())
        } else if (&f + 1u32) * &d <= c {
            Some(&f + 1u32)
        } else {
            None
        };
        let t = last.clone().unwrap_or_else(|| f.clone());
        let p2 = &t * &p1 + &p0;
        let q2 = &t * &q1 + &q0;
        if let Some(m) = max_den {
            if q2 > *m {
                return None;
            }
        }
        if last.is_some() {
            return Some(BigRational::new(p2, q2));
        }
        p0 = std::mem::replace(&mut p1, p2);
        q0 = std::mem::replace(&mut q1, q2);
        // new interval: [d/(c - f d), b/(a - f b)]
        let na = d.clone();
        let nb = &c - &f * &d;
        let nc = b.clone();
        let nd = r;
        a = na;
        b = nb;
        c = nc;
        d = nd;
    }
}

/// For a quadratic irrational: `(r, q)` with `x = r + t`, `t^2 = q`.
fn quad_parts(x: &AlgNum) -> Option<(BigRational, BigRational)> {
    if x.poly.len() != 3 {
        return None;
    }
    let (c, b, a) = (&x.poly[0], &x.poly[1], &x.poly[2]);
    let r = BigRational::new(-b.clone(), a * 2);
    let q = BigRational::new(b * b - a * c * 4, a * a * 4);
    Some((r, q))
}

fn rational_sqrt(q: &BigRational) -> Option<BigRational> {
    if q.is_negative() {
        return None;
    }
    let (n, d) = (q.numer().sqrt(), q.denom().sqrt());
    (&n * &n == *q.numer() && &d * &d == *q.denom()).then(|| BigRational::new(n, d))
}

/// Two quadratic irrationals in the same field: `x = r1 + s1·t`, `y = r2 + t`
/// with `t = y - r2`, `t^2 = q`.  Returns `((r1, s1), (r2, q, sign t))`.
fn quad_pair(x: &AlgNum, y: &AlgNum) -> Option<((BigRational, BigRational), (BigRational, BigRational, i32))> {
    let (r1, q1) = quad_parts(x)?;
    let (r2, q2) = quad_parts(y)?;
    let s = rational_sqrt(&(&q1 / &q2))?;
    // signs of t1 = x - r1 and t2 = y - r2 (both nonzero: x, y irrational)
    let sg1 = x.cr.sub(&CR::from_rational(r1.clone())).sign_nonzero();
    let sg2 = y.cr.sub(&CR::from_rational(r2.clone())).sign_nonzero();
    let s1 = if sg1 == sg2 { s } else { -s };
    Some(((r1, s1), (r2, q2, sg2)))
}

/// The number `c0 + c1·t` with `t = sg·√q` irrational.
fn from_quad(c0: BigRational, c1: BigRational, q: BigRational, sg: i32) -> Alg {
    if c1.is_zero() {
        return Alg::Rat(c0);
    }
    // a shallow approximation (keeps CR trees from growing with repeated arithmetic)
    let c1s = if sg < 0 { -c1.clone() } else { c1.clone() };
    let cr = CR::from_rational(c0.clone()).add(&CR::from_rational(c1s).mul(&CR::from_rational(q.clone()).sqrt()));
    // (X - c0)^2 = c1^2 q
    let k = &c1 * &c1 * &q;
    let coeffs = [&c0 * &c0 - &k, -(&c0 * BigRational::from_integer(BigInt::from(2))), BigRational::one()];
    let l = coeffs.iter().fold(BigInt::one(), |acc, c| acc.lcm(c.denom()));
    let p: IPoly = coeffs.iter().map(|c| (c * BigRational::from_integer(l.clone())).to_integer()).collect();
    Alg::Irr(Arc::new(AlgNum { poly: poly::primitive(&p), cr, sturm: OnceLock::new(), iso: OnceLock::new() }))
}

fn dyadic(a: &BigInt, p: i64) -> BigRational {
    if p >= 0 {
        BigRational::from_integer(a << (p as usize))
    } else {
        BigRational::new(a.clone(), BigInt::one() << ((-p) as usize))
    }
}

impl AlgNum {
    pub fn poly(&self) -> &IPoly {
        &self.poly
    }
    pub fn cr(&self) -> &CR {
        &self.cr
    }
    fn sturm(&self) -> &Vec<IPoly> {
        self.sturm.get_or_init(|| poly::sturm(&self.poly))
    }

    /// An interval (lo, hi] containing this number and no other root of its polynomial.
    pub fn isolating_interval(&self) -> &(BigRational, BigRational) {
        self.iso.get_or_init(|| {
            let mut p = -8i64;
            loop {
                let a = self.cr.appr(p);
                let lo = dyadic(&(&a - 1), p);
                let hi = dyadic(&(&a + 1), p);
                if poly::count_roots(self.sturm(), &lo, &hi) == 1 {
                    return (lo, hi);
                }
                p *= 2;
            }
        })
    }
}

/// Maximum degree of a factor searched for with LLL.
const MAX_FACTOR_DEGREE: usize = 24;

impl AlgNum {
    /// Replace the polynomial by a (usually the minimal) factor having this
    /// number as a root.  Candidates are found with LLL and verified exactly.
    fn reduce_degree(self) -> AlgNum {
        let d = poly::degree(&self.poly);
        if d <= 2 {
            return self;
        }
        let iso = self.isolating_interval().clone();
        let coef_bits = self.poly.iter().map(|c| c.bits()).max().unwrap_or(0) as i64 + 8;
        let mag = self.cr.msd(-64).unwrap_or(0).max(0);
        let candidates = crate::modfactor::possible_factor_degrees(&self.poly);
        for k in candidates.into_iter().filter(|&k| k >= 2 && k <= MAX_FACTOR_DEGREE) {
            let k64 = k as i64;
            // Mignotte: factor coefficients have at most ~ k + coef_bits bits.
            let hbits = k64 + coef_bits;
            let prec = (k64 + 1) * (hbits + k64 / 2 + 8) + 32 + k64 * mag;
            let vals: Vec<BigInt> = (0..=k).map(|i| self.cr.powi(i as i64).appr(-prec)).collect();
            let Some(c) = crate::lll::integer_relation(&vals) else { continue };
            let q = poly::trim(c);
            if poly::degree(&q) < 1 || q.is_empty() {
                continue;
            }
            let g = poly::gcd(&self.poly, &q);
            let dg = poly::degree(&g);
            if dg >= 1 && dg < d && poly::count_roots(&poly::sturm(&g), &iso.0, &iso.1) == 1 {
                let n = AlgNum { poly: g, cr: self.cr.clone(), sturm: OnceLock::new(), iso: OnceLock::new() };
                let _ = n.iso.set(iso);
                return n;
            }
        }
        self
    }
}

impl Alg {
    pub fn from_int(n: i64) -> Alg {
        Alg::Rat(rat(n))
    }
    pub fn zero() -> Alg {
        Alg::Rat(BigRational::zero())
    }
    pub fn one() -> Alg {
        Alg::Rat(BigRational::one())
    }

    /// Build from a polynomial (any; it is made square-free) and an
    /// approximation `cr` converging to one of its real roots.
    pub fn from_poly_cr(p: &[BigInt], cr: CR) -> Alg {
        let p = poly::squarefree(p);
        assert!(poly::degree(&p) >= 1, "algebraic number needs a nonconstant polynomial");
        if poly::degree(&p) == 1 {
            return Alg::Rat(BigRational::new(-p[0].clone(), p[1].clone()));
        }
        let n = AlgNum { poly: p, cr, sturm: OnceLock::new(), iso: OnceLock::new() };
        // rationality test: any rational root has denominator | lc.
        let lc = n.poly.last().unwrap().abs();
        let prec = -(2 * lc.bits() as i64) - 4;
        let a = n.cr.appr(prec);
        let lo = dyadic(&(&a - 1), prec);
        let hi = dyadic(&(&a + 1), prec);
        let c = simplest_between_bounded(&lo, &hi, Some(&lc));
        if let Some(c) = c.filter(|c| poly::sign_at(&n.poly, c) == 0) {
            // c is a root in an interval of width < 1/lc^2 that contains x.
            // x is either c or another root; decide with the isolating interval.
            let (ilo, ihi) = n.isolating_interval().clone();
            if c > ilo && c <= ihi {
                return Alg::Rat(c);
            }
        }
        Alg::Irr(Arc::new(n.reduce_degree()))
    }

    /// All real roots of an integer polynomial, in increasing order.
    pub fn roots_of(p: &[BigInt]) -> Vec<Alg> {
        let p = poly::squarefree(p);
        if poly::degree(&p) == 0 {
            return vec![];
        }
        let mut ivs = poly::isolate_roots(&p);
        // Intervals are (lo, hi] and disjoint, but a rational root found at a
        // split point is returned as (r, r) while its neighbour is (r, b]; both
        // share lo = r, so order by the right endpoint.
        ivs.sort_by(|a, b| a.1.cmp(&b.1));
        ivs.into_iter()
            .map(|(lo, hi)| {
                if lo == hi {
                    Alg::Rat(lo)
                } else {
                    Alg::from_poly_cr(&p, CR::root(p.clone(), lo, hi))
                }
            })
            .collect()
    }

    pub fn as_rational(&self) -> Option<&BigRational> {
        match self {
            Alg::Rat(r) => Some(r),
            Alg::Irr(_) => None,
        }
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, Alg::Rat(r) if r.is_zero())
    }

    pub fn is_one(&self) -> bool {
        matches!(self, Alg::Rat(r) if r.is_one())
    }

    pub fn degree(&self) -> usize {
        match self {
            Alg::Rat(_) => 1,
            Alg::Irr(a) => poly::degree(&a.poly),
        }
    }

    /// A polynomial (square-free, primitive) with this number as a root.
    pub fn poly(&self) -> IPoly {
        match self {
            Alg::Rat(r) => vec![-r.numer().clone(), r.denom().clone()],
            Alg::Irr(a) => a.poly.clone(),
        }
    }

    pub fn cr(&self) -> CR {
        match self {
            Alg::Rat(r) => CR::from_rational(r.clone()),
            Alg::Irr(a) => a.cr.clone(),
        }
    }

    /// Exact sign (-1, 0, 1).  Always terminates.
    pub fn signum(&self) -> i32 {
        match self {
            Alg::Rat(r) => {
                if r.is_zero() {
                    0
                } else if r.is_positive() {
                    1
                } else {
                    -1
                }
            }
            Alg::Irr(a) => a.cr.sign_nonzero(),
        }
    }

    pub fn neg(&self) -> Alg {
        match self {
            Alg::Rat(r) => Alg::Rat(-r),
            Alg::Irr(a) => Alg::Irr(Arc::new(AlgNum {
                poly: poly::primitive(&poly::neg_x(&a.poly)),
                cr: a.cr.neg(),
                sturm: OnceLock::new(),
                iso: OnceLock::new(),
            })),
        }
    }

    pub fn add(&self, o: &Alg) -> Alg {
        match (self, o) {
            (Alg::Rat(a), Alg::Rat(b)) => Alg::Rat(a + b),
            (Alg::Rat(r), x) | (x, Alg::Rat(r)) if r.is_zero() => x.clone(),
            (Alg::Irr(x), Alg::Irr(y)) if let Some(((r1, s1), (r2, q, sg))) = quad_pair(x, y) => {
                from_quad(&r1 + &r2, &s1 + BigRational::one(), q, sg)
            }
            (Alg::Irr(_), Alg::Irr(_)) if self.eq_exact(&o.neg()) => Alg::zero(),
            (Alg::Irr(_), Alg::Irr(_)) if self.eq_exact(o) => self.mul(&Alg::from_int(2)),
            _ => {
                let p = poly::sum_poly(&self.poly(), &o.poly());
                Alg::from_poly_cr(&p, self.cr().add(&o.cr()))
            }
        }
    }

    pub fn sub(&self, o: &Alg) -> Alg {
        self.add(&o.neg())
    }

    pub fn mul(&self, o: &Alg) -> Alg {
        match (self, o) {
            (Alg::Rat(a), Alg::Rat(b)) => Alg::Rat(a * b),
            (Alg::Rat(r), _) | (_, Alg::Rat(r)) if r.is_zero() => Alg::zero(),
            (Alg::Rat(r), x) | (x, Alg::Rat(r)) if r.is_one() => x.clone(),
            (Alg::Irr(x), Alg::Irr(y)) if let Some(((r1, s1), (r2, q, sg))) = quad_pair(x, y) => {
                // (r1 + s1 t)(r2 + t), t^2 = q   (t = y - r2)
                let c0 = &r1 * &r2 + &s1 * &q;
                let c1 = &r1 + &s1 * &r2;
                from_quad(c0, c1, q, sg)
            }
            (Alg::Irr(x), Alg::Irr(y)) if Arc::ptr_eq(x, y) => self.powi(2),
            (Alg::Rat(r), Alg::Irr(x)) | (Alg::Irr(x), Alg::Rat(r)) => {
                // scale: roots of p(x/r): coefficients p_i * v^i * u^(d-i) for r = u/v
                let (u, v) = (r.numer(), r.denom());
                let d = x.poly.len() - 1;
                let p: IPoly = x.poly.iter().enumerate().map(|(i, c)| c * v.pow(i as u32) * u.pow((d - i) as u32)).collect();
                Alg::Irr(Arc::new(AlgNum {
                    poly: poly::primitive(&p),
                    cr: x.cr.mul(&CR::from_rational(r.clone())),
                    sturm: OnceLock::new(),
                    iso: OnceLock::new(),
                }))
            }
            _ => {
                let p = poly::prod_poly(&poly::strip_x(&self.poly()), &poly::strip_x(&o.poly()));
                Alg::from_poly_cr(&p, self.cr().mul(&o.cr()))
            }
        }
    }

    /// Multiplicative inverse; panics on zero.
    pub fn inv(&self) -> Alg {
        match self {
            Alg::Rat(r) => {
                assert!(!r.is_zero(), "division by zero");
                Alg::Rat(r.recip())
            }
            Alg::Irr(a) => Alg::Irr(Arc::new(AlgNum {
                poly: poly::reverse(&a.poly),
                cr: a.cr.inv(),
                sturm: OnceLock::new(),
                iso: OnceLock::new(),
            })),
        }
    }

    pub fn div(&self, o: &Alg) -> Alg {
        self.mul(&o.inv())
    }

    pub fn powi(&self, e: i64) -> Alg {
        if e < 0 {
            return self.inv().powi_u(e.unsigned_abs());
        }
        self.powi_u(e as u64)
    }

    fn powi_u(&self, e: u64) -> Alg {
        if let Alg::Rat(r) = self {
            if let Ok(e32) = i32::try_from(e) {
                return Alg::Rat(r.pow(e32));
            }
            if r.is_zero() || r.is_one() {
                return self.clone();
            }
            if (-r).is_one() {
                return if e % 2 == 0 { Alg::one() } else { self.clone() };
            }
        }
        if e == 0 {
            return Alg::one();
        }
        if e == 1 {
            return self.clone();
        }
        if e <= 64 && matches!(self, Alg::Irr(_)) {
            let p = poly::pow_poly(&self.poly(), e as usize);
            return Alg::from_poly_cr(&p, self.cr().powi(e as i64));
        }
        let mut result = Alg::one();
        let mut base = self.clone();
        let mut e = e;
        while e > 0 {
            if e & 1 == 1 {
                result = result.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        result
    }

    /// The real `n`-th root (principal: non-negative for even `n`).
    /// Returns `None` for even roots of negative numbers.
    pub fn nth_root(&self, n: u32) -> Option<Alg> {
        assert!(n >= 1);
        if n == 1 {
            return Some(self.clone());
        }
        let s = self.signum();
        if s == 0 {
            return Some(Alg::zero());
        }
        if s < 0 {
            if n % 2 == 0 {
                return None;
            }
            return Some(self.neg().nth_root(n)?.neg());
        }
        if let Alg::Rat(r) = self {
            let a = r.numer().nth_root(n);
            let b = r.denom().nth_root(n);
            if a.pow(n) == *r.numer() && b.pow(n) == *r.denom() {
                return Some(Alg::Rat(BigRational::new(a, b)));
            }
        }
        let p = poly::compose_pow(&self.poly(), n as usize);
        let base = self.cr();
        let cr = if n == 2 { base.sqrt() } else { base.ln().mul(&CR::from_rational(BigRational::new(1.into(), (n as i64).into()))).exp() };
        Some(Alg::from_poly_cr(&p, cr))
    }

    /// `self^q` for rational q (self > 0 required unless q is an integer
    /// or has odd denominator).  Returns `None` for negative powers of zero.
    pub fn pow_rational(&self, q: &BigRational) -> Option<Alg> {
        let den = q.denom().to_u32()?;
        let num = q.numer().to_i64()?;
        if num < 0 && self.is_zero() {
            return None;
        }
        let r = self.nth_root(den)?;
        Some(r.powi(num))
    }

    pub fn cmp(&self, o: &Alg) -> Ordering {
        match (self, o) {
            (Alg::Rat(a), Alg::Rat(b)) => a.cmp(b),
            _ => {
                if self.eq_exact(o) {
                    Ordering::Equal
                } else {
                    self.cr().sub(&o.cr()).sign_nonzero().cmp(&0)
                }
            }
        }
    }

    pub fn eq_exact(&self, o: &Alg) -> bool {
        match (self, o) {
            (Alg::Rat(a), Alg::Rat(b)) => a == b,
            (Alg::Rat(_), Alg::Irr(_)) | (Alg::Irr(_), Alg::Rat(_)) => false,
            (Alg::Irr(a), Alg::Irr(b)) => {
                if Arc::ptr_eq(a, b) {
                    return true;
                }
                // equal numbers are common roots of both polynomials
                let g = poly::gcd(&a.poly, &b.poly);
                if poly::degree(&g) == 0 {
                    return false;
                }
                let gs = poly::sturm(&g);
                let (alo, ahi) = a.isolating_interval().clone();
                let (blo, bhi) = b.isolating_interval().clone();
                if poly::count_roots(&gs, &alo, &ahi) != 1 || poly::count_roots(&gs, &blo, &bhi) != 1 {
                    return false;
                }
                // both are roots of g; a is the only root of g in (alo, ahi]
                // (b is irrational, so it never equals an endpoint)
                let mut p = -8i64;
                loop {
                    let n = b.cr.appr(p);
                    let lo = dyadic(&(&n - 1), p);
                    let hi = dyadic(&(&n + 1), p);
                    if hi <= alo || lo >= ahi {
                        return false;
                    }
                    if lo > alo && hi < ahi {
                        return true;
                    }
                    p *= 2;
                }
            }
        }
    }

    /// cos(qπ) for rational q, exactly.
    pub fn cos_pi(q: &BigRational) -> Alg {
        let b = q.denom().to_usize().expect("denominator too large");
        let a = q.numer();
        // cos(qπ) is a root of T_b(x) - cos(aπ) = T_b(x) - (-1)^a
        let mut p = poly::chebyshev_t(b);
        let s = if a.is_odd() { -1 } else { 1 };
        p[0] -= BigInt::from(s);
        let cr = CR::pi().mul(&CR::from_rational(q.clone())).cos();
        Alg::from_poly_cr(&p, cr)
    }

    /// If self^2 is rational, returns it.
    pub fn square_if_rational(&self) -> Option<BigRational> {
        match self {
            Alg::Rat(r) => Some(r * r),
            Alg::Irr(a) => {
                // x^2 rational => poly is (multiple of) c*x^2 - d
                if poly::degree(&a.poly) != 2 || !a.poly[1].is_zero() {
                    return None;
                }
                Some(BigRational::new(-a.poly[0].clone(), a.poly[2].clone()))
            }
        }
    }

    pub fn to_f64_approx(&self) -> f64 {
        self.cr().approx_rational(-60).to_f64().unwrap_or(f64::NAN)
    }
}

impl fmt::Display for Alg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Alg::Rat(r) => {
                if r.is_integer() {
                    write!(f, "{}", r.numer())
                } else {
                    write!(f, "{}/{}", r.numer(), r.denom())
                }
            }
            Alg::Irr(a) => {
                if let Some(sq) = self.square_if_rational() {
                    let sign = if a.cr.sign_nonzero() < 0 { "-" } else { "" };
                    if sq.is_integer() {
                        return write!(f, "{sign}√{}", sq.numer());
                    }
                    return write!(f, "{sign}√({}/{})", sq.numer(), sq.denom());
                }
                write!(f, "Root[{}, ≈{:.6}]", poly_to_string(&a.poly), self.to_f64_approx())
            }
        }
    }
}

impl fmt::Debug for Alg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

pub fn poly_to_string(p: &[BigInt]) -> String {
    let mut s = String::new();
    for (i, c) in p.iter().enumerate().rev() {
        if c.is_zero() {
            continue;
        }
        let neg = c.is_negative();
        let a = c.abs();
        if s.is_empty() {
            if neg {
                s.push('-');
            }
        } else {
            s.push_str(if neg { " - " } else { " + " });
        }
        let coef = if a.is_one() && i > 0 { String::new() } else { a.to_string() };
        match i {
            0 => s.push_str(&a.to_string()),
            1 => s.push_str(&format!("{coef}x")),
            _ => s.push_str(&format!("{coef}x^{i}")),
        }
    }
    if s.is_empty() { "0".into() } else { s }
}

#[allow(dead_code)]
fn _unused(_: &BigInt) -> bool {
    BigInt::one().is_odd()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sqrt(n: i64) -> Alg {
        Alg::from_int(n).nth_root(2).unwrap()
    }

    #[test]
    fn arithmetic() {
        let s2 = sqrt(2);
        let s3 = sqrt(3);
        let s6 = sqrt(6);
        assert!(s2.mul(&s3).eq_exact(&s6));
        let x = s2.add(&s3);
        // (sqrt2 + sqrt3)^2 = 5 + 2 sqrt6
        assert!(x.mul(&x).eq_exact(&Alg::from_int(5).add(&s6.mul(&Alg::from_int(2)))));
        // sqrt2*sqrt2 = 2 exactly, becomes rational
        assert!(matches!(s2.mul(&s2), Alg::Rat(_)));
        assert!(s2.sub(&s2).is_zero());
        assert_eq!(s3.cmp(&s2), Ordering::Greater);
        // golden ratio identity phi^2 = phi + 1
        let phi = Alg::one().add(&sqrt(5)).div(&Alg::from_int(2));
        assert!(phi.mul(&phi).eq_exact(&phi.add(&Alg::one())));
        // cube roots
        let c = Alg::from_int(2).nth_root(3).unwrap();
        assert!(c.powi(3).eq_exact(&Alg::from_int(2)));
        let roots = Alg::roots_of(&poly::from_i64(&[-2, 0, 0, 1]));
        assert_eq!(roots.len(), 1);
        assert!(roots[0].eq_exact(&c));
        // nested: sqrt(3 + 2 sqrt2) = 1 + sqrt2
        let n = Alg::from_int(3).add(&s2.mul(&Alg::from_int(2))).nth_root(2).unwrap();
        assert!(n.eq_exact(&Alg::one().add(&s2)));
    }

    #[test]
    fn simplest() {
        let r = simplest_between(&BigRational::new(31.into(), 100.into()), &BigRational::new(34.into(), 100.into()));
        assert_eq!(r, BigRational::new(1.into(), 3.into()));
    }
}
