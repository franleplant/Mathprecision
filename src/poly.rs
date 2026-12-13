//! Dense univariate polynomials with integer coefficients.
//!
//! Coefficients are stored lowest degree first.  Polynomials are always kept
//! trimmed (no trailing zero coefficients); the zero polynomial is `[]`.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Integer polynomial, coefficients lowest degree first, kept trimmed.
pub type IPoly = Vec<BigInt>;

/// Remove trailing zero coefficients.
#[must_use]
pub fn trim(mut p: IPoly) -> IPoly {
    while p.last().is_some_and(num_traits::Zero::is_zero) {
        p.pop();
    }
    p
}

/// Degree of `p`; the zero polynomial is given degree 0.
#[must_use]
pub const fn degree(p: &[BigInt]) -> usize {
    p.len().saturating_sub(1)
}

/// Build a (trimmed) polynomial from machine-integer coefficients, lowest degree first.
#[must_use]
pub fn from_i64(c: &[i64]) -> IPoly {
    trim(c.iter().map(|&x| BigInt::from(x)).collect())
}

/// Content: nonnegative gcd of the coefficients (0 for the zero polynomial).
#[must_use]
pub fn content(p: &[BigInt]) -> BigInt {
    p.iter().fold(BigInt::zero(), |g, c| g.gcd(c))
}

/// Primitive part with positive leading coefficient.
#[must_use]
pub fn primitive(p: &[BigInt]) -> IPoly {
    let p = trim(p.to_vec());
    if p.is_empty() {
        return p;
    }
    let mut c = content(&p);
    if p.last().is_some_and(Signed::is_negative) {
        c = -c;
    }
    p.iter().map(|x| x / &c).collect()
}

/// p(-x).
#[must_use]
pub fn neg_x(p: &[BigInt]) -> IPoly {
    p.iter().enumerate().map(|(i, c)| if i % 2 == 1 { -c } else { c.clone() }).collect()
}

/// Formal derivative p'(x).
#[must_use]
pub fn derivative(p: &[BigInt]) -> IPoly {
    trim(p.iter().enumerate().skip(1).map(|(i, c)| c * BigInt::from(i)).collect())
}

/// Product a * b.
#[must_use]
pub fn mul(a: &[BigInt], b: &[BigInt]) -> IPoly {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut r = vec![BigInt::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for (j, y) in b.iter().enumerate() {
            r[i + j] += x * y;
        }
    }
    trim(r)
}

/// Sum a + b.
#[must_use]
pub fn add(a: &[BigInt], b: &[BigInt]) -> IPoly {
    let n = a.len().max(b.len());
    let z = BigInt::zero();
    trim((0..n).map(|i| a.get(i).unwrap_or(&z) + b.get(i).unwrap_or(&z)).collect())
}

/// Scalar multiple c * a.
#[must_use]
pub fn scale(a: &[BigInt], c: &BigInt) -> IPoly {
    trim(a.iter().map(|x| x * c).collect())
}

/// Pseudo-remainder: lc(b)^(deg a - deg b + 1) * a mod b.
///
/// # Panics
///
/// Panics if `b` is the zero polynomial (and `a` is not shorter than `b`).
#[must_use]
pub fn prem(a: &[BigInt], b: &[BigInt]) -> IPoly {
    if a.len() < b.len() {
        return a.to_vec();
    }
    let mut r = a.to_vec();
    let da = degree(a);
    let db = degree(b);
    let lb = b.last().unwrap().clone();
    // exactly da-db+1 multiplications by lb
    for d in (db..=da).rev() {
        let lr = r[d].clone();
        for c in &mut r {
            *c *= &lb;
        }
        if !lr.is_zero() {
            for (j, bc) in b.iter().enumerate() {
                r[j + d - db] -= &lr * bc;
            }
        }
    }
    trim(r)
}

/// Exact division over Q of integer polynomials where the quotient is known to
/// have rational coefficients; returns the primitive part of the quotient.
///
/// # Panics
///
/// Panics if `b` is the zero polynomial.
#[must_use]
pub fn div_exact_primitive(a: &[BigInt], b: &[BigInt]) -> IPoly {
    // long division over Q
    let mut r: Vec<BigRational> = a.iter().map(|c| BigRational::from_integer(c.clone())).collect();
    let db = degree(b);
    let lb = BigRational::from_integer(b.last().unwrap().clone());
    let mut q = vec![BigRational::zero(); a.len().saturating_sub(db).max(1)];
    while r.len() > db && !r.is_empty() {
        let dr = r.len() - 1;
        let coef = r[dr].clone() / &lb;
        if !coef.is_zero() {
            for (j, bc) in b.iter().enumerate() {
                r[j + dr - db] -= &coef * BigRational::from_integer(bc.clone());
            }
            q[dr - db] = coef;
        }
        r.pop();
    }
    rat_to_primitive(&q)
}

/// Clear denominators of a rational polynomial and return its primitive part.
#[must_use]
pub fn rat_to_primitive(q: &[BigRational]) -> IPoly {
    let l = q.iter().fold(BigInt::one(), |l, c| l.lcm(c.denom()));
    primitive(&q.iter().map(|c| (c * BigRational::from_integer(l.clone())).to_integer()).collect::<Vec<_>>())
}

/// Primitive gcd over Z[x] (primitive PRS).
#[must_use]
pub fn gcd(a: &[BigInt], b: &[BigInt]) -> IPoly {
    let mut a = primitive(a);
    let mut b = primitive(b);
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    while !b.is_empty() {
        let r = primitive(&prem(&a, &b));
        a = b;
        b = r;
    }
    primitive(&a)
}

/// Square-free part (primitive).
#[must_use]
pub fn squarefree(p: &[BigInt]) -> IPoly {
    let p = primitive(p);
    if degree(&p) <= 1 {
        return p;
    }
    let g = gcd(&p, &derivative(&p));
    if degree(&g) == 0 {
        p
    } else {
        div_exact_primitive(&p, &g)
    }
}

/// Remove factors of x (roots at zero).
#[must_use]
pub fn strip_x(p: &[BigInt]) -> IPoly {
    let k = p.iter().take_while(|c| c.is_zero()).count();
    p[k..].to_vec()
}

/// Sign of p(r).
#[must_use]
pub fn sign_at(p: &[BigInt], r: &BigRational) -> i32 {
    crate::cr::poly_sign_at(p, r)
}

/// Evaluate p at an integer point (Horner).
#[must_use]
pub fn eval_int(p: &[BigInt], x: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in p.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

/// Sturm sequence of a square-free polynomial.
#[must_use]
pub fn sturm(p: &[BigInt]) -> Vec<IPoly> {
    let mut seq = vec![primitive(p), primitive(&derivative(p))];
    loop {
        let n = seq.len();
        let b = &seq[n - 1];
        if degree(b) == 0 || b.is_empty() {
            break;
        }
        let a = &seq[n - 2];
        let r = prem(a, b);
        if r.is_empty() {
            break;
        }
        // prem = lc(b)^k * (a mod b); Sturm needs -(a mod b) up to a positive factor.
        let k = degree(a) - degree(b) + 1;
        let flip = !(b.last().is_some_and(Signed::is_negative) && k % 2 == 1); // true if lc(b)^k > 0
        let c = content(&r);
        let next: IPoly = r.iter().map(|x| if flip { -(x / &c) } else { x / &c }).collect();
        seq.push(next);
    }
    seq
}

fn variations(signs: impl Iterator<Item = i32>) -> usize {
    let mut last = 0;
    let mut v = 0;
    for s in signs {
        if s == 0 {
            continue;
        }
        if last != 0 && s != last {
            v += 1;
        }
        last = s;
    }
    v
}

/// Number of sign variations of a Sturm sequence at `r`.
#[must_use]
pub fn sturm_var_at(seq: &[IPoly], r: &BigRational) -> usize {
    variations(seq.iter().map(|p| sign_at(p, r)))
}

/// Number of sign variations of a Sturm sequence at +infinity (`positive`)
/// or -infinity.
///
/// # Panics
///
/// Panics if `seq` contains the zero polynomial.
#[must_use]
pub fn sturm_var_inf(seq: &[IPoly], positive: bool) -> usize {
    variations(seq.iter().map(|p| {
        let s = if p.last().unwrap().is_positive() { 1 } else { -1 };
        if positive || degree(p).is_multiple_of(2) { s } else { -s }
    }))
}

/// Number of distinct roots in (a, b].
#[must_use]
pub fn count_roots(seq: &[IPoly], a: &BigRational, b: &BigRational) -> usize {
    sturm_var_at(seq, a).saturating_sub(sturm_var_at(seq, b))
}

/// Cauchy bound: all roots have |x| < bound.
///
/// # Panics
///
/// Panics if `p` is empty or its leading (last) coefficient is zero.
#[must_use]
pub fn root_bound(p: &[BigInt]) -> BigRational {
    let lc = p.last().unwrap().abs();
    let m = p[..p.len() - 1].iter().map(num_traits::Signed::abs).max().unwrap_or_default();
    BigRational::new(m, lc) + BigRational::one()
}

/// Isolating intervals (lo, hi] for all real roots of square-free p.
///
/// Each returned interval contains exactly one root; an exact rational root r
/// is returned as (r, r).  For lo != hi, `lo` may itself be a (neighbouring)
/// root, but it is excluded from the half-open interval.  Sort by `hi` for
/// root order.
#[must_use]
pub fn isolate_roots(p: &[BigInt]) -> Vec<(BigRational, BigRational)> {
    let p = squarefree(p);
    if degree(&p) == 0 {
        return vec![];
    }
    let seq = sturm(&p);
    let b = root_bound(&p);
    let mut out = vec![];
    let mut stack = vec![(-b.clone(), b)];
    let two = BigRational::from_integer(BigInt::from(2));
    while let Some((lo, hi)) = stack.pop() {
        let n = count_roots(&seq, &lo, &hi);
        if n == 0 {
            continue;
        }
        if n == 1 {
            // make sure endpoints are not roots
            if sign_at(&p, &hi) == 0 {
                out.push((hi.clone(), hi));
            } else {
                out.push((lo, hi));
            }
            continue;
        }
        let mid = (&lo + &hi) / &two;
        stack.push((lo, mid.clone()));
        stack.push((mid, hi));
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// Determinant of an integer matrix (Bareiss fraction-free elimination).
#[must_use]
pub fn det(mut m: Vec<Vec<BigInt>>) -> BigInt {
    let n = m.len();
    if n == 0 {
        return BigInt::one();
    }
    let mut sign = 1;
    let mut prev = BigInt::one();
    for k in 0..n - 1 {
        if m[k][k].is_zero() {
            let Some(sw) = (k + 1..n).find(|&i| !m[i][k].is_zero()) else {
                return BigInt::zero();
            };
            m.swap(k, sw);
            sign = -sign;
        }
        for i in k + 1..n {
            for j in k + 1..n {
                let v = (&m[i][j] * &m[k][k] - &m[i][k] * &m[k][j]) / &prev;
                m[i][j] = v;
            }
        }
        prev.clone_from(&m[k][k]);
    }
    let d = m[n - 1][n - 1].clone();
    if sign < 0 { -d } else { d }
}

/// Resultant of two integer polynomials via the Sylvester matrix.
#[must_use]
pub fn resultant(f: &[BigInt], g: &[BigInt]) -> BigInt {
    let m = degree(f);
    let n = degree(g);
    if f.is_empty() || g.is_empty() {
        return BigInt::zero();
    }
    if m == 0 {
        return num_traits::Pow::pow(&f[0], n);
    }
    if n == 0 {
        return num_traits::Pow::pow(&g[0], m);
    }
    let size = m + n;
    let mut mat = vec![vec![BigInt::zero(); size]; size];
    for i in 0..n {
        for (j, c) in f.iter().rev().enumerate() {
            mat[i][i + j].clone_from(c);
        }
    }
    for i in 0..m {
        for (j, c) in g.iter().rev().enumerate() {
            mat[n + i][i + j].clone_from(c);
        }
    }
    det(mat)
}

/// Interpolate integer values at x = 0..n into a polynomial (Newton form).
fn interpolate(vals: &[BigInt]) -> IPoly {
    let n = vals.len();
    let mut dd: Vec<BigRational> = vals.iter().map(|v| BigRational::from_integer(v.clone())).collect();
    for k in 1..n {
        for i in (k..n).rev() {
            dd[i] = (&dd[i] - &dd[i - 1]) / BigRational::from_integer(BigInt::from(k));
        }
    }
    // expand: p = dd[n-1]; for i from n-2 down: p = p*(x - i) + dd[i]
    let mut p: Vec<BigRational> = vec![dd[n - 1].clone()];
    for i in (0..n - 1).rev() {
        let mut np = vec![BigRational::zero(); p.len() + 1];
        let xi = BigRational::from_integer(BigInt::from(i));
        for (j, c) in p.iter().enumerate() {
            np[j + 1] += c;
            np[j] -= c * &xi;
        }
        np[0] += &dd[i];
        p = np;
    }
    let l = p.iter().fold(BigInt::one(), |l, c| l.lcm(c.denom()));
    trim(p.iter().map(|c| (c * BigRational::from_integer(l.clone())).to_integer()).collect())
}

/// Polynomial whose roots include all alpha+beta for roots alpha of p, beta of q.
#[must_use]
pub fn sum_poly(p: &[BigInt], q: &[BigInt]) -> IPoly {
    let m = degree(p);
    let n = degree(q);
    let pts = m * n + 1;
    let vals: Vec<BigInt> = (0..pts)
        .map(|x0| {
            // q(x0 - y) as poly in y
            let lin = vec![BigInt::from(x0), BigInt::from(-1)];
            let mut acc: IPoly = vec![];
            for c in q.iter().rev() {
                acc = add(&mul(&acc, &lin), std::slice::from_ref(c));
            }
            resultant(p, &acc)
        })
        .collect();
    squarefree(&interpolate(&vals))
}

/// Polynomial whose roots include all alpha*beta (p, q must not have root 0).
#[must_use]
pub fn prod_poly(p: &[BigInt], q: &[BigInt]) -> IPoly {
    let m = degree(p);
    let n = degree(q);
    let pts = m * n + 1;
    let vals: Vec<BigInt> = (0..pts)
        .map(|x0| {
            // y^n q(x0/y) = sum q_i x0^i y^(n-i)
            let x0 = BigInt::from(x0);
            let mut poly = vec![BigInt::zero(); n + 1];
            let mut xp = BigInt::one();
            for (i, c) in q.iter().enumerate() {
                poly[n - i] = c * &xp;
                xp *= &x0;
            }
            resultant(p, &poly)
        })
        .collect();
    squarefree(&interpolate(&vals))
}

/// Polynomial whose roots include alpha^k for every root alpha of p.
#[must_use]
pub fn pow_poly(p: &[BigInt], k: usize) -> IPoly {
    let d = degree(p);
    let vals: Vec<BigInt> = (0..=d)
        .map(|x0| {
            let mut q = vec![BigInt::zero(); k + 1];
            q[0] = BigInt::from(x0);
            q[k] = BigInt::from(-1);
            resultant(p, &q)
        })
        .collect();
    squarefree(&interpolate(&vals))
}

/// p(x^n)
#[must_use]
pub fn compose_pow(p: &[BigInt], n: usize) -> IPoly {
    let mut r = vec![BigInt::zero(); (p.len() - 1) * n + 1];
    for (i, c) in p.iter().enumerate() {
        r[i * n].clone_from(c);
    }
    r
}

/// x^deg p(1/x)
#[must_use]
pub fn reverse(p: &[BigInt]) -> IPoly {
    primitive(&strip_x(&p.iter().rev().cloned().collect::<Vec<_>>()))
}

/// Chebyshev polynomial `T_n`.
#[must_use]
pub fn chebyshev_t(n: usize) -> IPoly {
    let mut a = from_i64(&[1]);
    let mut b = from_i64(&[0, 1]);
    if n == 0 {
        return a;
    }
    for _ in 1..n {
        let c = add(&scale(&mul(&b, &from_i64(&[0, 1])), &BigInt::from(2)), &scale(&a, &BigInt::from(-1)));
        a = b;
        b = c;
    }
    b
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roots_and_resultants() {
        // x^2 - 2 and x^2 - 3 -> sqrt2+sqrt3 root of x^4 - 10x^2 + 1
        let p = from_i64(&[-2, 0, 1]);
        let q = from_i64(&[-3, 0, 1]);
        assert_eq!(sum_poly(&p, &q), from_i64(&[1, 0, -10, 0, 1]));
        // product: roots +-sqrt6 -> x^2 - 6
        assert_eq!(prod_poly(&p, &q), from_i64(&[-6, 0, 1]));
        let r = isolate_roots(&from_i64(&[1, 0, -10, 0, 1]));
        assert_eq!(r.len(), 4);
        assert_eq!(isolate_roots(&from_i64(&[0, -1, 0, 1])).len(), 3); // x^3 - x
        assert_eq!(squarefree(&from_i64(&[1, 2, 1])), from_i64(&[1, 1]));
        assert_eq!(chebyshev_t(3), from_i64(&[0, -3, 0, 4]));
    }
}
