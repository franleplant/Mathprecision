//! Small number-theory helpers: primality, factorization of moderately sized
//! integers.
//!
//! Factorization is only used to put logarithms of rationals and
//! square roots of rationals into canonical form.  When a number cannot be
//! fully factored within budget the caller is told so and falls back to an
//! uncertified (but still sound) representation.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;

fn modpow(b: &BigInt, e: &BigInt, m: &BigInt) -> BigInt {
    b.modpow(e, m)
}

/// Miller–Rabin. Deterministic for n < 3.3e24 with the fixed bases; beyond
/// that it is probabilistic with negligible error (and is only used to decide
/// how certified a logarithm generator is).
#[must_use]
pub fn is_probable_prime(n: &BigInt) -> bool {
    if *n < BigInt::from(2) {
        return false;
    }
    for p in [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] {
        if *n == BigInt::from(p) {
            return true;
        }
        if (n % p).is_zero() {
            return false;
        }
    }
    let one = BigInt::one();
    let nm1 = n - &one;
    let mut d = nm1.clone();
    let mut s = 0;
    while d.is_even() {
        d >>= 1;
        s += 1;
    }
    let mut bases: Vec<BigInt> = [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41].iter().map(|&b| BigInt::from(b)).collect();
    // a few extra pseudo-random bases for huge n
    let mut x = BigInt::from(0x9E37_79B9_7F4A_7C15_u64);
    for _ in 0..16 {
        x = (&x * BigInt::from(6_364_136_223_846_793_005_u64) + 1_442_695_040_888_963_407_u64) % (&nm1 - 3) + 2;
        bases.push(x.clone());
    }
    'outer: for a in bases {
        let mut y = modpow(&a, &d, n);
        if y == one || y == nm1 {
            continue;
        }
        for _ in 1..s {
            y = (&y * &y) % n;
            if y == nm1 {
                continue 'outer;
            }
        }
        return false;
    }
    true
}

fn pollard_rho(n: &BigInt, budget: u64) -> Option<BigInt> {
    if n.is_even() {
        return Some(BigInt::from(2));
    }
    for c in 1u32..20 {
        let c = BigInt::from(c);
        let f = |x: &BigInt| (x * x + &c) % n;
        let mut x = BigInt::from(2);
        let mut y = x.clone();
        let mut steps = 0;
        loop {
            x = f(&x);
            y = f(&f(&y));
            let d = (&x - &y).abs().gcd(n);
            steps += 1;
            if d == *n {
                break;
            }
            if !d.is_one() {
                return Some(d);
            }
            if steps > budget {
                return None;
            }
        }
    }
    None
}

/// Factor |n| into primes.  Returns `(factors, complete)`; if `complete` is
/// false, some entries are composite numbers that could not be split.
#[must_use]
pub fn factor(n: &BigInt) -> (BTreeMap<BigInt, u32>, bool) {
    let mut n = n.abs();
    let mut out = BTreeMap::new();
    let mut complete = true;
    if n.is_zero() {
        return (out, true);
    }
    let mut p: u64 = 2;
    while p < 10_000 {
        let pb = BigInt::from(p);
        if &pb * &pb > n {
            break;
        }
        while (&n % p).is_zero() {
            n /= p;
            *out.entry(pb.clone()).or_insert(0) += 1;
        }
        p += if p == 2 { 1 } else { 2 };
    }
    let mut stack = vec![];
    if !n.is_one() {
        stack.push(n);
    }
    while let Some(m) = stack.pop() {
        if m.is_one() {
            continue;
        }
        if is_probable_prime(&m) {
            *out.entry(m).or_insert(0) += 1;
            continue;
        }
        // perfect power?
        let mut split = false;
        // a number with more than `u32::MAX` bits cannot occur in practice;
        // saturating keeps the loop correct (it stops once the root is < 2)
        for k in 2..=u32::try_from(m.bits()).unwrap_or(u32::MAX) {
            let r = m.nth_root(k);
            if r.pow(k) == m {
                for _ in 0..k {
                    stack.push(r.clone());
                }
                split = true;
                break;
            }
            if r < BigInt::from(2) {
                break;
            }
        }
        if split {
            continue;
        }
        if let Some(d) = pollard_rho(&m, 200_000) {
            let e = &m / &d;
            stack.push(d);
            stack.push(e);
        } else {
            complete = false;
            *out.entry(m).or_insert(0) += 1;
        }
    }
    (out, complete)
}

/// Write n = f^2 * d with d squarefree (n > 0). `None` if factoring failed.
#[must_use]
pub fn squarefree_decompose(n: &BigInt) -> Option<(BigInt, BigInt)> {
    let (fs, complete) = factor(n);
    if !complete {
        return None;
    }
    let mut f = BigInt::one();
    let mut d = BigInt::one();
    for (p, e) in fs {
        f *= p.pow(e / 2);
        if e % 2 == 1 {
            d *= p;
        }
    }
    Some((f, d))
}

/// For a prime p ≡ 1 (mod 4), returns (c, d) with c^2 + d^2 = p and c > d > 0.
///
/// # Panics
///
/// Panics if the computed pair does not satisfy `c^2 + d^2 = p`, which cannot
/// happen when `p` is a prime ≡ 1 (mod 4).  For other inputs the function may
/// panic or fail to terminate.
#[must_use]
pub fn two_squares(p: &BigInt) -> (BigInt, BigInt) {
    let one = BigInt::one();
    let pm1 = p - &one;
    let e = &pm1 / 4u32;
    // find t with t^2 = -1 mod p
    let mut a = BigInt::from(2);
    let t = loop {
        let t = a.modpow(&e, p);
        if (&t * &t) % p == pm1 {
            break t;
        }
        a += 1;
    };
    // Euclid on (p, t) until remainder < sqrt(p)
    let mut r0 = p.clone();
    let mut r1 = t;
    let s = p.sqrt();
    while r1 > s {
        let r2 = &r0 % &r1;
        r0 = r1;
        r1 = r2;
    }
    let c = r1;
    let d = (p - &c * &c).sqrt();
    assert_eq!(&c * &c + &d * &d, *p);
    if c > d { (c, d) } else { (d, c) }
}

/// `n` as an `i64`, if it fits.
#[must_use]
pub fn small(n: &BigInt) -> Option<i64> {
    n.to_i64()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn factoring() {
        let (f, c) = factor(&BigInt::from(360u32));
        assert!(c);
        assert_eq!(f.get(&BigInt::from(2)), Some(&3));
        assert_eq!(f.get(&BigInt::from(3)), Some(&2));
        let n = BigInt::from(1_000_003_u64) * BigInt::from(998_244_353_u64);
        let (f, c) = factor(&n);
        assert!(c);
        assert_eq!(f.len(), 2);
        assert_eq!(squarefree_decompose(&BigInt::from(72)), Some((BigInt::from(6), BigInt::from(2))));
        assert_eq!(two_squares(&BigInt::from(13)), (BigInt::from(3), BigInt::from(2)));
        assert_eq!(two_squares(&BigInt::from(1_000_033)), {
            let (c, d) = two_squares(&BigInt::from(1_000_033));
            assert_eq!(&c * &c + &d * &d, BigInt::from(1_000_033));
            (c, d)
        });
    }
}
