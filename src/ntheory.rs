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

/// Baillie–PSW primality test (no known counterexample).
///
/// Miller–Rabin (deterministic below 3.3e24 with the fixed bases) followed by
/// a strong Lucas test.  A "prime" answer certifies a logarithm generator.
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
    let mut bases: Vec<BigInt> =
        [2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41].iter().map(|&b| BigInt::from(b)).collect();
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
    // Baillie–PSW: Miller–Rabin to base 2 (done above) plus a strong Lucas
    // test.  No composite passing both is known.
    strong_lucas(n)
}

/// Jacobi symbol `(a / n)` for odd positive `n`.
fn jacobi(a: &BigInt, n: &BigInt) -> i32 {
    let mut a = a.mod_floor(n);
    let mut n = n.clone();
    let mut t = 1;
    while !a.is_zero() {
        while a.is_even() {
            a >>= 1;
            let r = (&n % 8u32).to_u32().unwrap_or(0);
            if r == 3 || r == 5 {
                t = -t;
            }
        }
        std::mem::swap(&mut a, &mut n);
        if (&a % 4u32) == BigInt::from(3) && (&n % 4u32) == BigInt::from(3) {
            t = -t;
        }
        a = a.mod_floor(&n);
    }
    if n.is_one() { t } else { 0 }
}

/// Strong Lucas probable-prime test with Selfridge's parameters
/// (`n` odd, > 41, not divisible by small primes).
fn strong_lucas(n: &BigInt) -> bool {
    let r = n.sqrt();
    if &r * &r == *n {
        return false;
    }
    // D = 5, -7, 9, -11, ... with (D / n) = -1
    let mut d = BigInt::from(5);
    loop {
        match jacobi(&d, n) {
            -1 => break,
            0 if d.abs() != *n => return false,
            _ => {}
        }
        d = if d.is_positive() { -(d + 2u32) } else { -d + 2u32 };
    }
    let q: BigInt = (BigInt::one() - &d) / 4; // P = 1
    let half = |x: BigInt| -> BigInt {
        let x = if x.is_odd() { x + n } else { x };
        (x >> 1u32).mod_floor(n)
    };
    // n + 1 = k · 2^s with k odd
    let mut k: BigInt = n + 1;
    let mut s = 0u32;
    while k.is_even() {
        k >>= 1u32;
        s += 1;
    }
    let (mut u, mut v, mut qk) = (BigInt::one(), BigInt::one(), q.mod_floor(n));
    let bits = k.bits();
    for i in (0..bits - 1).rev() {
        u = (&u * &v).mod_floor(n);
        v = (&v * &v - &qk * BigInt::from(2)).mod_floor(n);
        qk = (&qk * &qk).mod_floor(n);
        if k.bit(i) {
            let (u2, v2) = (u.clone(), v.clone());
            u = half(&u2 + &v2);
            v = half(&d * &u2 + &v2);
            qk = (&qk * &q).mod_floor(n);
        }
    }
    if u.is_zero() || v.is_zero() {
        return true;
    }
    for _ in 1..s {
        v = (&v * &v - &qk * BigInt::from(2)).mod_floor(n);
        qk = (&qk * &qk).mod_floor(n);
        if v.is_zero() {
            return true;
        }
    }
    false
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

#[cfg(test)]
mod bpsw_tests {
    use super::*;

    fn sieve(n: usize) -> Vec<bool> {
        let mut p = vec![true; n + 1];
        p[0] = false;
        p[1] = false;
        let mut i = 2;
        while i * i <= n {
            if p[i] {
                let mut j = i * i;
                while j <= n {
                    p[j] = false;
                    j += i;
                }
            }
            i += 1;
        }
        p
    }

    #[test]
    fn agrees_with_sieve() {
        let s = sieve(200_000);
        for (n, &is_p) in s.iter().enumerate() {
            assert_eq!(is_probable_prime(&BigInt::from(n)), is_p, "{n}");
        }
    }

    #[test]
    fn lucas_alone_rejects_composites_and_accepts_primes() {
        let s = sieve(100_000);
        for n in (43..100_000usize).step_by(2) {
            if [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41].iter().any(|p| n % p == 0) {
                continue;
            }
            let lucas = strong_lucas(&BigInt::from(n));
            // strong Lucas pseudoprimes below 1e5 (OEIS A217255)
            let pseudo = [5459, 5777, 10877, 16109, 18971, 22499, 24569, 25199, 40309, 58519, 75077, 97439];
            assert_eq!(lucas, s[n] || pseudo.contains(&n), "{n}");
        }
    }

    #[test]
    fn strong_pseudoprimes_to_many_bases_are_rejected() {
        // 3825123056546413051 is a strong pseudoprime to bases 2..=23 (and 3.3e24 bound examples)
        let n: BigInt = "3825123056546413051".parse().unwrap();
        assert!(!is_probable_prime(&n));
        let big_prime: BigInt = (BigInt::one() << 127u32) - 1; // Mersenne prime
        assert!(is_probable_prime(&big_prime));
        let carmichael: BigInt = "3317044064679887385961981".parse().unwrap(); // spsp to first 13 primes
        assert!(!is_probable_prime(&carmichael));
    }
}
