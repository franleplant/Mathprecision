//! Distinct-degree factorization modulo small primes, used to bound the
//! possible degrees of factors of an integer polynomial.
//!
//! If `f = g h` over
//! `Z`, then modulo every prime `p` not dividing `lc(f)·disc(f)`, `deg g` is a
//! sum of degrees of irreducible factors of `f mod p`.  Intersecting these
//! subset-sum sets over several primes often proves irreducibility.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::ToPrimitive;
use std::collections::BTreeSet;

type P = Vec<u64>;

fn trim(mut a: P) -> P {
    while a.last() == Some(&0) {
        a.pop();
    }
    a
}

// reason: the remainder is < p <= u64::MAX, so the narrowing cast is exact
// (and `u64::try_from` is not usable in this hot `const fn`).
#[allow(clippy::cast_possible_truncation)]
const fn mulmod(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % p as u128) as u64
}

const fn inv(a: u64, p: u64) -> u64 {
    // Fermat
    let mut r = 1u64;
    let mut b = a % p;
    let mut e = p - 2;
    while e > 0 {
        if e & 1 == 1 {
            r = mulmod(r, b, p);
        }
        b = mulmod(b, b, p);
        e >>= 1;
    }
    r
}

fn rem(a: &P, b: &P, p: u64) -> P {
    let mut r = a.clone();
    let db = b.len() - 1;
    let li = inv(*b.last().unwrap(), p);
    while r.len() > db {
        let lr = *r.last().unwrap();
        if lr != 0 {
            let c = mulmod(lr, li, p);
            let off = r.len() - 1 - db;
            for (j, &bj) in b.iter().enumerate() {
                r[off + j] = (r[off + j] + p - mulmod(c, bj, p)) % p;
            }
        }
        r.pop();
    }
    trim(r)
}

fn divexact(a: &P, b: &P, p: u64) -> P {
    let mut r = a.clone();
    let db = b.len() - 1;
    let li = inv(*b.last().unwrap(), p);
    let mut q = vec![0u64; a.len() - db];
    while r.len() > db {
        let lr = *r.last().unwrap();
        let off = r.len() - 1 - db;
        if lr != 0 {
            let c = mulmod(lr, li, p);
            q[off] = c;
            for (j, &bj) in b.iter().enumerate() {
                r[off + j] = (r[off + j] + p - mulmod(c, bj, p)) % p;
            }
        }
        r.pop();
    }
    trim(q)
}

fn mul(a: &P, b: &P, p: u64) -> P {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut r = vec![0u64; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        if x == 0 {
            continue;
        }
        for (j, &y) in b.iter().enumerate() {
            r[i + j] = (r[i + j] + mulmod(x, y, p)) % p;
        }
    }
    trim(r)
}

fn gcd(a: &P, b: &P, p: u64) -> P {
    let mut a = a.clone();
    let mut b = b.clone();
    while !b.is_empty() {
        let r = rem(&a, &b, p);
        a = b;
        b = r;
    }
    a
}

fn powmod_x(e: u64, f: &P, p: u64) -> P {
    // x^e mod f
    let mut result: P = vec![1];
    let mut base = rem(&vec![0, 1], f, p);
    let mut e = e;
    while e > 0 {
        if e & 1 == 1 {
            result = rem(&mul(&result, &base, p), f, p);
        }
        base = rem(&mul(&base, &base, p), f, p);
        e >>= 1;
    }
    result
}

fn compose_pow(h: &P, f: &P, p: u64) -> P {
    // h(x)^p mod f, computed by repeated squaring of h
    let mut result: P = vec![1];
    let mut base = h.clone();
    let mut e = p;
    while e > 0 {
        if e & 1 == 1 {
            result = rem(&mul(&result, &base, p), f, p);
        }
        base = rem(&mul(&base, &base, p), f, p);
        e >>= 1;
    }
    result
}

/// Degrees of the irreducible factors of square-free `f` over `F_p`.
fn ddf(f: &P, p: u64) -> Vec<usize> {
    let mut f = f.clone();
    let mut out = vec![];
    let mut h = powmod_x(1, &f, p); // x
    let mut i = 0;
    while f.len() > 2 * (i + 1) {
        i += 1;
        h = compose_pow(&h, &f, p);
        // h - x
        let mut hx = h.clone();
        if hx.len() < 2 {
            hx.resize(2, 0);
        }
        hx[1] = (hx[1] + p - 1) % p;
        let hx = trim(hx);
        let g = gcd(&hx, &f, p);
        let dg = g.len() - 1;
        if dg > 0 {
            for _ in 0..dg / i {
                out.push(i);
            }
            f = divexact(&f, &g, p);
            h = rem(&h, &f, p);
        }
    }
    if f.len() > 1 {
        out.push(f.len() - 1);
    }
    out
}

fn reduce(f: &[BigInt], p: u64) -> P {
    let pb = BigInt::from(p);
    trim(f.iter().map(|c| c.mod_floor(&pb).to_u64().unwrap()).collect())
}

fn deriv(f: &P, p: u64) -> P {
    trim(f.iter().enumerate().skip(1).map(|(i, &c)| mulmod(c, i as u64 % p, p)).collect())
}

const PRIMES: [u64; 24] = [
    1_000_003, 1_000_033, 1_000_037, 1_000_039, 1_000_081, 1_000_099, 1_000_117, 1_000_121, 1_000_133, 1_000_151, 1_000_159, 1_000_171, 1_000_183,
    1_000_187, 1_000_193, 1_000_199, 1_000_211, 1_000_213, 1_000_231, 1_000_249, 1_000_253, 1_000_273,
    1_000_289, 1_000_291,
];

/// Possible degrees (between 1 and deg f - 1) of a nontrivial factor of the
/// square-free integer polynomial `f` over Z.  Empty means irreducible.
#[must_use]
pub fn possible_factor_degrees(f: &[BigInt]) -> BTreeSet<usize> {
    let d = f.len() - 1;
    let mut possible: BTreeSet<usize> = (1..d).collect();
    let mut used = 0;
    for &p in PRIMES.iter().chain([5u64, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].iter()) {
        if possible.is_empty() || used >= 6 {
            break;
        }
        let fp = reduce(f, p);
        if fp.len() != f.len() {
            continue; // p | lc
        }
        if gcd(&fp, &deriv(&fp, p), p).len() > 1 {
            continue; // not square-free mod p
        }
        used += 1;
        let degs = ddf(&fp, p);
        let mut sums = BTreeSet::new();
        sums.insert(0usize);
        for &k in &degs {
            let add: Vec<usize> = sums.iter().map(|s| s + k).collect();
            sums.extend(add);
        }
        possible.retain(|k| sums.contains(k));
    }
    possible
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::from_i64;
    #[test]
    fn degrees() {
        // x^4 - 10x^2 + 1 is irreducible over Z but splits mod every prime
        // into factors of degree <= 2: cannot prove irreducible, possible {2}
        let s = possible_factor_degrees(&from_i64(&[1, 0, -10, 0, 1]));
        assert!(s.iter().all(|&k| k == 2), "{s:?}");
        // (x^2-2)(x^3-3)
        let s = possible_factor_degrees(&crate::poly::mul(&from_i64(&[-2, 0, 1]), &from_i64(&[-3, 0, 0, 1])));
        assert!(s.contains(&2) && s.contains(&3));
        // x^5 - x - 1 irreducible
        assert!(possible_factor_degrees(&from_i64(&[-1, -1, 0, 0, 0, 1])).is_empty());
    }
}
