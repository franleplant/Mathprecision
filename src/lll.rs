//! LLL lattice basis reduction (exact rational arithmetic, δ = 3/4).
//!
//! Used to *guess* integer relations (e.g. minimal polynomials of algebraic
//! numbers).  Every guess is verified exactly by the caller, so LLL's output
//! never affects correctness — only performance.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

fn dot(a: &[BigInt], b: &[BigInt]) -> BigInt {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// Reduce the rows of `b` in place (integral LLL, Cohen Alg. 2.6.7).
/// Rows must be linearly independent.
pub fn lll(b: &mut [Vec<BigInt>]) {
    fn red(b: &mut [Vec<BigInt>], d: &[BigInt], lam: &mut [Vec<BigInt>], k: usize, l: usize) {
        let two_l: BigInt = &lam[k][l] * BigInt::from(2);
        if two_l.abs() > d[l] {
            // q = round(lam / d_l)
            let num: BigInt = &lam[k][l] * BigInt::from(2) + &d[l];
            let q = num_integer::Integer::div_floor(&num, &(&d[l] * BigInt::from(2)));
            {
                let (lo, hi) = b.split_at_mut(k - 1);
                for (x, y) in hi[0].iter_mut().zip(&lo[l - 1]) {
                    *x -= &q * y;
                }
            }
            let t = &q * &d[l];
            lam[k][l] -= t;
            // l < k, so row l lies before row k.
            let (lo, hi) = lam.split_at_mut(k);
            for (x, y) in hi[0][1..l].iter_mut().zip(&lo[l][1..l]) {
                *x -= &q * y;
            }
        }
    }

    let n = b.len();
    if n <= 1 {
        return;
    }
    // 1-indexed internally: d[0..=n], lam[i][j] for j < i.
    let mut d = vec![BigInt::zero(); n + 1];
    let mut lam = vec![vec![BigInt::zero(); n + 1]; n + 1];
    d[0] = BigInt::one();
    d[1] = dot(&b[0], &b[0]);
    let mut k = 2usize;
    let mut kmax = 1usize;
    let mut iterations = 0u64;

    while k <= n {
        iterations += 1;
        if iterations > 200_000 {
            return; // safety valve: output is only a heuristic
        }
        if k > kmax {
            kmax = k;
            for j in 1..=k {
                let mut u = dot(&b[k - 1], &b[j - 1]);
                for i in 1..j {
                    u = (&d[i] * &u - &lam[k][i] * &lam[j][i]) / &d[i - 1];
                }
                if j < k {
                    lam[k][j] = u;
                } else {
                    if u.is_zero() {
                        return; // dependent vectors; give up
                    }
                    d[k] = u;
                }
            }
        }
        loop {
            red(b, &d, &mut lam, k, k - 1);
            let lhs = BigInt::from(4) * &d[k] * &d[k - 2];
            let rhs = BigInt::from(3) * &d[k - 1] * &d[k - 1] - BigInt::from(4) * &lam[k][k - 1] * &lam[k][k - 1];
            if lhs < rhs {
                // SWAP(k)
                b.swap(k - 1, k - 2);
                {
                    let (lo, hi) = lam.split_at_mut(k);
                    hi[0][1..k - 1].swap_with_slice(&mut lo[k - 1][1..k - 1]);
                }
                let l = lam[k][k - 1].clone();
                let bb = (&d[k - 2] * &d[k] + &l * &l) / &d[k - 1];
                for row in &mut lam[k + 1..=kmax] {
                    let t = row[k].clone();
                    row[k] = (&d[k] * &row[k - 1] - &l * &t) / &d[k - 1];
                    row[k - 1] = (&bb * &t + &l * &row[k]) / &d[k];
                }
                d[k - 1] = bb;
                if k > 2 {
                    k -= 1;
                }
                iterations += 1;
                if iterations > 200_000 {
                    return;
                }
            } else {
                for l in (1..k - 1).rev() {
                    red(b, &d, &mut lam, k, l);
                }
                k += 1;
                break;
            }
        }
    }
}

/// Try to find a nonzero integer vector `c` (length `vals.len()`) with
/// `sum c_i vals_i ≈ 0`, where `vals_i` are given as integers scaled by a
/// common power of two.  Returns the shortest candidate found.
#[must_use]
pub fn integer_relation(vals: &[BigInt]) -> Option<Vec<BigInt>> {
    let n = vals.len();
    let mut basis: Vec<Vec<BigInt>> = (0..n)
        .map(|i| {
            let mut row = vec![BigInt::zero(); n + 1];
            row[i] = BigInt::one();
            row[n].clone_from(&vals[i]);
            row
        })
        .collect();
    lll(&mut basis);
    // the shortest reduced vector overall: small coefficients *and* a small
    // residual `sum c_i vals_i` (a row with tiny coefficients but a large
    // residual is not a relation)
    let best = basis.into_iter().min_by_key(|r| r.iter().map(num_traits::Signed::abs).max().unwrap_or_default())?;
    let c: Vec<BigInt> = best[..n].to_vec();
    if c.iter().all(num_traits::Zero::is_zero) { None } else { Some(c) }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn finds_sqrt2_relation() {
        // 1, sqrt2, 2 scaled by 2^60
        let s = BigInt::from(1u64 << 60);
        let r2 = BigInt::from(1_630_477_228_166_597_777_u64); // sqrt2 * 2^60
        let c = integer_relation(&[s.clone(), r2, s * 2]).unwrap();
        // expect +-(2, 0, -1)
        assert!(c == vec![2.into(), 0.into(), (-1).into()] || c == vec![(-2).into(), 0.into(), 1.into()], "{c:?}");
    }
}
