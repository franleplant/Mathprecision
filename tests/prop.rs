//! Property-based tests with independent exact oracles.
//!
//! Every oracle here is written independently of the library's own rounding
//! and printing code, in the most obviously-correct way available:
//! - nearest `f64`/`f32`: binary search over bit patterns using exact rational
//!   comparisons (`BigRational::from_float` is exact), then an exact midpoint
//!   comparison with ties to even;
//! - decimal printing: exact `BigRational` scaling and half-even rounding;
//! - comparison: `BigRational` ordering, or exact integer reasoning for
//!   algebraic cases.

use mathprecision::Real;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use proptest::prelude::*;
use std::cmp::Ordering;

// ---------------------------------------------------------------------------
// oracles

fn exact_f64(f: f64) -> BigRational {
    BigRational::from_float(f).expect("finite")
}

/// The IEEE-754 binary64 value nearest to `x` (ties to even), by bit search.
fn oracle_f64(x: &BigRational) -> f64 {
    if x.is_zero() {
        return 0.0;
    }
    let ax = x.abs();
    // largest finite bit pattern b with value(b) <= |x|
    let (mut lo, mut hi) = (0u64, f64::MAX.to_bits());
    if exact_f64(f64::MAX) <= ax {
        lo = hi;
    } else {
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if exact_f64(f64::from_bits(mid)) <= ax {
                lo = mid;
            } else {
                hi = mid;
            }
        }
    }
    let below = exact_f64(f64::from_bits(lo));
    let result = if below == ax {
        f64::from_bits(lo)
    } else {
        // the next value up; above MAX it is 2^1024 (rounds to infinity)
        let above = if lo == f64::MAX.to_bits() {
            BigRational::from_integer(BigInt::one() << 1024u32)
        } else {
            exact_f64(f64::from_bits(lo + 1))
        };
        let mid = (&below + &above) / BigRational::from_integer(2.into());
        let up = match ax.cmp(&mid) {
            Ordering::Less => false,
            Ordering::Greater => true,
            Ordering::Equal => lo % 2 == 1,
        };
        if up { f64::from_bits(lo + 1) } else { f64::from_bits(lo) }
    };
    if x.is_negative() { -result } else { result }
}

fn exact_f32(f: f32) -> BigRational {
    BigRational::from_float(f).expect("finite")
}

/// The IEEE-754 binary32 value nearest to `x` (ties to even), by bit search.
fn oracle_f32(x: &BigRational) -> f32 {
    if x.is_zero() {
        return 0.0;
    }
    let ax = x.abs();
    let (mut lo, mut hi) = (0u32, f32::MAX.to_bits());
    if exact_f32(f32::MAX) <= ax {
        lo = hi;
    } else {
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if exact_f32(f32::from_bits(mid)) <= ax {
                lo = mid;
            } else {
                hi = mid;
            }
        }
    }
    let below = exact_f32(f32::from_bits(lo));
    let result = if below == ax {
        f32::from_bits(lo)
    } else {
        let above = if lo == f32::MAX.to_bits() {
            BigRational::from_integer(BigInt::one() << 128u32)
        } else {
            exact_f32(f32::from_bits(lo + 1))
        };
        let mid = (&below + &above) / BigRational::from_integer(2.into());
        let up = match ax.cmp(&mid) {
            Ordering::Less => false,
            Ordering::Greater => true,
            Ordering::Equal => lo % 2 == 1,
        };
        if up { f32::from_bits(lo + 1) } else { f32::from_bits(lo) }
    };
    if x.is_negative() { -result } else { result }
}

/// `x` rounded to `digits` decimals, half to even, as a plain decimal string.
fn oracle_decimal(x: &BigRational, digits: u32) -> String {
    let scale = BigInt::from(10).pow(digits);
    let y = x * BigRational::from_integer(scale);
    let fl = y.floor();
    let frac = &y - &fl;
    let half = BigRational::new(1.into(), 2.into());
    let mut n = fl.to_integer();
    match frac.cmp(&half) {
        Ordering::Greater => n += 1,
        Ordering::Equal if num_integer::Integer::is_odd(&n) => n += 1,
        _ => {}
    }
    // a negative value that rounds to zero keeps its sign (like f64 formatting)
    let neg = n.is_negative() || (n.is_zero() && x.is_negative());
    let s = n.abs().to_string();
    let d = digits as usize;
    let s = if s.len() <= d { format!("{}{s}", "0".repeat(d + 1 - s.len())) } else { s };
    let (int, fr) = s.split_at(s.len() - d);
    let body = if d == 0 { int.to_string() } else { format!("{int}.{fr}") };
    if neg { format!("-{body}") } else { body }
}

fn real_of(q: &BigRational) -> Real {
    Real::from(q.clone())
}

// ---------------------------------------------------------------------------
// strategies

fn bigint(bits: u32) -> impl Strategy<Value = BigInt> {
    (any::<bool>(), proptest::collection::vec(any::<u32>(), 1..=(bits as usize).div_ceil(32))).prop_map(
        |(neg, words)| {
            let n = BigInt::from_slice(num_bigint::Sign::Plus, &words);
            if neg { -n } else { n }
        },
    )
}

fn rational() -> impl Strategy<Value = BigRational> {
    prop_oneof![
        // small
        (-1000i64..1000, 1i64..1000).prop_map(|(n, d)| BigRational::new(n.into(), d.into())),
        // big
        (bigint(256), bigint(256))
            .prop_filter_map("nonzero den", |(n, d)| { (!d.is_zero()).then(|| BigRational::new(n, d)) }),
        // huge / tiny dyadic magnitudes around the f64 range limits
        (bigint(64), -1200i32..1100).prop_map(|(n, e)| {
            let p = BigRational::from_integer(BigInt::one() << e.unsigned_abs());
            let n = BigRational::from_integer(n);
            if e >= 0 { n * p } else { n / p }
        }),
        near_f64_midpoint(),
    ]
}

/// Exact midpoints between adjacent doubles, nudged by tiny amounts or not.
fn near_f64_midpoint() -> impl Strategy<Value = BigRational> {
    (any::<u64>(), -1i32..=1, 60u32..400).prop_filter_map("finite", |(bits, dir, k)| {
        let a = f64::from_bits(bits & 0x7FEF_FFFF_FFFF_FFFF);
        if !a.is_finite() {
            return None;
        }
        let b = f64::from_bits(a.to_bits() + 1);
        let mid = (exact_f64(a) + exact_f64(b)) / BigRational::from_integer(2.into());
        let eps = BigRational::new(1.into(), BigInt::one() << k)
            * exact_f64(a).max(BigRational::new(1.into(), BigInt::one() << 1100u32));
        Some(mid + eps * BigRational::from_integer(dir.into()))
    })
}

fn small_pos() -> impl Strategy<Value = BigRational> {
    (1i64..60, 1i64..12).prop_map(|(n, d)| BigRational::new(n.into(), d.into()))
}

fn small() -> impl Strategy<Value = BigRational> {
    (-40i64..40, 1i64..8).prop_map(|(n, d)| BigRational::new(n.into(), d.into()))
}

// ---------------------------------------------------------------------------
// properties

proptest! {
    #![proptest_config(ProptestConfig { cases: 400, ..ProptestConfig::default() })]

    #[test]
    fn rational_to_f64_is_correctly_rounded(q in rational()) {
        let got = real_of(&q).to_f64();
        let want = oracle_f64(&q);
        prop_assert_eq!(got.to_bits(), want.to_bits(), "q = {}", q);
    }

    #[test]
    fn rational_to_f32_is_correctly_rounded(q in rational()) {
        let got = real_of(&q).to_f32();
        let want = oracle_f32(&q);
        prop_assert_eq!(got.to_bits(), want.to_bits(), "q = {}", q);
    }

    #[test]
    fn f64_round_trip_is_exact(bits in any::<u64>()) {
        let f = f64::from_bits(bits);
        prop_assume!(f.is_finite());
        let r = Real::from_f64(f).unwrap();
        prop_assert_eq!(r.to_f64().to_bits(), if f == 0.0 { 0.0f64.to_bits() } else { f.to_bits() });
        prop_assert_eq!(r.to_rational().unwrap(), exact_f64(f));
    }

    #[test]
    fn rational_arithmetic_and_order_are_exact(a in rational(), b in rational()) {
        let (x, y) = (real_of(&a), real_of(&b));
        prop_assert_eq!((&x + &y).to_rational().unwrap(), &a + &b);
        prop_assert_eq!((&x - &y).to_rational().unwrap(), &a - &b);
        prop_assert_eq!((&x * &y).to_rational().unwrap(), &a * &b);
        if !b.is_zero() {
            prop_assert_eq!((&x / &y).to_rational().unwrap(), &a / &b);
        }
        prop_assert_eq!(x.cmp_exact(&y), a.cmp(&b));
        prop_assert_eq!(x.floor(), a.floor().to_integer());
    }

    #[test]
    fn decimal_printing_is_correctly_rounded(q in rational(), digits in 0u32..30) {
        prop_assume!(q.abs() < BigRational::from_integer(BigInt::one() << 300u32));
        prop_assert_eq!(real_of(&q).to_decimal(digits as usize), oracle_decimal(&q, digits));
    }

    #[test]
    fn decimal_ties_go_to_even(n in -100_000i64..100_000, digits in 0u32..6) {
        // n + 1/2 ulp of the last digit: an exact tie
        let q = BigRational::new(BigInt::from(2 * n + 1), BigInt::from(2) * BigInt::from(10).pow(digits));
        prop_assert_eq!(real_of(&q).to_decimal(digits as usize), oracle_decimal(&q, digits));
    }

    #[test]
    fn transcendental_to_f64_matches_oracle(q in rational(), k in 0u32..4, scale in 1u32..1200) {
        // x = q + c · 2^-scale with c transcendental: never on a midpoint, but
        // can be arbitrarily close to one.
        let c = match k { 0 => Real::pi(), 1 => Real::e(), 2 => Real::from(2).ln().unwrap(), _ => Real::from(1).sin() };
        let tiny = Real::from(BigRational::new(1.into(), BigInt::one() << scale));
        let x = real_of(&q) + c * tiny;
        let got = x.to_f64();
        // independent check: high-precision enclosure rounded by the oracle.
        let bits = 2400 + scale;
        let a = x.approx(bits);
        let eps = BigRational::new(1.into(), BigInt::one() << bits);
        let (lo, hi) = (oracle_f64(&(&a - &eps)), oracle_f64(&(&a + &eps)));
        prop_assume!(lo.to_bits() == hi.to_bits());
        prop_assert_eq!(got.to_bits(), lo.to_bits(), "q = {}, k = {}, scale = {}", q, k, scale);
    }

    #[test]
    fn approx_error_bound_holds(q in rational(), bits in 0u32..400) {
        let a = real_of(&q).approx(bits);
        let err = (a - &q).abs();
        prop_assert!(err <= BigRational::new(1.into(), BigInt::one() << bits));
    }

    #[test]
    fn approx_is_consistent_across_precisions(k in 0u32..6, b1 in 1u32..300, extra in 1u32..300) {
        let x = match k {
            0 => Real::pi(),
            1 => Real::e(),
            2 => Real::from(3).ln().unwrap(),
            3 => Real::from(2).sqrt().unwrap(),
            4 => Real::from(1).atan(),
            _ => Real::from(7).cbrt(),
        };
        let (a1, a2) = (x.approx(b1), x.approx(b1 + extra));
        let tol = BigRational::new(1.into(), BigInt::one() << b1) + BigRational::new(1.into(), BigInt::one() << (b1 + extra));
        prop_assert!((a1 - a2).abs() <= tol);
    }

    #[test]
    fn sqrt_comparisons_are_exact(p in 0i64..10_000, q in 1i64..10_000, n in 0i64..100_000) {
        // compare p/q with sqrt(n): exactly the sign of p^2 - n q^2
        let s = Real::from(n).sqrt().unwrap();
        let r = Real::rational(p, q);
        let want = (p * p).cmp(&(n * q * q));
        prop_assert_eq!(r.cmp_exact(&s), want);
    }

    #[test]
    fn algebraic_laws(a in small_pos(), b in small_pos()) {
        let (x, y) = (real_of(&a), real_of(&b));
        let (sx, sy) = (x.sqrt().unwrap(), y.sqrt().unwrap());
        prop_assert!(&sx * &sx == x);
        prop_assert_eq!(&sx * &sy, (&x * &y).sqrt().unwrap());
        prop_assert!(x.cbrt().powi(3).unwrap() == x);
        let t = &sx + &sy;
        prop_assert_eq!(&t * &t, &x + &y + Real::from(2) * (&x * &y).sqrt().unwrap());
    }

    #[test]
    fn exp_log_laws(a in small(), b in small(), p in small_pos(), q in small_pos()) {
        let (x, y) = (real_of(&a), real_of(&b));
        prop_assert_eq!((&x + &y).exp(), x.exp() * y.exp());
        prop_assert!(x.exp().ln().unwrap() == x);
        let (u, v) = (real_of(&p), real_of(&q));
        prop_assert_eq!((&u * &v).ln().unwrap(), u.ln().unwrap() + v.ln().unwrap());
        prop_assert!(u.ln().unwrap().exp() == u);
        // ordering of exponentials follows ordering of exponents
        prop_assert_eq!(x.exp().cmp_exact(&y.exp()), a.cmp(&b));
    }

    #[test]
    fn trig_laws_are_decided_when_certified(n in -18i64..18, m in -18i64..18) {
        // angles in (1/6)·√3·Z: subdivisions stay small, values stay certified
        let k = Real::from(3).sqrt().unwrap() / Real::from(6);
        let (x, y) = (Real::from(n) * &k, Real::from(m) * &k);
        let (s, c) = (x.sin(), x.cos());
        prop_assert!(s.is_certified() && c.is_certified());
        prop_assert_eq!(&s * &s + &c * &c, Real::one());
        prop_assert_eq!((&x + &y).sin(), &s * y.cos() + &c * y.sin());
        prop_assert_eq!((&x + Real::pi()).cos(), -&c);
        prop_assert_eq!((-&x).sin(), -&s);
    }

    #[test]
    fn order_is_total_and_consistent(a in small(), b in small(), c in small(), k in 0u32..3) {
        let f = |q: &BigRational| -> Real {
            let r = real_of(q);
            match k { 0 => r.exp(), 1 => r.sin(), _ => &r * Real::pi() + Real::from(2).sqrt().unwrap() }
        };
        let (x, y, z) = (f(&a), f(&b), f(&c));
        let xy = x.cmp_exact(&y);
        prop_assert_eq!(y.cmp_exact(&x), xy.reverse());
        if xy != Ordering::Greater && y.cmp_exact(&z) != Ordering::Greater {
            prop_assert!(x.cmp_exact(&z) != Ordering::Greater);
        }
        // the f64 rounding is monotone
        if xy == Ordering::Less {
            prop_assert!(x.to_f64() <= y.to_f64());
        }
    }
}

proptest! {
    // Each case may run to the precision limit (Undecidable), so fewer cases.
    #![proptest_config(ProptestConfig { cases: 40, ..ProptestConfig::default() })]

    #[test]
    fn trig_identities_are_never_refuted(a in small(), b in small()) {
        // arbitrary rational angles may leave the certified class; then the
        // answer may be Undecidable, but never wrong.
        let (x, y) = (real_of(&a), real_of(&b));
        let (s, c) = (x.sin(), x.cos());
        prop_assert_ne!((&s * &s + &c * &c).try_eq(&Real::one()), Ok(false));
        prop_assert_ne!((&x + &y).sin().try_eq(&(&s * y.cos() + &c * y.sin())), Ok(false));
        prop_assert_ne!((&x + Real::pi()).cos().try_eq(&-&c), Ok(false));
    }
}
