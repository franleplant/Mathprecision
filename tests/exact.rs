//! Integration tests: exactness of arithmetic, comparisons and printing.

use mathprecision::{Error, Real};
use std::cmp::Ordering;

fn r(n: i64) -> Real {
    Real::from(n)
}
fn q(n: i64, d: i64) -> Real {
    Real::rational(n, d)
}
/// Asserts that two doubles are identical (bitwise, so also exact).
#[track_caller]
fn assert_same(a: f64, b: f64) {
    assert!(a.to_bits() == b.to_bits(), "{a:e} != {b:e}");
}

#[test]
fn rational_arithmetic_is_exact() {
    let x = q(1, 10) + q(2, 10);
    assert_eq!(x, q(3, 10));
    assert_same(x.to_f64(), 0.3); // correctly rounded, unlike 0.1 + 0.2 in f64
    assert_eq!(format!("{x}"), "0.3");
    assert_eq!(format!("{}", q(1, 3)), "0.33333333333333333333");
    assert_eq!(format!("{:.5}", q(2, 3)), "0.66667");
    assert_eq!(format!("{:.0}", q(5, 2)), "2"); // ties to even
    assert_eq!(format!("{:.0}", q(7, 2)), "4");
}

#[test]
fn algebraic_identities() {
    let s2 = r(2).sqrt().unwrap();
    let s3 = r(3).sqrt().unwrap();
    let s6 = r(6).sqrt().unwrap();
    assert_eq!(&s2 * &s3, s6);
    assert_eq!(&s2 * &s2, r(2));
    assert!((&s2 * &s2).is_rational());
    // denesting: sqrt(5 + 2 sqrt6) = sqrt2 + sqrt3
    let lhs = (r(5) + r(2) * &s6).sqrt().unwrap();
    assert_eq!(lhs, &s2 + &s3);
    // golden ratio
    let phi = (r(1) + r(5).sqrt().unwrap()) / r(2);
    assert_eq!(&phi * &phi, &phi + r(1));
    assert_eq!(r(2).cbrt().powi(3).unwrap(), r(2));
    assert!(s3 > s2);
}

#[test]
fn polynomial_roots() {
    // x^3 - 2x - 5 (Wallis)
    let roots = Real::roots_of(&[-5, -2, 0, 1]);
    assert_eq!(roots.len(), 1);
    let x = &roots[0];
    let val = x.powi(3).unwrap() - r(2) * x - r(5);
    assert_eq!(val, r(0));
    assert_eq!(x.to_decimal(30), "2.094551481542326591482386540579");
    // x^2 - 2 roots are +-sqrt2
    let roots = Real::roots_of(&[-2, 0, 1]);
    assert_eq!(roots[1], r(2).sqrt().unwrap());
    assert_eq!(roots[0], -r(2).sqrt().unwrap());
}

#[test]
fn transcendental_identities_are_exact() {
    let pi = Real::pi();
    let e = Real::e();
    assert_eq!(&pi - &pi, r(0));
    assert_eq!((&pi * &pi).sqrt().unwrap(), pi);
    assert_eq!(r(2).ln().unwrap().exp(), r(2));
    assert_eq!((&e * &e).ln().unwrap(), r(2));
    assert_eq!(r(8).ln().unwrap(), r(3) * r(2).ln().unwrap());
    assert_eq!(r(6).ln().unwrap(), r(2).ln().unwrap() + r(3).ln().unwrap());
    assert_eq!(q(1, 2).ln().unwrap(), -r(2).ln().unwrap());
    assert_eq!((&pi + r(1)).exp(), &e * pi.exp());
    assert_eq!(pi.exp() * (-&pi).exp(), r(1));
    assert_eq!(r(2).log2().unwrap(), r(1));
    assert_eq!(r(1000).log10().unwrap(), r(3));
    assert_eq!(r(2).sqrt().unwrap().ln().unwrap() * r(2), r(2).ln().unwrap());
    // e^(i pi)-style identities restricted to reals:
    assert_eq!((Real::pi() / r(6)).sin(), q(1, 2));
    assert_eq!((Real::pi() / r(4)).cos(), r(2).sqrt().unwrap() / r(2));
    assert_eq!((Real::pi() / r(3)).tan().unwrap(), r(3).sqrt().unwrap());
    assert_eq!(r(1).atan() * r(4), pi);
    assert_eq!(q(1, 2).asin().unwrap(), Real::pi() / r(6));
    // pi^(1/2) squared
    assert_eq!(pi.sqrt().unwrap().powi(2).unwrap(), pi);
    // 2^(log2(3)) = 3 via pow
    let l = r(3).log2().unwrap();
    assert_eq!(r(2).pow(&l).unwrap(), r(3));
    // hyperbolic: cosh^2 - sinh^2 = 1
    let x = Real::pi();
    assert_eq!(x.cosh().powi(2).unwrap() - x.sinh().powi(2).unwrap(), r(1));
}

#[test]
fn comparisons_that_are_hard_for_floats() {
    let pi = Real::pi();
    let e = Real::e();
    // e^pi vs pi^e
    assert_eq!(pi.exp().try_cmp(&e.pow(&pi).unwrap()), Ok(Ordering::Equal));
    assert!(pi.exp() > pi.pow(&e).unwrap());
    // Ramanujan's constant is not an integer, though within 1e-12 of one
    let ram = (&pi * r(163).sqrt().unwrap()).exp();
    let n: num_bigint::BigInt = "262537412640768744".parse().unwrap();
    assert!(ram < Real::from(n.clone()));
    assert_eq!(ram.floor(), n - 1);
    assert_eq!(ram.to_decimal(15), "262537412640768743.999999999999250");
    // pi and 355/113 differ far down
    assert!(pi < q(355, 113));
    // log 2 + log 3 - log 6 is exactly zero, while a nearby quantity isn't
    let z = r(2).ln().unwrap() + r(3).ln().unwrap() - r(6).ln().unwrap();
    assert!(z.is_zero());
    assert_eq!(z.signum(), 0);
}

#[test]
fn correct_rounding_to_f64() {
    assert_same(Real::pi().to_f64(), std::f64::consts::PI);
    assert_same(Real::e().to_f64(), std::f64::consts::E);
    assert_same(r(2).sqrt().unwrap().to_f64(), std::f64::consts::SQRT_2);
    assert_same(r(2).ln().unwrap().to_f64(), std::f64::consts::LN_2);
    assert_same(r(10).ln().unwrap().to_f64(), std::f64::consts::LN_10);
    assert_same(q(1, 3).to_f64(), 1.0 / 3.0);
    assert_eq!(f32::to_bits((-Real::pi()).to_f32()), f32::to_bits(-std::f32::consts::PI));
    // exact round trip of arbitrary doubles
    for v in [0.1f64, 1e-310, 123_456_789.123, -2.5e300] {
        assert_same(Real::from_f64(v).unwrap().to_f64(), v);
    }
    // huge and tiny transcendental values
    assert_same(r(100).exp().to_f64(), 2.688_117_141_816_135_6e43);
    assert_same(r(-100).exp().to_f64(), 3.720_075_976_020_836e-44);
}

#[test]
fn printing() {
    assert_eq!(Real::pi().to_decimal(50), "3.14159265358979323846264338327950288419716939937511");
    assert_eq!(Real::e().to_decimal(30), "2.718281828459045235360287471353");
    assert_eq!(Real::pi().to_scientific(6), "3.14159e0");
    assert_eq!(r(-12345).to_scientific(3), "-1.23e4");
    assert_eq!((Real::pi() * r(1_000_000)).to_scientific(4), "3.142e6");
    assert_eq!(format!("{:.3}", -Real::pi()), "-3.142");
}

#[test]
fn symbolic_forms() {
    let x = Real::pi() * r(2) + r(2).ln().unwrap();
    assert!(x.is_certified());
    assert!(!x.is_algebraic());
    let s = x.symbolic();
    assert!(s.contains("π") && s.contains("log(2)"), "{s}");
    assert_eq!(r(2).sqrt().unwrap().symbolic(), "√2");
}

#[test]
fn errors() {
    assert_eq!(r(1).checked_div(&(Real::pi() - Real::pi())).unwrap_err(), Error::DivisionByZero);
    assert!(matches!(r(-1).sqrt(), Err(Error::Domain(_))));
    assert!(matches!(r(0).ln(), Err(Error::Domain(_))));
    assert_eq!((Real::pi() / r(2)).tan().unwrap_err(), Error::DivisionByZero);
}

#[test]
fn uncertified_values_still_work_numerically() {
    // log of a non-monomial is outside the certified machinery
    let s = (Real::pi() + r(1)).ln().unwrap();
    assert!(!s.is_certified());
    assert_same(s.to_f64(), std::f64::consts::PI.ln_1p());
    assert!(s > q(14, 10));
    // formal rules still apply to uncertified generators
    assert!((&s - &s).is_zero());
    assert_eq!(s.exp(), Real::pi() + r(1));
    let t = (Real::pi() + r(1)).sqrt().unwrap();
    assert_eq!(&t * &t, Real::pi() + r(1));
}

#[test]
fn parsing() {
    let x: Real = "0.1".parse().unwrap();
    assert_eq!(x, q(1, 10));
    let y: Real = "-1.5e-3".parse().unwrap();
    assert_eq!(y, q(-3, 2000));
    let z: Real = "22/7".parse().unwrap();
    assert!(z > Real::pi());
}

#[test]
fn formatting_flags_and_total_order() {
    let pi = Real::pi();
    assert_eq!(format!("{pi:10.3}"), "     3.142");
    assert_eq!(format!("{pi:<10.3}|"), "3.142     |");
    assert_eq!(format!("{pi:+.2}"), "+3.14");
    assert_eq!(format!("{:08.2}", -&pi), "-0003.14");
    assert_eq!(format!("{pi:.4e}"), "3.1416e0");
    assert_eq!(format!("{:e}", Real::rational(1, 8)), "1.25000000000000000000e-1");
    let mut v = vec![Real::e(), Real::pi(), r(2).sqrt().unwrap(), q(-1, 3)];
    v.sort();
    assert_eq!(v, vec![q(-1, 3), r(2).sqrt().unwrap(), Real::e(), Real::pi()]);
    let set: std::collections::BTreeSet<Real> = v.into_iter().collect();
    assert!(set.contains(&Real::pi()));
}

#[test]
fn extended_api() {
    let pi = Real::pi();
    // atan2 in all quadrants
    assert_eq!(r(1).atan2(&r(1)).unwrap(), &pi / r(4));
    assert_eq!(r(1).atan2(&r(-1)).unwrap(), r(3) * &pi / r(4));
    assert_eq!(r(-1).atan2(&r(-1)).unwrap(), r(-3) * &pi / r(4));
    assert_eq!(r(-1).atan2(&r(0)).unwrap(), -&pi / r(2));
    assert_eq!(r(0).atan2(&r(-5)).unwrap(), Real::pi());
    assert_eq!(r(0).atan2(&r(0)).unwrap(), r(0));
    assert_eq!(r(3).hypot(&r(4)).unwrap(), r(5));
    assert_eq!(r(10).exp2(), r(1024));
    assert_eq!(q(1, 2).exp2(), r(2).sqrt().unwrap());
    assert_eq!(r(180).to_radians(), Real::pi());
    assert_eq!(Real::tau() / r(2), Real::pi());
    // rounding family
    assert_eq!(q(5, 2).round(), 3.into());
    assert_eq!(q(-5, 2).round(), (-3).into());
    assert_eq!(q(5, 2).try_round_half_even().unwrap(), 2.into());
    assert_eq!(q(-7, 2).trunc(), (-3).into());
    assert_eq!(q(-7, 2).fract(), q(-1, 2));
    assert_eq!(pi.trunc(), 3.into());
    // assignment operators, sums over references, Default, TryFrom
    let mut x = Real::default();
    x += r(3);
    x *= &pi;
    x -= 1;
    x /= r(2);
    assert_eq!(x, (r(3) * &pi - r(1)) / r(2));
    let v = [r(1), r(2), r(3)];
    assert_eq!(v.iter().sum::<Real>(), r(6));
    assert_eq!(v.iter().product::<Real>(), r(6));
    assert_eq!(Real::try_from(0.5f64).unwrap(), q(1, 2));
    assert!(Real::try_from(f64::NAN).is_err());
}
