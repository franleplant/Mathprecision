//! Integration tests: exact trigonometric values and identities.

use mathprecision::Real;

fn r(n: i64) -> Real {
    Real::from(n)
}
fn q(n: i64, d: i64) -> Real {
    Real::rational(n, d)
}

#[test]
fn pythagoras_and_multiple_angles() {
    for x in [r(1), q(1, 3), r(2).sqrt().unwrap(), Real::e(), Real::pi() + r(1)] {
        let (s, c) = (x.sin(), x.cos());
        assert!(s.is_certified() && c.is_certified(), "{s:?}");
        assert_eq!(&s * &s + &c * &c, r(1));
        // double angle
        let x2 = &x * r(2);
        assert_eq!(x2.sin(), r(2) * &s * &c);
        assert_eq!(x2.cos(), &c * &c - &s * &s);
        // half angle consistency (forces subdividing the angle generator)
        let h = &x / r(2);
        assert_eq!(h.sin() * h.cos() * r(2), s);
        // tan = sin / cos
        assert_eq!(x.tan().unwrap(), &s / &c);
        // numerics
        let xf = x.to_f64();
        assert!((s.to_f64() - xf.sin()).abs() < 1e-15);
        assert!((c.to_f64() - xf.cos()).abs() < 1e-15);
    }
}

#[test]
fn addition_formulas() {
    let (a, b) = (r(1), Real::e());
    let lhs = (&a + &b).sin();
    let rhs = a.sin() * b.cos() + a.cos() * b.sin();
    assert_eq!(lhs, rhs);
    // shifts by rational multiples of π
    assert_eq!((r(1) + Real::pi()).sin(), -r(1).sin());
    assert_eq!((r(1) + Real::pi() / r(2)).sin(), r(1).cos());
    assert_eq!((r(1) + Real::pi() / r(3)).cos(), r(1).cos() / r(2) - r(3).sqrt().unwrap() / r(2) * r(1).sin());
    // sin(1) != sin(2) and ordering
    assert!(r(2).sin() > r(1).sin());
    assert_ne!(r(1).sin(), r(1).cos());
}

#[test]
fn machin_and_friends() {
    let pi = Real::pi();
    // Machin: π/4 = 4 atan(1/5) - atan(1/239)
    assert_eq!(r(4) * q(1, 5).atan() - q(1, 239).atan(), &pi / r(4));
    // Euler: π/4 = atan(1/2) + atan(1/3)
    assert_eq!(q(1, 2).atan() + q(1, 3).atan(), &pi / r(4));
    // Størmer: π/4 = 12 atan(1/18) + 8 atan(1/57) - 5 atan(1/239)
    assert_eq!(r(12) * q(1, 18).atan() + r(8) * q(1, 57).atan() - r(5) * q(1, 239).atan(), &pi / r(4));
    // atan(2) + atan(3) = 3π/4
    assert_eq!(r(2).atan() + r(3).atan(), r(3) * &pi / r(4));
    // a non-identity is decided too
    assert!(q(1, 2).atan() + q(1, 4).atan() < &pi / r(4));
    // round trips
    assert_eq!(q(1, 2).atan().tan().unwrap(), q(1, 2));
    assert_eq!(q(3, 4).atan().sin(), q(3, 5));
    assert_eq!(q(1, 7).atan().cos().powi(2).unwrap(), q(49, 50));
    assert!(q(1, 2).atan().is_certified());
}

#[test]
fn inverse_trig() {
    assert_eq!(q(1, 2).asin().unwrap(), Real::pi() / r(6));
    assert_eq!(q(3, 5).asin().unwrap(), q(3, 4).atan());
    assert_eq!(q(3, 5).acos().unwrap(), q(4, 3).atan());
    assert_eq!(q(1, 3).asin().unwrap().sin(), q(1, 3));
}

#[test]
fn hard_numerics() {
    // sin(10^22) — a classic argument-reduction test (exact value of the double 1e22)
    let x = Real::from_f64(1e22).unwrap();
    assert_eq!(f64::to_bits(x.sin().to_f64()), f64::to_bits(-0.852_200_849_767_188_8));
    // sin(355) is tiny-ish: 355 ≈ 113 π
    assert_eq!(r(355).sin().to_scientific(10), "-3.014435336e-5");
}

/// Regression: keys built from an angle generator that is later subdivided must
/// not be certified (the old and new `tan` generators are algebraically related).
#[test]
fn stale_angle_generators_are_not_certified() {
    let t2h = |x: &Real| r(2) / (r(1) + x.cos()) - r(1); // tan²(x/2)
    let a = t2h(&r(1)).recip().unwrap().exp(); // exp(cot²(1/2))
    let t = t2h(&q(1, 2)); // forces subdividing the angle 1
    let b = ((t.recip().unwrap() + &t) / r(4) - q(1, 2)).exp(); // equal to a
    let d = &a - &b;
    // The difference is truly zero: it must never be reported as nonzero.
    assert!(d.try_signum().is_err() || d.try_signum() == Ok(0));
    assert!(d.checked_div(&d).is_err());
    assert_ne!(a.try_eq(&b), Ok(false));
}
