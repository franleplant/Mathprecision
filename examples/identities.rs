//! A gallery of identities and near-misses, each decided exactly.
//!
//! ```text
//! cargo run --release --example identities
//! ```
//!
//! True identities print `true`; near-misses (equal to many digits but not
//! equal) print `false` with the size of the gap.  Nothing is decided by
//! looking at a few digits: equalities are proved symbolically, and
//! inequalities are separated by rigorous error bounds.

use mathprecision::Real;
use std::time::Instant;

fn r(n: i64) -> Real {
    Real::from(n)
}
fn s(n: i64) -> Real {
    r(n).sqrt().unwrap()
}
fn q(a: i64, b: i64) -> Real {
    Real::rational(a, b)
}

fn check(name: &str, lhs: &Real, rhs: &Real) {
    let t = Instant::now();
    let res = lhs.try_eq(rhs);
    let el = t.elapsed();
    match res {
        Ok(true) => println!("  true   {name:<52} ({el:.1?})"),
        Ok(false) => {
            let gap = (lhs - rhs).abs();
            println!("  false  {name:<52} gap {gap:.3e} ({el:.1?})");
        }
        Err(e) => println!("  ?      {name:<52} {e}"),
    }
}

fn main() {
    let pi = Real::pi();
    let phi = (r(1) + s(5)) / r(2);
    let ln = |x: Real| x.ln().unwrap();

    println!("Identities");
    check("Machin: 4 atan(1/5) - atan(1/239) = π/4", &(r(4) * q(1, 5).atan() - q(1, 239).atan()), &(&pi / r(4)));
    check("Euler: atan(1/2) + atan(1/3) = π/4", &(q(1, 2).atan() + q(1, 3).atan()), &(&pi / r(4)));
    check("cos(π/5) = φ/2", &(&pi / r(5)).cos(), &(&phi / r(2)));
    check("denesting: √(5 + 2√6) = √2 + √3", &(r(5) + r(2) * s(6)).sqrt().unwrap(), &(s(2) + s(3)));
    check("Cardano: ∛(2+√5) + ∛(2-√5) = 1", &((r(2) + s(5)).cbrt() + (r(2) - s(5)).cbrt()), &r(1));
    check(
        "Ramanujan: ∛(∛2 - 1) = ∛(1/9) - ∛(2/9) + ∛(4/9)",
        &(r(2).cbrt() - r(1)).cbrt(),
        &(q(1, 9).cbrt() - q(2, 9).cbrt() + q(4, 9).cbrt()),
    );
    check("φ² = φ + 1", &(&phi * &phi), &(&phi + r(1)));
    check("3 ln φ = ln(2 + √5)", &(ln(phi) * r(3)), &ln(r(2) + s(5)));
    check("asinh(1) = ln(1 + √2)", &r(1).asinh(), &ln(r(1) + s(2)));
    check("ln(2+√3) + ln(2-√3) = 0", &(ln(r(2) + s(3)) + ln(r(2) - s(3))), &r(0));
    check("e^(√2+√3) = e^√2 · e^√3", &(s(2) + s(3)).exp(), &(s(2).exp() * s(3).exp()));
    check("e^(iπ) = -1, real part: cos π = -1", &pi.cos(), &r(-1));
    check("sin(1000)² + cos(1000)² = 1", &(r(1000).sin().powi(2).unwrap() + r(1000).cos().powi(2).unwrap()), &r(1));
    check(
        "sin 3x = 3 sin x - 4 sin³x at x = √2",
        &(r(3) * s(2)).sin(),
        &(r(3) * s(2).sin() - r(4) * s(2).sin().powi(3).unwrap()),
    );
    check("asin(sin 3) = π - 3", &r(3).sin().asin().unwrap(), &(&pi - r(3)));
    check("2 atan(√5 - 2) = atan(1/2)", &((s(5) - r(2)).atan() * r(2)), &q(1, 2).atan());
    check("tan(π/12) = 2 - √3", &(&pi / r(12)).tan().unwrap(), &(r(2) - s(3)));
    check(
        "heptagon: 1/sin(π/7) = 1/sin(2π/7) + 1/sin(3π/7)",
        &(&pi / r(7)).sin().recip().unwrap(),
        &((r(2) * &pi / r(7)).sin().recip().unwrap() + (r(3) * &pi / r(7)).sin().recip().unwrap()),
    );
    check("log₂(1024) = 10", &r(1024).log2().unwrap(), &r(10));
    check("e^(ln 2 · 1/3) = ∛2", &(r(2).ln().unwrap() / r(3)).exp(), &r(2).cbrt());

    println!("\nNear-misses (equal to many digits, but not equal)");
    check("e^(π√163) = 640320³ + 744", &(&pi * s(163)).exp(), &(r(640_320).powi(3).unwrap() + r(744)));
    check("e^π - π = 20", &(pi.exp() - &pi), &r(20));
    check("π = 355/113", &pi, &q(355, 113));
    check("π⁴ + π⁵ = e⁶", &(pi.powi(4).unwrap() + pi.powi(5).unwrap()), &r(6).exp());
    check("sin(2017 · ⁵√2) = -1", &(r(2017) * r(2).nth_root(5).unwrap()).sin(), &r(-1));
    check("√(10) + √(11) = √(42) (nearly)", &(s(10) + s(11)), &s(42));
    check("e^(π√58) = 396⁴ - 104", &(&pi * s(58)).exp(), &(r(396).powi(4).unwrap() - r(104)));
    check("ln(640320³ + 744)/√163 = π", &(ln(r(640_320).powi(3).unwrap() + r(744)) / s(163)), &pi);
}
