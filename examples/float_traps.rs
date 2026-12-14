//! Classic floating-point traps, side by side with exact arithmetic.
//!
//! ```text
//! cargo run --release --example float_traps
//! ```
#![allow(clippy::float_cmp, clippy::suboptimal_flops, reason = "demonstrates naive f64 arithmetic on purpose")]

use mathprecision::Real;

fn r(n: i64) -> Real {
    Real::from(n)
}

fn heading(s: &str) {
    println!("\n== {s} {}", "=".repeat(70usize.saturating_sub(s.len())));
}

fn main() {
    heading("0.1 + 0.2");
    println!("f64:   0.1 + 0.2 == 0.3  ->  {}", 0.1_f64 + 0.2 == 0.3);
    let (a, b, c) = ("0.1".parse::<Real>().unwrap(), "0.2".parse::<Real>().unwrap(), "0.3".parse::<Real>().unwrap());
    println!("exact: 0.1 + 0.2 == 0.3  ->  {}", a + b == c);
    println!("the f64 nearest 0.1 is exactly {}", Real::from_f64(0.1).unwrap().to_decimal(55));

    heading("Rump's polynomial (1988)");
    // f(a, b) = 333.75 b^6 + a^2 (11 a^2 b^2 - b^6 - 121 b^4 - 2) + 5.5 b^8 + a / (2b)
    let (fa, fb) = (77617.0_f64, 33096.0_f64);
    let f64v = 333.75 * fb.powi(6)
        + fa * fa * (11.0 * fa * fa * fb * fb - fb.powi(6) - 121.0 * fb.powi(4) - 2.0)
        + 5.5 * fb.powi(8)
        + fa / (2.0 * fb);
    let (ea, eb) = (r(77617), r(33096));
    let p = |x: &Real, n: i64| x.powi(n).unwrap();
    let exact = "333.75".parse::<Real>().unwrap() * p(&eb, 6)
        + &ea * &ea * (r(11) * &ea * &ea * &eb * &eb - p(&eb, 6) - r(121) * p(&eb, 4) - r(2))
        + "5.5".parse::<Real>().unwrap() * p(&eb, 8)
        + &ea / (r(2) * &eb);
    println!("f64:   {f64v:e}");
    println!("exact: {}  = {:.20}", exact.symbolic(), exact);

    heading("Muller's recurrence: x(n+1) = 111 - (1130 - 3000/x(n-1)) / x(n)");
    println!("Starting from 11/2 and 61/11 it converges to 6; rounding errors push f64 to 100.");
    let (mut f0, mut f1) = (5.5_f64, 61.0 / 11.0);
    let (mut e0, mut e1) = (Real::rational(11, 2), Real::rational(61, 11));
    println!("{:>4}  {:>22}  {:>22}", "n", "f64", "exact");
    for n in 2..=30 {
        let f2 = 111.0 - (1130.0 - 3000.0 / f0) / f1;
        let e2 = r(111) - (r(1130) - r(3000) / &e0) / &e1;
        (f0, f1) = (f1, f2);
        (e0, e1) = (e1, e2);
        if n % 4 == 2 || n == 30 {
            println!("{n:>4}  {f1:>22.15}  {e1:>22.15}");
        }
    }

    heading("Catastrophic cancellation: (1 - cos x) / x^2 at x = 1e-8");
    let x = 1e-8_f64;
    println!("f64:   {:e}", (1.0 - x.cos()) / (x * x));
    let xe = "1e-8".parse::<Real>().unwrap();
    let v = (r(1) - xe.cos()) / (&xe * &xe);
    println!("exact: {v:.25}");

    heading("Summation order");
    let terms = [1e16_f64, 1.0, -1e16];
    println!("f64:   1e16 + 1 - 1e16 = {}", terms.iter().sum::<f64>());
    let s: Real = terms.iter().map(|t| Real::from_f64(*t).unwrap()).sum();
    println!("exact: 1e16 + 1 - 1e16 = {s}");

    heading("Is it an integer? e^(π√163)");
    let ram = (Real::pi() * r(163).sqrt().unwrap()).exp();
    println!("f64 says:  {:.3}", (std::f64::consts::PI * 163f64.sqrt()).exp());
    println!("exact:     {ram:.30}");
    println!("is it 640320^3 + 744?  {}", ram == r(640_320).powi(3).unwrap() + r(744));

    heading("Correct rounding");
    let v = r(2).sqrt().unwrap() * r(3).sqrt().unwrap();
    println!("√2·√3 as f64: exact rounding {:e}, f64 arithmetic {:e}", v.to_f64(), 2f64.sqrt() * 3f64.sqrt());
    println!("√6 as f64:    {:e}  (√2·√3 == √6 exactly: {})", 6f64.sqrt(), v == r(6).sqrt().unwrap());
}
