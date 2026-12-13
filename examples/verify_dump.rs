//! Prints values at 120 decimals for cross-checking against mpmath.
use mathprecision::Real;
fn main() {
    let r = |n: i64| Real::from(n);
    let q = |n: i64, d: i64| Real::rational(n, d);
    let mut cases: Vec<(String, Real)> = vec![];
    for (name, x) in [
        ("1", r(1)),
        ("-7/3", q(-7, 3)),
        ("1/1000", q(1, 1000)),
        ("123", r(123)),
        ("-345", r(-345)),
        ("10^-9", q(1, 1_000_000_000)),
        ("355/113", q(355, 113)),
        ("0.5", q(1, 2)),
        ("40", r(40)),
    ] {
        cases.push((format!("exp({name})"), x.exp()));
        if x.signum() > 0 {
            cases.push((format!("ln({name})"), x.ln().unwrap()));
            cases.push((format!("sqrt({name})"), x.sqrt().unwrap()));
        }
        cases.push((format!("sin({name})"), x.sin()));
        cases.push((format!("cos({name})"), x.cos()));
        cases.push((format!("atan({name})"), x.atan()));
        cases.push((format!("cbrt({name})"), x.cbrt()));
    }
    let pi = Real::pi();
    cases.push(("pi".into(), pi.clone()));
    cases.push(("e".into(), Real::e()));
    cases.push(("exp(pi)".into(), pi.exp()));
    cases.push(("pi^e".into(), pi.pow(&Real::e()).unwrap()));
    cases.push(("exp(pi*sqrt(163))".into(), (&pi * r(163).sqrt().unwrap()).exp()));
    cases.push(("sin(10^6)".into(), r(1_000_000).sin()));
    cases.push(("ln(ln(2))".into(), r(2).ln().unwrap().ln().unwrap()));
    cases.push(("exp(e)".into(), Real::e().exp()));
    cases.push(("2^sqrt(2)".into(), r(2).pow(&r(2).sqrt().unwrap()).unwrap()));
    cases.push(("sqrt(2)+sqrt(3)+sqrt(5)".into(), r(2).sqrt().unwrap() + r(3).sqrt().unwrap() + r(5).sqrt().unwrap()));
    cases.push(("asin(1/3)".into(), q(1, 3).asin().unwrap()));
    cases.push(("acos(-1/5)".into(), q(-1, 5).acos().unwrap()));
    cases.push(("tanh(1/2)".into(), q(1, 2).tanh()));
    cases.push(("atanh(1/3)".into(), q(1, 3).atanh().unwrap()));
    cases.push(("log10(7)".into(), r(7).log10().unwrap()));
    for (name, v) in cases {
        println!("{name}\t{}\t{:e}", v.to_decimal(120), v.to_f64());
    }
}
