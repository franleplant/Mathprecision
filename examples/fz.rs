//! Long-running fuzzer: `cargo run --release --example fz -- [seed] [count] [depth]`.
//!
//! Reuses the generators of `tests/fuzz.rs` and reports numeric mismatches,
//! failed exact laws and slow operations instead of panicking.

#[path = "../tests/fuzz.rs"]
mod fuzz;

use fuzz::{Rng, make};
use mathprecision::{Error, Real};

/// A named exact-law check.
type Check<'a> = (&'a str, Box<dyn Fn() -> Result<bool, Error> + 'a>);

fn main() {
    let args: Vec<u64> = std::env::args().skip(1).map(|a| a.parse().unwrap()).collect();
    let depth = args.get(2).copied().map_or(2, |d| u32::try_from(d).expect("depth fits in u32"));
    let (seed, count) = (args.first().copied().unwrap_or(12345), args.get(1).copied().unwrap_or(150));
    let mut rng = Rng(seed);
    for i in 0..count {
        let t0 = std::time::Instant::now();
        let (a, fa) = make(&mut rng, depth);
        let (b, _) = make(&mut rng, depth);
        let tf = std::time::Instant::now();
        let af = a.to_f64();
        if tf.elapsed().as_secs_f64() > 0.5 {
            println!("{i} to_f64 took {:?}", tf.elapsed());
        }
        if (af - fa).abs() > 1e-9 * fa.abs().max(1.0) {
            println!("{i} NUMERIC {a:?} {fa}");
        }
        let checks: Vec<Check> = vec![
            ("add", Box::new(|| (&(&a + &b) - &b).try_eq(&a))),
            ("div", Box::new(|| if b.is_zero() { Ok(true) } else { (&(&a * &b) / &b).try_eq(&a) })),
            ("lnexp", Box::new(|| if a.signum() > 0 { a.ln().unwrap().exp().try_eq(&a) } else { Ok(true) })),
            (
                "sqrt",
                Box::new(|| if a.signum() > 0 { a.sqrt().unwrap().powi(2).unwrap().try_eq(&a) } else { Ok(true) }),
            ),
            ("expln", Box::new(|| a.exp().ln().unwrap().try_eq(&a))),
            ("expneg", Box::new(|| (a.exp() * (-&a).exp()).try_eq(&Real::one()))),
        ];
        for (n, c) in checks {
            let tc = std::time::Instant::now();
            let r = c();
            if tc.elapsed().as_secs_f64() > 0.5 {
                println!("{i} check {n} took {:?}", tc.elapsed());
            }
            if r != Ok(true) {
                println!("{i} {n} {r:?}\n  a={a:?}\n  b={b:?}");
            }
        }
        if t0.elapsed().as_secs_f64() > 2.0 {
            println!("{i} SLOW {:?}\n  a={a:?}\n  b={b:?}", t0.elapsed());
        }
    }
}
