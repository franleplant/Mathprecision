//! Timings for workloads that used to hang (manual check).
use mathprecision::Real;
use std::time::Instant;

fn time<T: std::fmt::Debug>(name: &str, f: impl FnOnce() -> T) {
    let t = Instant::now();
    let v = f();
    println!("{name:<40} {:>10.3?}  {v:?}", t.elapsed());
}

fn main() {
    let r = Real::from;
    time("sum sqrt(1..=30) to_f64", || (1..=30).map(|k| r(k).sqrt().unwrap()).sum::<Real>().to_f64());
    time("sum sqrt(1..=30) > 112", || (1..=30).map(|k| r(k).sqrt().unwrap()).sum::<Real>() > r(112));
    time("cbrt 2+3+5+7 to_f64", || (r(2).cbrt() + r(3).cbrt() + r(5).cbrt() + r(7).cbrt()).to_f64());
    time("20000-term pi loop to_f64", || {
        let mut q = Real::zero();
        for k in 0..20_000 {
            q += Real::pi() * r(k % 5);
        }
        q.to_f64()
    });
    time("sum sin(k) k<=100 to_f64", || (1..=100).map(|k| r(k).sin()).sum::<Real>().to_f64());
    time("sin(1000)^2+cos(1000)^2 == 1", || {
        let x = r(1000);
        (x.sin() * x.sin() + x.cos() * x.cos()).try_eq(&Real::one())
    });
    time("sorting 200 mixed values", || {
        let mut v: Vec<Real> =
            (1..=200).map(|k| (r(k).sqrt().unwrap() * Real::pi()).sin() + r(k).ln().unwrap()).collect();
        v.sort_by(|a, b| a.partial_cmp(b).unwrap());
        v[0].to_f64()
    });
}
