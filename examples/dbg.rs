use mathprecision::algebraic::Alg;
use mathprecision::poly;
fn main(){
        let c = Alg::from_int(2).nth_root(3).unwrap();
        let roots = Alg::roots_of(&poly::from_i64(&[-2, 0, 0, 1]));
        for p in [-4i64,-10,-30,-60] { eprintln!("{p} {} {}", roots[0].cr().appr(p), c.cr().appr(p)); }
        let s = poly::sum_poly(&roots[0].poly(), &c.neg().poly());
        eprintln!("{:?}", s);
        let d = roots[0].cr().sub(&c.cr());
        for p in [-4i64,-10,-30,-60] { eprintln!("{p} {}", d.appr(p)); }
}
