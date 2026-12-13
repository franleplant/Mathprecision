//! Formal arithmetic in the field `Q̄_R(g_1, ..., g_n)`: rational functions in
//! transcendental generators (π, logarithms, exponentials, ...) with real
//! algebraic coefficients.
//!
//! Generators may carry rational exponents (e.g. `π^(1/2)`), which is harmless
//! for positive generators: with a common denominator `D`, the monomials are
//! ordinary monomials in `g_i^(1/D)`, which are algebraically independent
//! whenever the `g_i` are.
//!
//! A formal identity here is always a true identity (soundness does not depend
//! on any conjecture).  The converse — "formally non-zero implies non-zero" —
//! holds when the generators are algebraically independent, which is what the
//! generator registry certifies (via Schanuel's conjecture).

use crate::algebraic::Alg;
use crate::gens::{self, GenId};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// A product of generators with non-zero rational exponents, sorted by id.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Monomial(pub Vec<(GenId, BigRational)>);

impl Monomial {
    pub fn one() -> Monomial {
        Monomial(vec![])
    }
    pub fn generator(g: GenId) -> Monomial {
        Monomial(vec![(g, BigRational::one())])
    }
    pub fn is_one(&self) -> bool {
        self.0.is_empty()
    }
    pub fn mul(&self, o: &Monomial) -> Monomial {
        let mut m: BTreeMap<GenId, BigRational> = self.0.iter().cloned().collect();
        for (g, e) in &o.0 {
            let v = m.entry(*g).or_insert_with(BigRational::zero);
            *v += e;
        }
        Monomial(m.into_iter().filter(|(_, e)| !e.is_zero()).collect())
    }
    pub fn pow(&self, q: &BigRational) -> Monomial {
        if q.is_zero() {
            return Monomial::one();
        }
        Monomial(self.0.iter().map(|(g, e)| (*g, e * q)).collect())
    }
    pub fn inv(&self) -> Monomial {
        self.pow(&-BigRational::one())
    }
    pub fn exponent_of(&self, g: GenId) -> BigRational {
        self.0.iter().find(|(h, _)| *h == g).map(|(_, e)| e.clone()).unwrap_or_else(BigRational::zero)
    }
}

/// A (Laurent, Puiseux-exponent) polynomial with algebraic coefficients.
/// Invariant: no zero coefficients.
#[derive(Clone, Default)]
pub struct Poly {
    pub terms: BTreeMap<Monomial, Alg>,
}

impl Poly {
    pub fn zero() -> Poly {
        Poly { terms: BTreeMap::new() }
    }
    pub fn constant(c: Alg) -> Poly {
        Poly::term(Monomial::one(), c)
    }
    pub fn term(m: Monomial, c: Alg) -> Poly {
        let mut terms = BTreeMap::new();
        if !c.is_zero() {
            terms.insert(m, c);
        }
        Poly { terms }
    }
    pub fn generator(g: GenId) -> Poly {
        Poly::term(Monomial::generator(g), Alg::one())
    }
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }
    pub fn as_constant(&self) -> Option<Alg> {
        if self.terms.is_empty() {
            return Some(Alg::zero());
        }
        if self.terms.len() == 1 {
            let (m, c) = self.terms.iter().next().unwrap();
            if m.is_one() {
                return Some(c.clone());
            }
        }
        None
    }
    pub fn single_term(&self) -> Option<(Monomial, Alg)> {
        if self.terms.len() == 1 {
            let (m, c) = self.terms.iter().next().unwrap();
            Some((m.clone(), c.clone()))
        } else {
            None
        }
    }
    fn add_term(&mut self, m: Monomial, c: Alg) {
        if c.is_zero() {
            return;
        }
        match self.terms.remove(&m) {
            None => {
                self.terms.insert(m, c);
            }
            Some(old) => {
                let s = old.add(&c);
                if !s.is_zero() {
                    self.terms.insert(m, s);
                }
            }
        }
    }
    pub fn add(&self, o: &Poly) -> Poly {
        let mut r = self.clone();
        for (m, c) in &o.terms {
            r.add_term(m.clone(), c.clone());
        }
        r
    }
    pub fn neg(&self) -> Poly {
        Poly { terms: self.terms.iter().map(|(m, c)| (m.clone(), c.neg())).collect() }
    }
    pub fn sub(&self, o: &Poly) -> Poly {
        self.add(&o.neg())
    }
    pub fn mul(&self, o: &Poly) -> Poly {
        let mut r = Poly::zero();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &o.terms {
                r.add_term(m1.mul(m2), c1.mul(c2));
            }
        }
        r
    }
    pub fn mul_term(&self, m: &Monomial, c: &Alg) -> Poly {
        if c.is_zero() {
            return Poly::zero();
        }
        Poly { terms: self.terms.iter().map(|(m1, c1)| (m1.mul(m), c1.mul(c))).collect() }
    }
    pub fn scale(&self, c: &Alg) -> Poly {
        self.mul_term(&Monomial::one(), c)
    }
    pub fn powi(&self, e: u64) -> Poly {
        let mut result = Poly::constant(Alg::one());
        let mut base = self.clone();
        let mut e = e;
        while e > 0 {
            if e & 1 == 1 {
                result = result.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        result
    }
    pub fn gens(&self) -> BTreeSet<GenId> {
        self.terms.keys().flat_map(|m| m.0.iter().map(|(g, _)| *g)).collect()
    }
    /// Formal structural equality (coefficients compared exactly).
    pub fn formally_eq(&self, o: &Poly) -> bool {
        self.sub(o).is_zero()
    }
}

/// A formal quotient `num / den`, `den` formally non-zero.
#[derive(Clone)]
pub struct Frac {
    pub num: Poly,
    pub den: Poly,
}

impl Frac {
    pub fn from_poly(p: Poly) -> Frac {
        Frac { num: p, den: Poly::constant(Alg::one()) }
    }
    pub fn constant(c: Alg) -> Frac {
        Frac::from_poly(Poly::constant(c))
    }
    pub fn int(n: i64) -> Frac {
        Frac::constant(Alg::from_int(n))
    }
    pub fn rational(r: BigRational) -> Frac {
        Frac::constant(Alg::Rat(r))
    }
    pub fn generator(g: GenId) -> Frac {
        Frac::from_poly(Poly::generator(g))
    }

    fn normalize(num: Poly, den: Poly) -> Frac {
        assert!(!den.is_zero(), "formal division by zero");
        if num.is_zero() {
            return Frac::int(0);
        }
        if let Some((m, c)) = den.single_term() {
            return Frac::from_poly(num.mul_term(&m.inv(), &c.inv()));
        }
        // num = k * den for a constant k?
        if num.terms.len() == den.terms.len() {
            let (m1, c1) = num.terms.iter().next().unwrap();
            let (m2, c2) = den.terms.iter().next().unwrap();
            if m1 == m2 && num.terms.keys().eq(den.terms.keys()) {
                let k = c1.div(c2);
                if num.formally_eq(&den.scale(&k)) {
                    return Frac::constant(k);
                }
            }
        }
        // make the leading coefficient of den equal to 1
        let (_, lc) = den.terms.iter().next_back().unwrap();
        if !lc.is_one() {
            let li = lc.inv();
            return Frac { num: num.scale(&li), den: den.scale(&li) };
        }
        Frac { num, den }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }
    pub fn as_constant(&self) -> Option<Alg> {
        if self.den.as_constant().is_some_and(|c| c.is_one()) { self.num.as_constant() } else { None }
    }
    /// The element as a Laurent polynomial, if its denominator is trivial.
    pub fn as_poly(&self) -> Option<&Poly> {
        if self.den.as_constant().is_some_and(|c| c.is_one()) { Some(&self.num) } else { None }
    }
    pub fn add(&self, o: &Frac) -> Frac {
        if self.den.formally_eq(&o.den) {
            return Frac::normalize(self.num.add(&o.num), self.den.clone());
        }
        Frac::normalize(self.num.mul(&o.den).add(&o.num.mul(&self.den)), self.den.mul(&o.den))
    }
    pub fn neg(&self) -> Frac {
        Frac { num: self.num.neg(), den: self.den.clone() }
    }
    pub fn sub(&self, o: &Frac) -> Frac {
        self.add(&o.neg())
    }
    pub fn mul(&self, o: &Frac) -> Frac {
        Frac::normalize(self.num.mul(&o.num), self.den.mul(&o.den))
    }
    /// Panics if `o` is formally zero.
    pub fn div(&self, o: &Frac) -> Frac {
        Frac::normalize(self.num.mul(&o.den), self.den.mul(&o.num))
    }
    pub fn powi(&self, e: i64) -> Frac {
        if e >= 0 {
            Frac::normalize(self.num.powi(e as u64), self.den.powi(e as u64))
        } else {
            Frac::normalize(self.den.powi((-e) as u64), self.num.powi((-e) as u64))
        }
    }
    pub fn gens(&self) -> BTreeSet<GenId> {
        let mut s = self.num.gens();
        s.extend(self.den.gens());
        s
    }
    pub fn formally_eq(&self, o: &Frac) -> bool {
        self.num.mul(&o.den).formally_eq(&o.num.mul(&self.den))
    }
    /// True if all generators are certified algebraically independent.
    pub fn is_certified(&self) -> bool {
        self.gens().iter().all(|g| gens::info(*g).certified)
    }
}

// ---------------------------------------------------------------------------
// display

fn fmt_exp(e: &BigRational) -> String {
    if e.is_one() {
        String::new()
    } else if e.is_integer() {
        format!("^{}", e.numer())
    } else {
        format!("^({}/{})", e.numer(), e.denom())
    }
}

impl fmt::Display for Monomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let parts: Vec<String> = self.0.iter().map(|(g, e)| format!("{}{}", gens::info(*g).display_atom(), fmt_exp(e))).collect();
        write!(f, "{}", parts.join("·"))
    }
}

fn alg_is_negative_display(c: &Alg) -> bool {
    match c {
        Alg::Rat(r) => r.is_negative(),
        Alg::Irr(_) => c.signum() < 0,
    }
}

impl fmt::Display for Poly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "0");
        }
        let mut first = true;
        for (m, c) in self.terms.iter().rev() {
            let neg = alg_is_negative_display(c);
            let a = if neg { c.neg() } else { c.clone() };
            if first {
                if neg {
                    write!(f, "-")?;
                }
            } else {
                write!(f, "{}", if neg { " - " } else { " + " })?;
            }
            first = false;
            let cs = match &a {
                Alg::Rat(r) if !r.is_integer() => format!("({}/{})", r.numer(), r.denom()),
                _ => format!("{a}"),
            };
            if m.is_one() {
                write!(f, "{cs}")?;
            } else if a.is_one() {
                write!(f, "{m}")?;
            } else {
                write!(f, "{cs}·{m}")?;
            }
        }
        Ok(())
    }
}

impl fmt::Display for Frac {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.as_poly().is_some() {
            write!(f, "{}", self.num)
        } else {
            let wrap = |p: &Poly| if p.terms.len() > 1 { format!("({p})") } else { format!("{p}") };
            write!(f, "{}/{}", wrap(&self.num), wrap(&self.den))
        }
    }
}

#[allow(dead_code)]
fn _unused(_: BigInt) {}
