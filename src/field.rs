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
    /// The empty product `1`.
    #[must_use]
    pub const fn one() -> Self {
        Self(vec![])
    }
    /// The monomial `g^1`.
    #[must_use]
    pub fn generator(g: GenId) -> Self {
        Self(vec![(g, BigRational::one())])
    }
    /// True if this is the empty product `1`.
    #[must_use]
    pub const fn is_one(&self) -> bool {
        self.0.is_empty()
    }
    /// Product of two monomials (exponents added, zero exponents dropped).
    #[must_use]
    pub fn mul(&self, o: &Self) -> Self {
        let mut m: BTreeMap<GenId, BigRational> = self.0.iter().cloned().collect();
        for (g, e) in &o.0 {
            let v = m.entry(*g).or_insert_with(BigRational::zero);
            *v += e;
        }
        Self(m.into_iter().filter(|(_, e)| !e.is_zero()).collect())
    }
    /// The monomial raised to the rational power `q` (exponents scaled by `q`).
    #[must_use]
    pub fn pow(&self, q: &BigRational) -> Self {
        if q.is_zero() {
            return Self::one();
        }
        Self(self.0.iter().map(|(g, e)| (*g, e * q)).collect())
    }
    /// The reciprocal monomial (all exponents negated).
    #[must_use]
    pub fn inv(&self) -> Self {
        self.pow(&-BigRational::one())
    }
    /// Drop zero exponents.
    #[must_use]
    pub fn clean(self) -> Self {
        Self(self.0.into_iter().filter(|(_, e)| !e.is_zero()).collect())
    }
    /// Lexicographic term order (compatible with multiplication).
    #[must_use]
    pub fn lex_cmp(&self, o: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        let (mut i, mut j) = (0, 0);
        let zero = BigRational::zero();
        loop {
            let a = self.0.get(i);
            let b = o.0.get(j);
            let (ea, eb) = match (a, b) {
                (None, None) => return Ordering::Equal,
                (Some((g, e)), None) => {
                    i += 1;
                    let _ = g;
                    (e, &zero)
                }
                (None, Some((_, e))) => {
                    j += 1;
                    (&zero, e)
                }
                (Some((ga, ea)), Some((gb, eb))) => match ga.cmp(gb) {
                    Ordering::Equal => {
                        i += 1;
                        j += 1;
                        (ea, eb)
                    }
                    Ordering::Less => {
                        i += 1;
                        (ea, &zero)
                    }
                    Ordering::Greater => {
                        j += 1;
                        (&zero, eb)
                    }
                },
            };
            let c = ea.cmp(eb);
            if c != Ordering::Equal {
                return c;
            }
        }
    }
    /// The exponent of generator `g` (zero if `g` does not occur).
    #[must_use]
    pub fn exponent_of(&self, g: GenId) -> BigRational {
        self.0.iter().find(|(h, _)| *h == g).map_or_else(BigRational::zero, |(_, e)| e.clone())
    }
}

/// A (Laurent, Puiseux-exponent) polynomial with algebraic coefficients.
/// Invariant: no zero coefficients.
#[derive(Clone, Default)]
pub struct Poly {
    /// The non-zero coefficient of each monomial.
    pub terms: BTreeMap<Monomial, Alg>,
}

impl Poly {
    /// The zero polynomial.
    #[must_use]
    pub const fn zero() -> Self {
        Self { terms: BTreeMap::new() }
    }
    /// The constant polynomial `c`.
    #[must_use]
    pub fn constant(c: Alg) -> Self {
        Self::term(Monomial::one(), c)
    }
    /// The single term `c·m` (the zero polynomial if `c` is zero).
    #[must_use]
    pub fn term(m: Monomial, c: Alg) -> Self {
        let mut terms = BTreeMap::new();
        if !c.is_zero() {
            terms.insert(m, c);
        }
        Self { terms }
    }
    /// The polynomial `g`.
    #[must_use]
    pub fn generator(g: GenId) -> Self {
        Self::term(Monomial::generator(g), Alg::one())
    }
    /// True if this is the zero polynomial.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }
    /// The value of a constant polynomial (`Some(0)` for zero), else `None`.
    #[must_use]
    pub fn as_constant(&self) -> Option<Alg> {
        if self.terms.is_empty() {
            return Some(Alg::zero());
        }
        if self.terms.len() == 1
            && let Some((m, c)) = self.terms.iter().next()
            && m.is_one()
        {
            return Some(c.clone());
        }
        None
    }
    /// The monomial and coefficient of a polynomial with exactly one term.
    #[must_use]
    pub fn single_term(&self) -> Option<(Monomial, Alg)> {
        if self.terms.len() == 1 { self.terms.iter().next().map(|(m, c)| (m.clone(), c.clone())) } else { None }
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
    /// Sum of two polynomials.
    #[must_use]
    pub fn add(&self, o: &Self) -> Self {
        let mut r = self.clone();
        for (m, c) in &o.terms {
            r.add_term(m.clone(), c.clone());
        }
        r
    }
    /// Negation.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self { terms: self.terms.iter().map(|(m, c)| (m.clone(), c.neg())).collect() }
    }
    /// Difference `self - o`.
    #[must_use]
    pub fn sub(&self, o: &Self) -> Self {
        self.add(&o.neg())
    }
    /// Product of two polynomials.
    #[must_use]
    pub fn mul(&self, o: &Self) -> Self {
        let mut r = Self::zero();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &o.terms {
                r.add_term(m1.mul(m2), c1.mul(c2));
            }
        }
        r
    }
    /// Product with the single term `c·m`.
    #[must_use]
    pub fn mul_term(&self, m: &Monomial, c: &Alg) -> Self {
        if c.is_zero() {
            return Self::zero();
        }
        Self { terms: self.terms.iter().map(|(m1, c1)| (m1.mul(m), c1.mul(c))).collect() }
    }
    /// Product with the constant `c`.
    #[must_use]
    pub fn scale(&self, c: &Alg) -> Self {
        self.mul_term(&Monomial::one(), c)
    }
    /// `self^e` by repeated squaring (`self^0 = 1`).
    #[must_use]
    pub fn powi(&self, e: u64) -> Self {
        let mut result = Self::constant(Alg::one());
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
    /// The leading term in lexicographic order.
    ///
    /// # Panics
    ///
    /// Panics if the polynomial is zero.
    #[must_use]
    pub fn lex_leading_term(&self) -> (Monomial, Alg) {
        let (m, c) = self.terms.iter().max_by(|a, b| a.0.lex_cmp(b.0)).expect("nonzero");
        (m.clone(), c.clone())
    }
    /// The set of generators occurring in some term.
    #[must_use]
    pub fn gens(&self) -> BTreeSet<GenId> {
        self.terms.keys().flat_map(|m| m.0.iter().map(|(g, _)| *g)).collect()
    }
    /// Formal structural equality (coefficients compared exactly).
    #[must_use]
    pub fn formally_eq(&self, o: &Self) -> bool {
        // coefficients are never zero, so the monomial sets must agree
        self.terms.len() == o.terms.len()
            && self.terms.keys().eq(o.terms.keys())
            && self.terms.values().zip(o.terms.values()).all(|(a, b)| a.eq_exact(b))
    }
}

/// Exact `n`-th root of a polynomial, if it is a perfect `n`-th power.
///
/// The root must have real coefficients (even roots need a positive leading
/// coefficient), and generators that are not known positive must keep integer
/// exponents.
#[must_use]
pub fn poly_nth_root(s: &Poly, n: u32) -> Option<Poly> {
    if s.is_zero() {
        return Some(Poly::zero());
    }
    if n == 1 {
        return Some(s.clone());
    }
    let nq = BigRational::from_integer(BigInt::from(n));
    let q = BigRational::new(BigInt::one(), BigInt::from(n));
    let (lm, lc) = s.lex_leading_term();
    let tc = lc.nth_root(n)?;
    let tm = lm.pow(&q);
    // exponent bounds (Newton polytope of the root is that of s scaled by 1/n)
    let mut lo: BTreeMap<GenId, BigRational> = BTreeMap::new();
    let mut hi: BTreeMap<GenId, BigRational> = BTreeMap::new();
    let all_gens = s.gens();
    for m in s.terms.keys() {
        for g in &all_gens {
            let e = m.exponent_of(*g) / &nq;
            let l = lo.entry(*g).or_insert_with(|| e.clone());
            if e < *l {
                *l = e.clone();
            }
            let h = hi.entry(*g).or_insert_with(|| e.clone());
            if e > *h {
                *h = e;
            }
        }
    }
    let denom = tc.powi(i64::from(n) - 1).mul(&Alg::Rat(nq));
    let tm_pow = tm.pow(&(BigRational::from_integer(BigInt::from(i64::from(n) - 1))));
    let mut t = Poly::term(tm.clone(), tc);
    let mut last = tm;
    for _ in 0..(4 * s.terms.len() + 16) {
        let r = s.sub(&t.powi(u64::from(n)));
        if r.is_zero() {
            // rational exponents are only allowed on positive generators
            let ok = t.terms.keys().all(|m| m.0.iter().all(|(g, e)| e.is_integer() || gens::info(*g).positive));
            return if ok { Some(t) } else { None };
        }
        let (rm, rc) = r.lex_leading_term();
        let m_new = rm.mul(&tm_pow.inv());
        if m_new.lex_cmp(&last) != std::cmp::Ordering::Less {
            return None;
        }
        for g in m_new.0.iter().map(|(g, _)| g) {
            if !all_gens.contains(g) {
                return None;
            }
        }
        for g in &all_gens {
            let e = m_new.exponent_of(*g);
            if e < lo[g] || e > hi[g] {
                return None;
            }
        }
        let c_new = rc.div(&denom);
        t = t.add(&Poly::term(m_new.clone(), c_new));
        last = m_new;
    }
    None
}

/// A formal quotient `num / den`, `den` formally non-zero.
#[derive(Clone)]
pub struct Frac {
    /// Numerator.
    pub num: Poly,
    /// Denominator (formally non-zero).
    pub den: Poly,
}

impl Frac {
    /// The fraction `p / 1`.
    #[must_use]
    pub fn from_poly(p: Poly) -> Self {
        Self { num: p, den: Poly::constant(Alg::one()) }
    }
    /// The constant `c`.
    #[must_use]
    pub fn constant(c: Alg) -> Self {
        Self::from_poly(Poly::constant(c))
    }
    /// The integer constant `n`.
    #[must_use]
    pub fn int(n: i64) -> Self {
        Self::constant(Alg::from_int(n))
    }
    /// The rational constant `r`.
    #[must_use]
    pub fn rational(r: BigRational) -> Self {
        Self::constant(Alg::Rat(r))
    }
    /// The generator `g`.
    #[must_use]
    pub fn generator(g: GenId) -> Self {
        Self::from_poly(Poly::generator(g))
    }

    fn normalize(num: Poly, den: Poly) -> Self {
        assert!(!den.is_zero(), "formal division by zero");
        if num.is_zero() {
            return Self::int(0);
        }
        if let Some((m, c)) = den.single_term() {
            return Self::from_poly(num.mul_term(&m.inv(), &c.inv()));
        }
        // num = k * den for a constant k?
        if num.terms.len() == den.terms.len() && num.terms.keys().eq(den.terms.keys()) {
            // pick the cheapest coefficient pair to compute the ratio
            let m = den.terms.iter().min_by_key(|(m, c)| (c.degree(), num.terms[*m].degree())).unwrap().0;
            let (c1, c2) = (&num.terms[m], &den.terms[m]);
            let k = c1.div(c2);
            if num.formally_eq(&den.scale(&k)) {
                return Self::constant(k);
            }
        }
        // make the leading coefficient of den equal to 1
        let (_, lc) = den.terms.iter().next_back().unwrap();
        if !lc.is_one() {
            let li = lc.inv();
            return Self { num: num.scale(&li), den: den.scale(&li) };
        }
        Self { num, den }
    }

    /// Number of terms of numerator and denominator (a cost measure).
    #[must_use]
    pub fn size(&self) -> usize {
        self.num.terms.len() + self.den.terms.len()
    }
    /// True if the fraction is formally zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }
    /// The value of a constant fraction (with trivial denominator), else `None`.
    #[must_use]
    pub fn as_constant(&self) -> Option<Alg> {
        if self.den.as_constant().is_some_and(|c| c.is_one()) { self.num.as_constant() } else { None }
    }
    /// The element as a Laurent polynomial, if its denominator is trivial.
    #[must_use]
    pub fn as_poly(&self) -> Option<&Poly> {
        if self.den.as_constant().is_some_and(|c| c.is_one()) { Some(&self.num) } else { None }
    }
    /// Sum of two fractions.
    #[must_use]
    pub fn add(&self, o: &Self) -> Self {
        if self.den.formally_eq(&o.den) {
            return Self::normalize(self.num.add(&o.num), self.den.clone());
        }
        Self::normalize(self.num.mul(&o.den).add(&o.num.mul(&self.den)), self.den.mul(&o.den))
    }
    /// Negation.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self { num: self.num.neg(), den: self.den.clone() }
    }
    /// Difference `self - o`.
    #[must_use]
    pub fn sub(&self, o: &Self) -> Self {
        self.add(&o.neg())
    }
    /// Product of two fractions.
    #[must_use]
    pub fn mul(&self, o: &Self) -> Self {
        Self::normalize(self.num.mul(&o.num), self.den.mul(&o.den))
    }
    /// Quotient `self / o`.
    ///
    /// # Panics
    ///
    /// Panics if `o` is formally zero.
    #[must_use]
    pub fn div(&self, o: &Self) -> Self {
        Self::normalize(self.num.mul(&o.den), self.den.mul(&o.num))
    }
    /// `self^e` for an integer `e` (`self^0 = 1`).
    ///
    /// # Panics
    ///
    /// Panics if `e < 0` and `self` is formally zero.
    #[must_use]
    pub fn powi(&self, e: i64) -> Self {
        let k = e.unsigned_abs();
        if e >= 0 {
            Self::normalize(self.num.powi(k), self.den.powi(k))
        } else {
            Self::normalize(self.den.powi(k), self.num.powi(k))
        }
    }
    /// The set of generators occurring in the numerator or denominator.
    #[must_use]
    pub fn gens(&self) -> BTreeSet<GenId> {
        let mut s = self.num.gens();
        s.extend(self.den.gens());
        s
    }
    /// Formal equality (cross-multiplied; coefficients compared exactly).
    #[must_use]
    pub fn formally_eq(&self, o: &Self) -> bool {
        if self.den.formally_eq(&o.den) {
            return self.num.formally_eq(&o.num);
        }
        self.num.mul(&o.den).formally_eq(&o.num.mul(&self.den))
    }
    /// True if all generators are certified algebraically independent.
    #[must_use]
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
        let parts: Vec<String> =
            self.0.iter().map(|(g, e)| format!("{}{}", gens::info(*g).display_atom(), fmt_exp(e))).collect();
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
