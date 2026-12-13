# mathprecision

Exact real arithmetic for Rust: numbers are kept as exact symbolic values
plus a lazily refined approximation. You can always ask for more digits, and
**comparison, equality, printing and rounding to `f64` are exact**.

```rust
use mathprecision::Real;

let r = |n: i64| Real::from(n);

// 0.1 + 0.2 really is 0.3
let x = Real::rational(1, 10) + Real::rational(2, 10);
assert_eq!(x, Real::rational(3, 10));
assert_eq!(x.to_f64(), 0.3);

// Ramanujan's constant e^(π√163) is not an integer, and we can prove it
let ram = (Real::pi() * r(163).sqrt().unwrap()).exp();
assert_eq!(ram.floor().to_string(), "262537412640768743");
assert_eq!(ram.to_decimal(15), "262537412640768743.999999999999250");

// identities are decided exactly, not checked with a tolerance
let s1 = r(1).sin();
let c1 = r(1).cos();
assert_eq!(&s1 * &s1 + &c1 * &c1, Real::one());
let machin = r(4) * Real::rational(1, 5).atan() - Real::rational(1, 239).atan();
assert_eq!(machin * r(4), Real::pi());
assert_eq!((r(5) + r(2) * r(6).sqrt().unwrap()).sqrt().unwrap(),
           r(2).sqrt().unwrap() + r(3).sqrt().unwrap());
assert!(Real::e().pow(&Real::pi()).unwrap() > Real::pi().pow(&Real::e()).unwrap());

// correctly rounded output
assert_eq!(format!("{:.20}", Real::pi()), "3.14159265358979323846");
assert_eq!(r(10).powi(22).unwrap().sin().to_f64(), -0.8522008497671888);
```

## The guarantee, stated carefully

Every answer the library gives is **correct, unconditionally**. Equality is
only reported when it holds formally, and an inequality is only reported once
a rigorous interval approximation has separated the two sides.

What depends on **Schanuel's conjecture** is *termination*: the guarantee
that, for the values the library classes as *certified*, it always gives an
answer. Schanuel's conjecture is a long-standing open problem in
transcendental number theory. A proof has been reported (this project was
prompted by that report), but the library does not rely on it being correct.
If the conjecture were false, the library would at worst loop forever on some
comparison. It would never give a wrong answer.

For values outside the certified class (see below), comparisons and
roundings that cannot be settled within `uncertified_limit()` bits of
precision (default 2048) return `Err(Error::Undecidable)` instead of looping.
Nothing ever guesses:
- `==`, `<`, `sort()`, `to_f64` and `is_zero` panic in that case;
- `try_eq`, `try_cmp`, `try_to_f64`, `try_is_zero` and the other `try_*`
  methods return the error;
- `Display` marks an approximation with a leading `~`.

### Lazy evaluation

Arithmetic only builds a rigorous approximation; the exact symbolic form is
computed the first time an exact answer needs it. Comparisons and rounding
first refine the approximation, which settles almost everything (sums of
dozens of square roots, trig sums, sorting hundreds of mixed values) in
milliseconds. Symbolic work is needed only when two values are equal or
extremely close. Very deep expression trees are evaluated on a big-stack
thread, so long loops cannot overflow the stack.

## What is exact

A `Real` is an element of the field

```text
Q̄_R(g_1, …, g_N)
```

that is, rational functions in *generators* `g_i` whose coefficients are real
algebraic numbers, together with a cached constructive-real approximation.

- **Real algebraic numbers.** Each one is stored as a squarefree integer
  polynomial plus an isolating approximation. Sums and products use
  resultants. Minimal polynomials come from integral LLL with modular-factoring
  degree pruning, and each candidate factor is checked exactly with gcds and
  Sturm sequences. Quadratic irrationals have closed-form fast paths. Any root
  of any integer polynomial is available (`Real::roots_of`).
- **Transcendental generators.** These are `π`, `log p` for primes `p`,
  `exp(key)` for each independent exponent coordinate, `log` of generators,
  and `tan(θ/2n)` for each independent trigonometric angle. Arguments of
  Gaussian primes, `arg(c + di)`, are used to evaluate `atan` of rationals.
- **Rewrite rules** keep the representation canonical enough that
  `exp(log x) = x`, `log(exp x) = x`, `exp(a)·exp(-a) = 1`, `(√x)² = x`, the
  trigonometric addition formulas, and Machin-type identities all hold
  formally.

### Why comparisons terminate (under Schanuel)

Each certified generator `g` has a *witness* `x_g`: both `x_g` and `exp(x_g)`
lie in the field. For example, `π` has witness `iπ` (`e^{iπ} = -1`), `log p`
has witness `log p`, `exp(R)` has witness `R`, and `tan(θ/2n)` has witness
`iθ/n`. Schanuel's conjecture then implies that the generators are
algebraically independent over `Q̄` exactly when their witnesses are linearly
independent over `Q`. The registry in `src/gens.rs` maintains that linear
independence by construction: there is one generator per `Q`-independent
coordinate key, and dependent combinations are rewritten into existing
generators.

So a value whose numerator is formally nonzero over certified generators is
truly nonzero. Refining its approximation must eventually determine its sign.
Formal zero is detected exactly.

### Uncertified values

Some values stay sound but are not covered by the termination argument, for
example `log(1 + π)`, `exp` of a non-polynomial, `√(1 + π)`, or `sin` of
arguments too complicated for the angle machinery. These values are
**uncertified**: arithmetic with them is still exact, and simple identities
such as `exp(log(1 + π)) = 1 + π` still hold formally. A comparison that does
not reduce to formal zero, though, is attempted only up to the precision limit.
`Real::is_certified()` tells you which kind you have.

## API overview

| Area            | Functions |
|-----------------|-----------|
| construction    | `Real::from(i64 / BigInt / BigRational)`, `rational`, `pi`, `e`, `from_f64` (exact), `roots_of`, `roots_of_poly`, `str::parse` (`"1.25e-3"`, `"22/7"`) |
| arithmetic      | `+ - * /` and `+= -= *= /=` on owned values and references (also with `i64`), `checked_div`, `recip`, `powi`, `pow_rational`, `pow`, `nth_root`, `sqrt`, `cbrt`, `abs`, `Sum`, `Product` |
| transcendental  | `exp`, `exp2`, `exp_m1`, `ln`, `ln_1p`, `log`, `log2`, `log10`, `sin`, `cos`, `sin_cos`, `tan`, `atan`, `atan2`, `asin`, `acos`, `hypot`, `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `to_radians`, `to_degrees`, `tau` |
| comparison      | `Eq`/`Ord` (`==`, `<`, `sort()`, `BTreeMap` keys), `try_eq`, `try_cmp`, `try_signum`, `signum`, `is_zero`/`try_is_zero`, `max`, `min` |
| rounding to integers | `floor`, `ceil`, `trunc`, `round` (ties away from zero), `try_round_half_even`, `fract`, and `try_*` forms |
| inspection      | `is_rational`, `to_rational`, `is_algebraic`, `algebraic_polynomial`, `is_certified`, `symbolic`, `approx(bits)` |
| output          | `to_f64`/`try_to_f64`, `to_f32`/`try_to_f32` (correctly rounded, ties to even), `Display` (`{}`, `{:.N}`, width/fill/`+`/`0` flags; exact for terminating decimals built from rationals by `+ - * /` and integer powers), `LowerExp` (`{:e}`, `{:.Ne}`), `to_decimal(n)`, `to_scientific(n)`, `Debug` (symbolic form with approximation) |

Errors are `Error::{DivisionByZero, Domain, Undecidable, Parse}`.

## Limitations

- Performance is that of exact symbolic computation. Simple expressions take
  microseconds to milliseconds, but deeply nested expressions with many
  independent transcendental generators can take much longer, because
  resultants and polynomial degrees grow.
- Rational functions are not reduced by a multivariate gcd, so common factors
  are cancelled only when they are monomials or constants.
- Exponents and angles are split into coordinates only when their algebraic
  coefficients are rational or quadratic irrationals. Anything else becomes an
  uncertified generator.
- Multiple-angle expansions are capped, so `sin(q·θ)` needs a small
  denominator for `q`. Beyond the cap the value becomes uncertified.
- `exp` of arguments above about `10^15` cannot be approximated: the value
  has more than `10^15` bits. Such values (`Real::is_huge`) are still
  compared, rounded and printed exactly when the symbolic form decides the
  answer, so `exp(1e16) - exp(1e16)` is exactly 0. Otherwise those
  operations return `Undecidable`, and `Display` prints `<exp overflow>`.
  Very negative arguments are fine, since the value is then known to be tiny.
- Decimal exponents in parsed strings (written exponent minus the number of
  fractional digits) are limited to `±10^6`, and `powi`
  exponents to `2^24`. Beyond that the call returns an error instead of
  exhausting memory.
- The generator registry is process-global. Whether a trigonometric value is
  certified can depend on which angle subdivisions were created earlier in
  the process.
- There is no `Hash`: no canonical form is cheap enough to hash consistently
  with exact equality.

## Layout

| File | Contents |
|------|----------|
| `src/cr.rs` | constructive reals: lazily refined dyadic approximations |
| `src/poly.rs` | integer polynomials, Sturm sequences, resultants, root isolation |
| `src/algebraic.rs` | real algebraic numbers |
| `src/lll.rs`, `src/modfactor.rs` | minimal-polynomial reduction |
| `src/field.rs` | Laurent/Puiseux monomials, polynomials, fractions over `Q̄_R` |
| `src/gens.rs` | the generator registry: exp/log/trig rewriting and certification |
| `src/float.rs` | exact rounding to `f64` and decimal strings |
| `src/real.rs` | the public `Real` type |

## Verification

See [`verification/README.md`](verification/README.md):
- **Kani model checking:** the IEEE rounding kernel is proved to agree bit
  for bit with hardware rounding on every input.
- **proptest suites:** properties are checked against independent exact
  oracles.
- **mpmath differential testing.**
- **Static checks:** pedantic, nursery and cargo Clippy lints with
  `-D warnings`, `forbid(unsafe_code)`, and CI.

## Testing

`cargo test --release` runs:
- unit tests;
- exact-identity tests;
- trigonometry tests;
- scaling and regression tests;
- randomized fuzz tests;
- the proptest suite (`tests/prop.rs`).

Laws are checked *exactly*.
`examples/verify_dump.rs` prints 74 values to 120 digits for comparison
against an independent arbitrary-precision library. All of them have been
checked to agree, both the 120-digit decimals and the correctly rounded
`f64`s. `examples/fz.rs` is a configurable fuzz driver
(`cargo run --release --example fz -- <seed> <count> <depth>`).
