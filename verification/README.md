# Verification

What is checked, how, and what each check does *not* cover.

## 1. Model checking (Kani): IEEE-754 rounding kernel

All rounding to `f64`/`f32` funnels through one function on machine
integers, `float::round_pack(neg, m, e, sticky, fmt)`. It returns the
correctly rounded (nearest, ties to even) bit pattern of `±(m + δ)·2^e`, with
`δ = 0` when `sticky` is false and `0 < δ < 1` otherwise.

`src/float.rs` (`mod proofs`) contains two [Kani](https://model-checking.github.io/kani/)
harnesses, one for binary64 and one for binary32. For **every** `m: u64`,
both signs, both values of `sticky`, and every exponent `e` in a range wider
than the format's (binary64: `[-1200, 1100]`), each harness proves bit-exact
agreement with an independent oracle. The oracle is the hardware's or compiler
builtin's own correctly rounded `u128 → float` conversion followed by exact
power-of-two scaling, plus integer half-even rounding in the subnormal range.
The coverage includes subnormals, the subnormal/normal boundary, carries into
the exponent, overflow to infinity, and signed zeros.

```sh
cargo install --locked kani-verifier && cargo kani setup
cargo kani
```

Result: `2 successfully verified harnesses, 0 failures`.

**Not covered by the proof:** the big-integer reduction in
`float::rational_to_bits`. It computes `m` (two guard bits below the result's
quantum) and the sticky bit by one exact `BigInt` division. That code is
checked by the property tests below.

## 2. Property-based tests with independent exact oracles (`tests/prop.rs`)

[proptest](https://docs.rs/proptest), with shrinking. Each oracle is written
independently of the library's code:

| Property | Oracle |
|----------|--------|
| `to_f64`/`to_f32` of rationals (small, 256-bit, huge/tiny dyadics, exact f64 midpoints ± 2^-k) | binary search over bit patterns with exact `BigRational` comparisons, explicit ties-to-even |
| `to_f64` of `q + c·2^-k` (c ∈ {π, e, ln 2, sin 1}, k up to 1200: arbitrarily close to a midpoint) | the same oracle on a 2400+ bit enclosure |
| `f64` round trip | bit equality |
| decimal printing, exact ties | exact rational scaling with half-even rounding |
| rational arithmetic and ordering | `num-rational` |
| `p/q` vs `√n` | the sign of `p² − n·q²` |
| `approx(bits)` error bound | exact difference for rationals; consistency across precisions for transcendentals |
| algebraic, exp/log and trig laws | exact equality is required (`Ok(true)`) for certified inputs; for arbitrary inputs, the property is that the answer is never `Ok(false)` |
| ordering | antisymmetry, transitivity, monotonicity of `to_f64` |

## 3. Differential testing against mpmath

`examples/verify_dump.rs` prints 74 values to 120 digits, together with
their `f64` values. A Python/mpmath script checked these and found 0
mismatches. An independent review also ran about 1,900 random expressions,
about 550 of them within 2^-400 of a rounding boundary; all of `to_f64`,
`to_f32`, `{:.30}` and `to_scientific` matched mpmath.

## 4. Static checks

- `clippy::pedantic`, `clippy::nursery`, `clippy::cargo` and `missing_docs`,
  with `-D warnings`.
- `unsafe_code = "forbid"`.
- `cargo fmt --check`.

Each lint exception is a local `#[allow]` with a `reason:` comment proving
the value is in range. The one crate-wide exception is
`many_single_char_names`, kept because the code follows mathematical notation.

## 5. Regression tests for soundness bugs

`tests/trig.rs::stale_angle_generators_are_not_certified` checks a value
that is truly zero. With the soundness bug, this value was certified and
formally nonzero, so the test hung or divided by it. `tests/scale.rs` holds
workloads that used to hang or overflow the stack.

## 6. "Guess numerically, prove exactly"

Several decisions start from a numeric guess: LLL proposes an expansion of
an algebraic coefficient over radicals, a multiplicative relation between
algebraic logarithms, or an integer relation between angles. **No guess is
ever used unverified.** Each candidate is checked exactly before use: equality
of algebraic numbers with exact `Alg` arithmetic, `c^n = Π a_j^(m_j)` exactly,
and `sin y = x·cos y` formally plus a branch check. A bad guess can only cost
a missed simplification, never a wrong answer. `tests/critique.rs` covers
these paths. Its tests run in parallel against the shared generator
registry, which exercises the re-check-under-lock logic: a relation search
is redone if another thread registered a related generator meanwhile.

## 7. Bounded cost

Randomized stress runs (40 seeds × 40 random rational angle pairs, checking
`sin² + cos² = 1`, the addition law and `cos(x + π) = −cos x`) found
workloads taking minutes. Two causes were fixed:

- Angle-scale refinements compounded across history: each refinement
  rewrote older values as polynomials of degree `m·f`. Refinements are now
  only allowed while every existing value stays within the multiple cap.
- Dense multivariate products: a field operation whose operands' term
  counts multiply past 250 000 (for sums and differences of polynomials:
  add up past it) now yields an uncertified generator carrying the exact
  numeric value.

After both fixes the worst seed took 1.9 s.

## What is *not* formally verified

These are tested, not proved:

- The decision procedure itself, that is, the symbolic algebra and the
  Schanuel-based certification.
- The constructive-real error analysis. It was reviewed by hand and checked
  empirically (2,268 `appr` calls against 9000-bit mpmath, with 0 bound
  violations).

Termination of comparisons for certified values relies on Schanuel's
conjecture. Correctness of every answer does not.
