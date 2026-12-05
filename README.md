# Logarithmic Rigidity and Algebraic Limit Cycles of Non-Dicritical Foliations

Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `comparator` `v4.35.0`) ground-up, **zero-custom-axiom** formalization of Prince Anand (November 2026), *Logarithmic Rigidity and Algebraic Limit Cycles of Non-Dicritical Foliations*.

## Architecture & Scope

The repository is a single unconditional Mathlib-only library (`LogarithmicRigidity`) with **0 custom axioms** (strictly `[propext, Classical.choice, Quot.sound]`), **0 `sorry`** in proof modules, **0 `opaque` geometric interfaces**, and **0 hypothesis bundles**.

All 5 headline results are locked over concrete Mathlib objects (`MvPolynomial`, `MvPowerSeries`, `PlanarPolyVF`, genuine ODE periodic orbits and limit cycles) in `comparator/ChallengeDefs.lean` and `comparator/Challenge.lean`, and exported unconditionally in `LogarithmicRigidity/HeadlineTheorems.lean`:

1. **Lemma 2.1** (`lemma_2_1_nondicritical_germ`): Formal separatrix finiteness for non-degenerate local foliation germs on `(ℂ², 0)` with `det J ≠ 0` and `τ = (tr J)² / det J ∉ [4, ∞)`.
2. **Theorem 1.1** (`theorem_1_1_logarithmic_rigidity`): Logarithmic rigidity (`ω / F = ∑ λ_i dF_i / F_i`, `λ_i ∈ ℂ*`, `∑ λ_i deg F_i = 0`) and `k ≥ 3` for reduced non-dicritical invariant curves of degree `m + 2`.
3. **Theorem 1.2** (`theorem_1_2_standard_bound_and_sharpness`): Standard (`r ≡ 0`) algebraic limit cycle upper bound `≤ H_nodal(m)` and sharpness `= H_nodal(m)` for every `m ≥ 1` (via Carnicer's bound, real logarithmic first-integral obstruction, Harnack's maximal real curves for odd and even degrees, and Christopher's construction).
4. **Theorem 1.3** (`theorem_1_3_degree_m_plus_one`): (1) Nonexistence of smooth irreducible non-dicritical invariant curves of degree `m + 1` (and irreducible conics for `m = 1`), and (2) existence of real saturated degree-`m` foliations admitting an irreducible real non-dicritical invariant curve of degree `m + 1` for every `m ≥ 2`.
5. **Theorem 1.4** (`theorem_1_4_r_nonzero_bounds_and_counterexample`): (1) Upper bound `≤ rNonZeroBound m` for `r ≢ 0` systems of form (1.3), and (2) the explicit integer-coefficient degree-3 system `counterexampleVF` inducing a saturated non-dicritical foliation with two distinct hyperbolic repelling algebraic limit cycles lying on the irreducible 2-nodal quartic `quarticFMv`, exceeding `H_nodal(3) = 1`.

## Build & Verification

```bash
bash scripts/verify.sh
```

Or step by step:

```bash
lake exe cache get
lake build LogarithmicRigidity Solution
lake env lean LogarithmicRigidity/AuditAxioms.lean
lake comparator --paranoid
```
