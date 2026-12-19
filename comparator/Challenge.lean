/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Locked Main Challenge Statements (Ground-Up Zero-Axiom Target)

This module locks the **exact, faithful** mathematical statements of the two main
theorems of Prince Anand, *Logarithmic Rigidity and Algebraic Limit Cycles of
Non-Dicritical Foliations*, resolving both open problems of Zhang (2011) directly over
concrete Lean 4 / Mathlib objects (`MvPolynomial`, `MvPowerSeries`, `PlanarPolyVF`,
genuine ODE periodic orbits and limit cycles) with zero `opaque` interfaces, zero
hypothesis bundles, and zero custom axioms:

1. `logarithmic_rigidity_and_invariant_curves` (Theorems 1.1 and 1.3):
   Logarithmic rigidity and `k ≥ 3` for reduced non-dicritical invariant curves of
   degree `m + 2`, together with smooth nonexistence and real singular existence at
   degree `m + 1`.
2. `algebraic_limit_cycles_nondicritical_foliations` (Theorems 1.2 and 1.4):
   Sharp `H_nodal(m)` algebraic limit cycle bound in the standard case `r ≡ 0`,
   together with sharpened `rNonZeroBound(m)` bounds for `r ≢ 0` and the degree-3
   2-nodal quartic counterexample exceeding `H_nodal(3) = 1`.

Only this file contains intentional `sorry` stubs for `lake comparator`.
-/

namespace LogarithmicRigidity

/-- **Main Theorem 1 (Theorems 1.1 and 1.3 — Non-Dicritical Invariant Algebraic Curves)**:
For every integer `m ≥ 1`:
1. (**Theorem 1.1**, degree `m + 2`): Every saturated holomorphic singular foliation `ℱ` of
   degree `m` on `ℂℙ²` admitting a reduced non-dicritical `ℱ`-invariant algebraic curve
   `S = {F = 0}` of degree `m + 2` with irreducible factorization `F = F_1 ··· F_k` in
   `ℂ[X, Y, Z]` is logarithmic (`ω / F = ∑ λ_i dF_i / F_i` with `λ_i ∈ ℂ*`,
   `∑ λ_i deg F_i = 0`) and satisfies `k ≥ 3`.
2. (**Theorem 1.3(1)**, degree `m + 1` nonexistence): No saturated degree-`m` foliation on
   `ℂℙ²` admits a smooth irreducible non-dicritical invariant algebraic curve of degree
   `m + 1` (and for `m = 1`, no irreducible non-dicritical invariant conic).
3. (**Theorem 1.3(2)**, degree `m + 1` existence): For every `m ≥ 2`, there exists a real
   saturated degree-`m` foliation on `ℂℙ²` admitting a real irreducible non-dicritical
   invariant algebraic curve of degree `m + 1`. -/
theorem logarithmic_rigidity_and_invariant_curves {m : ℕ} (hm : 1 ≤ m) :
    (∀ (ω : HomogOneForm m), ω.IsSaturated →
      ∀ (F : MvPolynomial (Fin 3) ℂ), F.IsHomogeneous (m + 2) →
      ω.IsNonDicriticalCurve F →
      ∀ (k : ℕ) (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ),
        (∀ i, Irreducible (F_i i)) →
        (∀ i, (F_i i).IsHomogeneous (d_i i)) →
        (∀ i, 0 < d_i i) →
        F = ∏ i : Fin k, F_i i →
        ω.IsLogarithmic k F_i d_i ∧ 3 ≤ k) ∧
    (∀ (ω : HomogOneForm m) (F : MvPolynomial (Fin 3) ℂ),
      ω.IsSaturated → F.IsHomogeneous (m + 1) → Irreducible F →
      (m = 1 ∨ IsSmoothProjectiveCurve F) →
      ¬ ω.IsNonDicriticalCurve F) ∧
    (2 ≤ m →
      ∃ (ω : HomogOneForm m) (F : MvPolynomial (Fin 3) ℂ),
        ω.IsSaturated ∧ ω.IsReal ∧ (∀ e, (F.coeff e).im = 0) ∧
        F.IsHomogeneous (m + 1) ∧ Irreducible F ∧ ω.IsNonDicriticalCurve F) := by
  sorry

/-- **Main Theorem 2 (Theorems 1.2 and 1.4 — Algebraic Limit Cycles of Non-Dicritical Foliations)**:
1. (**Theorem 1.2**, standard case `r ≡ 0`): For every `m ≥ 1`, every standard real planar
   polynomial vector field `𝒳` of affine degree `m` whose saturated projective foliation `ℱ`
   on `ℂℙ²` has only non-dicritical invariant algebraic curves admits at most `H_nodal(m)`
   algebraic limit cycles, and this bound is sharp for every `m ≥ 1`.
2. (**Theorem 1.4(1)**, case `r ≢ 0` upper bounds): For every `m ≥ 1`, every real planar
   polynomial vector field `𝒳` of foliation degree `m` of the form (1.3) with `r ≢ 0` whose
   invariant algebraic curves in `ℂℙ²` are all non-dicritical admits at most `rNonZeroBound m`
   algebraic limit cycles.
3. (**Theorem 1.4(2)**, degree-3 counterexample): For `m = 3`, the explicit integer-coefficient
   system `counterexampleVF` (6.2) induces a saturated degree-3 foliation with no dicritical
   singularities anywhere in `ℂℙ²` and admits two distinct hyperbolic repelling algebraic limit
   cycles lying on the irreducible 2-nodal quartic `quarticFMv` (6.1), strictly exceeding
   `H_nodal(3) = 1`. -/
theorem algebraic_limit_cycles_nondicritical_foliations :
    (∀ {m : ℕ}, 1 ≤ m →
      (∀ (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m'),
        X.IsStandardDeg m → m' ≤ m → X.InducesSaturatedFoliation m m' ω →
        (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
          ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) →
        X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard ≤ Hnodal m) ∧
      (∃ (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m'),
        X.IsStandardDeg m ∧ m' ≤ m ∧ X.InducesSaturatedFoliation m m' ω ∧
        (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
          ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) ∧
        X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard = Hnodal m)) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ (X : PlanarPolyVF) (ω : HomogOneForm m),
      X.IsForm13Nonzero m → X.InducesSaturatedFoliation m m ω →
      (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
        ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) →
      X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard ≤ rNonZeroBound m) ∧
    (∃ (ω : HomogOneForm 3),
      counterexampleVF.IsForm13Nonzero 3 ∧
      counterexampleVF.InducesSaturatedFoliation 3 3 ω ∧
      (∀ p : Fin 3 → ℂ, ω.IsSingularAt p → ω.IsNonDicriticalAt p) ∧
      Irreducible (homogenizeC 4 quarticFMv) ∧
      ∃ (T₁ T₂ : ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
        counterexampleVF.IsHyperbolicRepellingAlgebraicLimitCycle T₁ γ₁ ∧
        counterexampleVF.IsHyperbolicRepellingAlgebraicLimitCycle T₂ γ₂ ∧
        (∀ t, MvPolynomial.eval ![(γ₁ t).1, (γ₁ t).2] quarticFMv = 0) ∧
        (∀ t, MvPolynomial.eval ![(γ₂ t).1, (γ₂ t).2] quarticFMv = 0) ∧
        (∀ t, (γ₁ t).1 < 0) ∧ (∀ t, 0 < (γ₂ t).1) ∧
        Set.range γ₁ ≠ Set.range γ₂ ∧
        Hnodal 3 < 2) := by
  sorry

end LogarithmicRigidity
