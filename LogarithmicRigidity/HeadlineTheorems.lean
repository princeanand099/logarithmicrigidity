/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.FormalSeparatrix
import LogarithmicRigidity.Section3CarnicerFull
import LogarithmicRigidity.Section4HarnackCurve
import LogarithmicRigidity.Section5Part1Full
import LogarithmicRigidity.Section5OriginNonDicritical
import LogarithmicRigidity.Section6Part1Full
import LogarithmicRigidity.Section6LimitCyclesFull

/-!
# Headline Theorems Export Module

Assembles and exports the four manuscript theorems (`theorem_1_1_logarithmic_rigidity`,
`theorem_1_2_standard_bound_and_sharpness`, `theorem_1_3_degree_m_plus_one`,
`theorem_1_4_r_nonzero_bounds_and_counterexample`) together with the two merged main
challenge theorems locked in `comparator/Challenge.lean`:

1. `logarithmic_rigidity_and_invariant_curves` (Theorems 1.1 and 1.3)
2. `algebraic_limit_cycles_nondicritical_foliations` (Theorems 1.2 and 1.4)
-/

namespace LogarithmicRigidity

/-- **Theorem 1.1**: Let `ℱ` be a saturated holomorphic singular foliation of degree `m ≥ 1`
on `ℂℙ²` and `S = {F = 0} ⊂ ℂℙ²` a reduced non-dicritical `ℱ`-invariant algebraic curve of
degree `m + 2` with irreducible factorization `F = F_1 ··· F_k` in `ℂ[X, Y, Z]`. Then:
(1) `ℱ` is logarithmic: `ω / F = ∑ λ_i dF_i / F_i` with `λ_i ∈ ℂ*` and `∑ λ_i deg F_i = 0`.
(2) Necessarily `k ≥ 3`. -/
theorem theorem_1_1_logarithmic_rigidity {m : ℕ} (hm : 1 ≤ m)
    (ω : HomogOneForm m) (hsat : ω.IsSaturated)
    (F : MvPolynomial (Fin 3) ℂ) (hF_hom : F.IsHomogeneous (m + 2))
    (hnd : ω.IsNonDicriticalCurve F)
    (k : ℕ) (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_prod : F = ∏ i : Fin k, F_i i) :
    ω.IsLogarithmic k F_i d_i ∧ 3 ≤ k :=
  theorem_1_1_logarithmic_rigidity_full hm ω hsat F hF_hom hnd k F_i d_i
    h_irred h_hom h_deg_pos h_prod

/-- **Theorem 1.2**: Every standard real planar polynomial vector field `𝒳` of affine
degree `m ≥ 1` (`r ≡ 0`) whose saturated projective foliation `ℱ` on `ℂℙ²` has only
non-dicritical invariant algebraic curves admits at most `H_nodal(m)` algebraic limit
cycles, and this bound is sharp for every `m ≥ 1`. -/
theorem theorem_1_2_standard_bound_and_sharpness {m : ℕ} (hm : 1 ≤ m) :
    (∀ (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m'),
      X.IsStandardDeg m → m' ≤ m → X.InducesSaturatedFoliation m m' ω →
      (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
        ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) →
      X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard ≤ Hnodal m) ∧
    (∃ (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m'),
      X.IsStandardDeg m ∧ m' ≤ m ∧ X.InducesSaturatedFoliation m m' ω ∧
      (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
        ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) ∧
      X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard = Hnodal m) :=
  theorem_1_2_full hm

/-- **Theorem 1.3**: Let `m ≥ 1` be an integer.
(1) No saturated degree-`m` foliation on `ℂℙ²` admits a smooth irreducible non-dicritical
    invariant algebraic curve of degree `m + 1` (and for `m = 1`, no irreducible conic).
(2) For every `m ≥ 2`, there exists a real saturated degree-`m` foliation on `ℂℙ²` admitting
    an irreducible non-dicritical invariant algebraic curve of degree `m + 1`. -/
theorem theorem_1_3_degree_m_plus_one {m : ℕ} (hm : 1 ≤ m) :
    (∀ (ω : HomogOneForm m) (F : MvPolynomial (Fin 3) ℂ),
      ω.IsSaturated → F.IsHomogeneous (m + 1) → Irreducible F →
      (m = 1 ∨ IsSmoothProjectiveCurve F) →
      ¬ ω.IsNonDicriticalCurve F) ∧
    (2 ≤ m →
      ∃ (ω : HomogOneForm m) (F : MvPolynomial (Fin 3) ℂ),
        ω.IsSaturated ∧ ω.IsReal ∧ (∀ e, (F.coeff e).im = 0) ∧
        F.IsHomogeneous (m + 1) ∧ Irreducible F ∧ ω.IsNonDicriticalCurve F) :=
  ⟨fun ω F hsat hF_hom hF_irr hsm_or ↦
    theorem_1_3_part1_full hm ω hsat F hF_hom hF_irr hsm_or,
   fun hm2 ↦ theorem_1_3_part2_existence_full hm2⟩

/-- **Theorem 1.4**: Consider real planar polynomial vector fields `𝒳` of foliation degree
`m ≥ 1` of the form (1.3) with `r ≢ 0` whose invariant algebraic curves are all non-dicritical.
(1) The number of algebraic limit cycles is at most `rNonZeroBound m`.
(2) For `m = 3`, the explicit integer-coefficient system `counterexampleVF` (6.2) induces
    a saturated degree-3 foliation with no dicritical singularities anywhere in `ℂℙ²` and
    admits two distinct hyperbolic repelling algebraic limit cycles lying on the irreducible
    2-nodal quartic `quarticFMv` (6.1), strictly exceeding `H_nodal(3) = 1`. -/
theorem theorem_1_4_r_nonzero_bounds_and_counterexample :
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
        Hnodal 3 < 2) :=
  ⟨fun hm X ω h13 hind hnd ↦ theorem_1_4_part1_full hm X ω h13 hind hnd,
   theorem_1_4_part2_counterexample_full⟩

/-- **Main Theorem 1 (Theorems 1.1 and 1.3 — Non-Dicritical Invariant Algebraic Curves)**:
Combines logarithmic rigidity and `k ≥ 3` at degree `m + 2` (Theorem 1.1) with smooth
nonexistence and real singular existence at degree `m + 1` (Theorem 1.3). -/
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
        F.IsHomogeneous (m + 1) ∧ Irreducible F ∧ ω.IsNonDicriticalCurve F) :=
  ⟨fun ω hsat F hF_hom hnd k F_i d_i h_irred h_hom h_deg_pos h_prod ↦
    theorem_1_1_logarithmic_rigidity hm ω hsat F hF_hom hnd k F_i d_i
      h_irred h_hom h_deg_pos h_prod,
   (theorem_1_3_degree_m_plus_one hm).1,
   (theorem_1_3_degree_m_plus_one hm).2⟩

/-- **Main Theorem 2 (Theorems 1.2 and 1.4 — Algebraic Limit Cycles of Non-Dicritical Foliations)**:
Combines the sharp `H_nodal(m)` bound for standard `r ≡ 0` systems (Theorem 1.2) with the
sharpened `rNonZeroBound(m)` bounds and `m = 3` 2-nodal quartic counterexample for `r ≢ 0`
(Theorem 1.4). -/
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
        Hnodal 3 < 2) :=
  ⟨fun hm ↦ theorem_1_2_standard_bound_and_sharpness hm,
   theorem_1_4_r_nonzero_bounds_and_counterexample.1,
   theorem_1_4_r_nonzero_bounds_and_counterexample.2⟩

end LogarithmicRigidity
