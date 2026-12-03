/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveEven
import LogarithmicRigidity.Section4ChristopherGeneric
import LogarithmicRigidity.Section4SharpnessLinear
import LogarithmicRigidity.Section4UpperBound

/-!
# Section 4: Complete Proof of Theorem 1.2 (Standard Bound and Sharpness)

Combines `harnackBaseSmoothOval` (`m = 2`), `harnack_curve_exists_odd` (`Odd m, m ≥ 3`), and
`harnack_curve_exists_even` (`Even m, m ≥ 4`) to prove `harnack_curve_exists` for all `m ≥ 2`,
then feeds it into `theorem_1_2_sharpness_of_harnack_curve`, `theorem_1_2_sharpness_m1`, and
`theorem_1_2_upper_bound` to establish `theorem_1_2_full`.
-/

namespace LogarithmicRigidity

open MvPolynomial

private lemma Hnodal_two : Hnodal 2 = 1 := by
  unfold Hnodal
  rw [if_pos (by decide : Even 2)]
  norm_num

/-- **Harnack's Curve Existence Theorem** (for all `m ≥ 2`):
there exists a real polynomial `f₀ ∈ ℝ[x, y]` of degree `≤ m` carrying `Hnodal m` pairwise
disjoint `SmoothOval`s. -/
theorem harnack_curve_exists {m : ℕ} (hm : 2 ≤ m) :
    ∃ (f₀ : MvPolynomial (Fin 2) ℝ) (O₀ : Fin (Hnodal m) → SmoothOval f₀),
      f₀.totalDegree ≤ m ∧
      (∀ i j : Fin (Hnodal m), i ≠ j →
        Disjoint (Set.range (O₀ i).γ) (Set.range (O₀ j).γ)) := by
  rcases Nat.even_or_odd m with heven | hodd
  · by_cases hm2 : m = 2
    · subst hm2
      refine ⟨harnackBasePoly, Fin.cast Hnodal_two.symm (fun _ ↦ harnackBaseSmoothOval),
        harnackBasePoly_totalDegree_le, fun i j hij ↦ ?_⟩
      exfalso
      have hi : i.1 < Hnodal 2 := i.2
      have hj : j.1 < Hnodal 2 := j.2
      rw [Hnodal_two] at hi hj
      exact hij (Fin.ext (by omega))
    · have hm4 : 4 ≤ m := by
        rcases heven with ⟨k, rfl⟩
        omega
      exact harnack_curve_exists_even hm4 heven
  · have hm3 : 3 ≤ m := by
      rcases hodd with ⟨k, rfl⟩
      omega
    exact harnack_curve_exists_odd hm3 hodd

/-- **Theorem 1.2 Sharpness (`m ≥ 2`)**. -/
theorem theorem_1_2_sharpness_ge2 {m : ℕ} (hm : 2 ≤ m) :
    ∃ (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m'),
      X.IsStandardDeg m ∧ m' ≤ m ∧ X.InducesSaturatedFoliation m m' ω ∧
      (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
        ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) ∧
      X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard = Hnodal m := by
  obtain ⟨f₀, O₀, hdeg, hdisj⟩ := harnack_curve_exists hm
  exact theorem_1_2_sharpness_of_harnack_curve hm f₀ hdeg O₀ hdisj

/-- **Theorem 1.2 (Complete Standard Bound and Sharpness, all `m ≥ 1`)**. -/
theorem theorem_1_2_full {m : ℕ} (hm : 1 ≤ m) :
    (∀ (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m'),
      X.IsStandardDeg m → m' ≤ m → X.InducesSaturatedFoliation m m' ω →
      (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
        ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) →
      X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard ≤ Hnodal m) ∧
    (∃ (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m'),
      X.IsStandardDeg m ∧ m' ≤ m ∧ X.InducesSaturatedFoliation m m' ω ∧
      (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
        ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) ∧
      X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard = Hnodal m) := by
  refine ⟨fun X m' ω hstd hm' hind hnd ↦ theorem_1_2_upper_bound hm hstd hm' hind hnd, ?_⟩
  by_cases hm1 : m = 1
  · subst hm1
    exact theorem_1_2_sharpness_m1
  · exact theorem_1_2_sharpness_ge2 (by omega)

end LogarithmicRigidity
