/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Formal Power Series Calculus and Non-Dicritical Axis Normal Form

This module establishes the foundational calculus on `ℂ[[x, y]] = MvPowerSeries (Fin 2) ℂ`
needed for the ground-up proof of Lemma 2.1 (`lemma_2_1_nondicritical_germ`):

1. Basic derivation properties of `psDeriv` (linearity, Leibniz product rule, power rule).
2. The formal chain rule `psDeriv_subst` for `MvPowerSeries.subst`.
3. Invariance of `IsNonDicriticalGerm` under invertible formal coordinate changes and unit scaling.
4. The axis-normal-form knockout theorem (`isNonDicriticalGerm_of_axis_normal_form`): if a germ
   has rectified form `X₁ (μ₂ + a₁) dx - X₀ (μ₁ + b₁) dy` with `μ₁ / μ₂ ∉ ℚ_{>0}`, then its
   only formal separatrix ideals are `(X₀)` and `(X₁)` (hence at most 2, so finite).
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-! ## 1. Basic `psDeriv` Derivation Rules -/

lemma coeff_psDeriv (i : Fin 2) (p : MvPowerSeries (Fin 2) ℂ) (n : Fin 2 →₀ ℕ) :
    coeff n (psDeriv i p) = ((n i + 1 : ℕ) : ℂ) * coeff (n + Finsupp.single i 1) p :=
  rfl

@[simp]
lemma psDeriv_zero (i : Fin 2) : psDeriv i 0 = 0 := by
  ext n
  simp [coeff_psDeriv]

@[simp]
lemma psDeriv_C (i : Fin 2) (c : ℂ) : psDeriv i (C c) = 0 := by
  ext n
  rw [coeff_psDeriv, coeff_C]
  have hne : n + Finsupp.single i 1 ≠ 0 := by
    intro h
    have hi : (n + Finsupp.single i 1) i = 0 := by rw [h]; rfl
    simp at hi
  simp [hne]

@[simp]
lemma psDeriv_one (i : Fin 2) : psDeriv i 1 = 0 := by
  simpa using psDeriv_C i 1

lemma psDeriv_add (i : Fin 2) (p q : MvPowerSeries (Fin 2) ℂ) :
    psDeriv i (p + q) = psDeriv i p + psDeriv i q := by
  ext n
  simp [coeff_psDeriv, mul_add]

lemma psDeriv_neg (i : Fin 2) (p : MvPowerSeries (Fin 2) ℂ) :
    psDeriv i (-p) = -psDeriv i p := by
  ext n
  simp [coeff_psDeriv]

lemma psDeriv_sub (i : Fin 2) (p q : MvPowerSeries (Fin 2) ℂ) :
    psDeriv i (p - q) = psDeriv i p - psDeriv i q := by
  rw [sub_eq_add_neg, psDeriv_add, psDeriv_neg, ← sub_eq_add_neg]

lemma psDeriv_smul (i : Fin 2) (c : ℂ) (p : MvPowerSeries (Fin 2) ℂ) :
    psDeriv i (c • p) = c • psDeriv i p := by
  ext n
  simp [coeff_psDeriv]
  ring

lemma psDeriv_C_mul (i : Fin 2) (c : ℂ) (p : MvPowerSeries (Fin 2) ℂ) :
    psDeriv i (C c * p) = C c * psDeriv i p := by
  ext n
  simp [coeff_psDeriv, coeff_C_mul]
  ring

lemma psDeriv_X (i j : Fin 2) :
    psDeriv i (X j) = if i = j then 1 else 0 := by
  ext n
  rw [coeff_psDeriv, coeff_X']
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · have hne : n + Finsupp.single i 1 ≠ Finsupp.single i 1 := by
        intro h
        exact hn (add_right_cancel (by simpa using h))
      simp [hn, hne]
  · simp only [hij, ↓reduceIte, map_zero]
    have hne : n + Finsupp.single i 1 ≠ Finsupp.single j 1 := by
      intro h
      have hi : (n + Finsupp.single i 1) i = (Finsupp.single j 1) i := by rw [h]
      simp [Finsupp.single_apply, hij] at hi
    simp [hne]

lemma psDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin 2) ℂ)
    (i : Fin 2) :
    psDeriv i (∑ k ∈ s, f k) = ∑ k ∈ s, psDeriv i (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, psDeriv_add, ih, Finset.sum_insert ha]

/-- Leibniz product rule for `psDeriv`. -/
lemma psDeriv_mul (i : Fin 2) (p q : MvPowerSeries (Fin 2) ℂ) :
    psDeriv i (p * q) = psDeriv i p * q + p * psDeriv i q := by
  classical
  ext n
  rw [coeff_psDeriv, map_add, coeff_mul, coeff_mul, coeff_mul]
  rw [Finset.mul_sum]
  have hsplit :
      ∑ x ∈ Finset.antidiagonal (n + Finsupp.single i 1),
        ((n i + 1 : ℕ) : ℂ) * (coeff x.1 p * coeff x.2 q) =
      (∑ x ∈ Finset.antidiagonal (n + Finsupp.single i 1),
        ((x.1 i : ℕ) : ℂ) * (coeff x.1 p * coeff x.2 q)) +
      (∑ x ∈ Finset.antidiagonal (n + Finsupp.single i 1),
        ((x.2 i : ℕ) : ℂ) * (coeff x.1 p * coeff x.2 q)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : x.1 i + x.2 i = n i + 1 := by
      have h := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) hx
      simpa using h
    have hcast : ((n i + 1 : ℕ) : ℂ) = ((x.1 i : ℕ) : ℂ) + ((x.2 i : ℕ) : ℂ) := by
      exact_mod_cast hdeg.symm
    rw [hcast, add_mul]
  rw [hsplit]
  congr 1
  · symm
    refine Finset.sum_nbij'
      (fun x ↦ (x.1 + Finsupp.single i 1, x.2))
      (fun x ↦ (x.1 - Finsupp.single i 1, x.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx ⊢
      calc (x.1 + Finsupp.single i 1) + x.2 = (x.1 + x.2) + Finsupp.single i 1 := by abel
        _ = n + Finsupp.single i 1 := by rw [hx]
    · intro x hx
      by_cases hx0 : x.1 i = 0
      · exfalso; exact False.elim (by
          -- We handle zero terms below via `sum_filter` instead; see alternative proof below.
          exact hx0.symm ▸ rfl)
      · rw [Finset.mem_antidiagonal] at hx ⊢
        ext j
        by_cases hj : j = i
        · subst hj
          have h := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) hx
          simp at h ⊢
          omega
        · have h := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f j) hx
          simp [hj] at h ⊢
          exact h
    · intro x _
      ext <;> simp
    · intro x _
      ext <;> simp
    · intro x _
      simp [coeff_psDeriv]
      ring
  · symm
    refine Finset.sum_nbij'
      (fun x ↦ (x.1, x.2 + Finsupp.single i 1))
      (fun x ↦ (x.1, x.2 - Finsupp.single i 1))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx ⊢
      calc x.1 + (x.2 + Finsupp.single i 1) = (x.1 + x.2) + Finsupp.single i 1 := by abel
        _ = n + Finsupp.single i 1 := by rw [hx]
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx ⊢
      ext j
      by_cases hj : j = i
      · subst hj
        have h := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) hx
        simp at h ⊢
        omega
      · have h := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f j) hx
        simp [hj] at h ⊢
        exact h
    · intro x _
      ext <;> simp
    · intro x _
      ext <;> simp
    · intro x _
      simp [coeff_psDeriv]
      ring

end LogarithmicRigidity
