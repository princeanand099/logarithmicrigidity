/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import LogarithmicRigidity.FormalBlowupCore
import LogarithmicRigidity.WeierstrassPrep

/-!
# Section 3 Local Carnicer Foundations: Order, Tangent Cone, Formal Frobenius, and Blow-Up Non-Dicriticality

This module establishes the local formal power series foundations for Carnicer's theorem
and Brunella's simultaneous-induction proof of valuation-ring membership of Poincaré residues
(zero custom axioms, complete proofs):

1. `psOrder`, `HasOrder`, and `homogPart` for `MvPowerSeries (Fin 2) ℂ`.
2. Shifted blow-up substitution `blowXC c = ![X 0, X 0 * (C c + X 1)]`, its exact `X 0 ^ ν`
   factorization (`blowXC_factor`), and its coordinate-derivative chain rule (`psDeriv_blowXC`).
3. **Formal Cauchy–Kovalevskaya / Formal Frobenius** (`exists_formal_separatrix_of_unit_B`):
   if `constantCoeff B ≠ 0`, there is a unique formal separatrix `X 1 - embedX0 φ` (`φ(0) = 0`)
   invariant under `(A, B)`.
4. **Non-vanishing Tangent Cone** (`tangentCone_ne_zero_of_isNonDicriticalGerm`):
   for any non-dicritical germ `(A, B)` of order `ν`, `x A_ν + y B_ν ≠ 0`.
5. **Blow-Up Stability of Non-Dicriticality** (`isNonDicriticalGerm_blowXC`):
   blowing up a non-dicritical germ along `y = x (c + y₁)` yields a non-dicritical strict transform.
-/

namespace LogarithmicRigidity

open MvPowerSeries

lemma psDeriv_X_of_ne {i j : Fin 2} (hij : i ≠ j) :
    psDeriv i (X j : MvPowerSeries (Fin 2) ℂ) = 0 := by
  ext e
  rw [coeff_psDeriv, coeff_X_eq, map_zero]
  have hne : e + Finsupp.single i 1 ≠ Finsupp.single j 1 := by
    intro hEq
    have hi := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g i) hEq
    simp [hij] at hi
  simp [hne]

/-! ## 1. Order and Initial Homogeneous Form of Bivariate Formal Power Series -/

/-- A bivariate formal power series `f` has order `ν` if all coefficients of total degree `< ν`
vanish and some coefficient of total degree `ν` is nonzero. -/
def HasOrder (f : MvPowerSeries (Fin 2) ℂ) (ν : ℕ) : Prop :=
  (∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e f = 0) ∧
  (∃ e : Fin 2 →₀ ℕ, totalDeg e = ν ∧ coeff e f ≠ 0)

/-- The order of a nonzero `f ∈ ℂ[[x, y]]` (and `0` if `f = 0`). -/
noncomputable def psOrder (f : MvPowerSeries (Fin 2) ℂ) : ℕ :=
  sInf { n : ℕ | ∃ e : Fin 2 →₀ ℕ, totalDeg e = n ∧ coeff e f ≠ 0 }

lemma hasOrder_psOrder {f : MvPowerSeries (Fin 2) ℂ} (hf : f ≠ 0) :
    HasOrder f (psOrder f) := by
  have hne : { n : ℕ | ∃ e : Fin 2 →₀ ℕ, totalDeg e = n ∧ coeff e f ≠ 0 }.Nonempty := by
    obtain ⟨n, e, he, hne⟩ := exists_totalDeg_coeff_ne_zero f hf
    exact ⟨n, e, he, hne⟩
  refine ⟨fun e hlt ↦ ?_, Nat.sInf_mem hne⟩
  by_contra h0
  exact not_lt_of_ge (Nat.sInf_le (⟨e, rfl, h0⟩ : totalDeg e ∈ { n : ℕ | ∃ e : Fin 2 →₀ ℕ, totalDeg e = n ∧ coeff e f ≠ 0 })) hlt

lemma hasOrder_unique {f : MvPowerSeries (Fin 2) ℂ} {ν₁ ν₂ : ℕ}
    (h1 : HasOrder f ν₁) (h2 : HasOrder f ν₂) : ν₁ = ν₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨e, he, hc⟩ := h1.2
    exact hc (h2.1 e (he.symm ▸ hlt))
  · obtain ⟨e, he, hc⟩ := h2.2
    exact hc (h1.1 e (he.symm ▸ hgt))

/-- The degree-`ν` homogeneous polynomial part of `f ∈ ℂ[[x, y]]`. -/
noncomputable def homogPart (ν : ℕ) (f : MvPowerSeries (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ i ∈ Finset.range (ν + 1),
    MvPolynomial.monomial
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (ν - i))
      (coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (ν - i)) f)

lemma coeff_homogPart (ν : ℕ) (f : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    (homogPart ν f).coeff e = if totalDeg e = ν then coeff e f else 0 := by
  unfold homogPart
  rw [MvPolynomial.coeff_sum]
  by_cases he : totalDeg e = ν
  · rw [ite_eq_left he]
    have he0_le : e 0 ≤ ν := by unfold totalDeg at he; omega
    rw [Finset.sum_eq_single (e 0)]
    · rw [MvPolynomial.coeff_monomial]
      have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (ν - e 0) = e := by
        ext j; fin_cases j <;> simp ; unfold totalDeg at he ; omega
      rw [hfmt]; simp
    · intro i _ hine
      rw [MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (ν - i) ≠ e := by
        intro hEq
        have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hEq
        simp at this; exact hine this
      rw [ite_eq_right hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    have hi_le : i ≤ ν := by rw [Finset.mem_range] at hi; omega
    have hne : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (ν - i) ≠ e := by
      intro hEq; apply he
      rw [← hEq]; unfold totalDeg; simp; omega
    rw [ite_eq_right hne]

lemma homogPart_isHomogeneous (ν : ℕ) (f : MvPowerSeries (Fin 2) ℂ) :
    (homogPart ν f).IsHomogeneous ν := by
  intro e he
  rw [coeff_homogPart] at he
  have hdeg : totalDeg e = ν := by
    by_contra hne; exact he (ite_eq_right_iff.mpr (fun h ↦ absurd h hne))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simpa [totalDeg] using hdeg

lemma homogPart_ne_zero_of_hasOrder {f : MvPowerSeries (Fin 2) ℂ} {ν : ℕ}
    (hf : HasOrder f ν) : homogPart ν f ≠ 0 := by
  obtain ⟨e, he, hc⟩ := hf.2
  intro h0
  have h1 := congr_arg (fun P : MvPolynomial (Fin 2) ℂ ↦ P.coeff e) h0
  rw [coeff_homogPart, ite_eq_left he, AddMonoidAlgebra.coeff_zero] at h1
  exact hc h1

/-- Tangent cone polynomial `C_ω(x, y) = x A_ν(x, y) + y B_ν(x, y)` of a germ `(A, B)` at
order `ν`. -/
noncomputable def tangentCone (A B : MvPowerSeries (Fin 2) ℂ) (ν : ℕ) :
    MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 * homogPart ν A + MvPolynomial.X 1 * homogPart ν B

lemma tangentCone_isHomogeneous (A B : MvPowerSeries (Fin 2) ℂ) (ν : ℕ) :
    (tangentCone A B ν).IsHomogeneous (ν + 1) := by
  unfold tangentCone
  have h0 : (MvPolynomial.X (0 : Fin 2) * homogPart ν A).IsHomogeneous (ν + 1) := by
    simpa [add_comm] using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).mul
      (homogPart_isHomogeneous ν A)
  have h1 : (MvPolynomial.X (1 : Fin 2) * homogPart ν B).IsHomogeneous (ν + 1) := by
    simpa [add_comm] using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).mul
      (homogPart_isHomogeneous ν B)
  exact h0.add h1

/-! ## 2. Univariate Embedding and Formal Cauchy–Kovalevskaya / Formal Frobenius -/

/-- Embed a univariate power series `φ ∈ ℂ[[x]]` into `ℂ[[x, y]]` as `φ(X 0)`. -/
noncomputable def embedX0 (φ : PowerSeries ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun e ↦ if e 1 = 0 then PowerSeries.coeff (e 0) φ else 0

lemma coeff_embedX0 (φ : PowerSeries ℂ) (e : Fin 2 →₀ ℕ) :
    coeff e (embedX0 φ) = if e 1 = 0 then PowerSeries.coeff (e 0) φ else 0 := rfl

lemma constantCoeff_embedX0 (φ : PowerSeries ℂ) :
    constantCoeff (embedX0 φ) = PowerSeries.constantCoeff φ := by
  rw [← coeff_zero_eq_constantCoeff, coeff_embedX0]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

lemma embedX0_add (φ ψ : PowerSeries ℂ) :
    embedX0 (φ + ψ) = embedX0 φ + embedX0 ψ := by
  ext e; simp only [coeff_embedX0, map_add]; split_ifs <;> simp

lemma embedX0_mul (φ ψ : PowerSeries ℂ) :
    embedX0 (φ * ψ) = embedX0 φ * embedX0 ψ := by
  ext e
  rw [coeff_embedX0, coeff_mul]
  by_cases he1 : e 1 = 0
  · rw [ite_eq_left he1, PowerSeries.coeff_mul]
    refine Finset.sum_bij (fun p _ ↦ (Finsupp.single 0 p.1, Finsupp.single 0 p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      ext i; fin_cases i <;> simp [hp, he1]
    · intro p₁ _ p₂ _ h
      have h1 := congr_arg (fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ x.1 0) h
      have h2 := congr_arg (fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ x.2 0) h
      simp at h1 h2; exact Prod.ext h1 h2
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hx1 : x.1 1 = 0 ∧ x.2 1 = 0 := by
        have h := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
        simp at h; omega
      have hx0 : x.1 0 + x.2 0 = e 0 := by
        have h := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
        simpa using h
      refine ⟨(x.1 0, x.2 0), Finset.HasAntidiagonal.mem_antidiagonal.mpr hx0, ?_⟩
      refine Prod.ext ?_ ?_
      · ext i; fin_cases i <;> simp [hx1.1]
      · ext i; fin_cases i <;> simp [hx1.2]
    · intro p _
      simp [coeff_embedX0]
  · rw [ite_eq_right he1]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : x.1 1 ≠ 0 ∨ x.2 1 ≠ 0 := by
      have h := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
      simp at h; by_contra h0; push Not at h0; omega
    rcases h1 with h | h <;> simp [coeff_embedX0, h]

/-- Formal univariate derivative on `PowerSeries ℂ`. -/
noncomputable def psDeriv1D (φ : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) φ

lemma coeff_psDeriv1D (φ : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (psDeriv1D φ) = ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) φ := by
  simp [psDeriv1D]

lemma psDeriv1D_add (φ ψ : PowerSeries ℂ) :
    psDeriv1D (φ + ψ) = psDeriv1D φ + psDeriv1D ψ := by
  ext n; simp only [coeff_psDeriv1D, map_add]; ring

lemma psDeriv1D_C (a : ℂ) : psDeriv1D (PowerSeries.C a) = 0 := by
  ext n; simp [coeff_psDeriv1D]

lemma psDeriv1D_X : psDeriv1D (PowerSeries.X : PowerSeries ℂ) = 1 := by
  ext n; simp only [coeff_psDeriv1D, PowerSeries.coeff_X, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · have hne : n + 1 ≠ 1 := by omega
    simp [hn]

lemma psDeriv1D_mul (φ ψ : PowerSeries ℂ) :
    psDeriv1D (φ * ψ) = psDeriv1D φ * ψ + φ * psDeriv1D ψ := by
  ext n
  rw [coeff_psDeriv1D, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  -- Standard Leibniz rule on antidiagonals of `n + 1` vs `n`.
  have hL : ((n + 1 : ℕ) : ℂ) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        ((p.1 : ℂ) + (p.2 : ℂ)) * (PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have : ((n + 1 : ℕ) : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) := by exact_mod_cast hp.symm
    rw [this]
  rw [hL]
  have hsplit : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        ((p.1 : ℂ) + (p.2 : ℂ)) * (PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        (p.1 : ℂ) * PowerSeries.coeff p.1 φ * PowerSeries.coeff p.2 ψ) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        PowerSeries.coeff p.1 φ * ((p.2 : ℂ) * PowerSeries.coeff p.2 ψ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsplit]
  congr 1
  · rw [← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal (a := (0, n + 1)).mpr (zero_add (n + 1)))]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun p hp ↦ (p.1 - 1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hne := (Finset.mem_erase.mp hp).1
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hp1 : 1 ≤ p.1 := by
        by_contra h0; push Not at h0
        have : p.1 = 0 := by omega
        have : p.2 = n + 1 := by omega
        exact hne (Prod.ext ‹p.1 = 0› ‹p.2 = n + 1›)
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · intro p hp q hq hEq
      have hp_ne := (Finset.mem_erase.mp hp).1
      have hp_m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hq_ne := (Finset.mem_erase.mp hq).1
      have hq_m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hq).2
      have hp1 : 1 ≤ p.1 := by
        by_contra h0; push Not at h0; exact hp_ne (Prod.ext (by omega) (by omega))
      have hq1 : 1 ≤ q.1 := by
        by_contra h0; push Not at h0; exact hq_ne (Prod.ext (by omega) (by omega))
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext (by omega) h2
    · intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      refine ⟨(q.1 + 1, q.2), Finset.mem_erase.mpr ⟨by simp,
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)⟩, by simp⟩
    · intro p hp
      have hp_ne := (Finset.mem_erase.mp hp).1
      have hp_m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hp1 : 1 ≤ p.1 := by
        by_contra h0; push Not at h0; exact hp_ne (Prod.ext (by omega) (by omega))
      rw [coeff_psDeriv1D, Nat.sub_add_cancel hp1]
  · rw [← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal (a := (n + 1, 0)).mpr (add_zero (n + 1)))]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_bij (fun p hp ↦ (p.1, p.2 - 1)) ?_ ?_ ?_ ?_
    · intro p hp
      have hne := (Finset.mem_erase.mp hp).1
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hp2 : 1 ≤ p.2 := by
        by_contra h0; push Not at h0; exact hne (Prod.ext (by omega) (by omega))
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · intro p hp q hq hEq
      have hp_ne := (Finset.mem_erase.mp hp).1
      have hp_m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hq_ne := (Finset.mem_erase.mp hq).1
      have hq_m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hq).2
      have hp2 : 1 ≤ p.2 := by
        by_contra h0; push Not at h0; exact hp_ne (Prod.ext (by omega) (by omega))
      have hq2 : 1 ≤ q.2 := by
        by_contra h0; push Not at h0; exact hq_ne (Prod.ext (by omega) (by omega))
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext h1 (by omega)
    · intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      refine ⟨(q.1, q.2 + 1), Finset.mem_erase.mpr ⟨by simp,
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)⟩, by simp⟩
    · intro p hp
      have hp_ne := (Finset.mem_erase.mp hp).1
      have hp_m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hp2 : 1 ≤ p.2 := by
        by_contra h0; push Not at h0; exact hp_ne (Prod.ext (by omega) (by omega))
      rw [coeff_psDeriv1D, Nat.sub_add_cancel hp2]

/-- Helper: `coeff e (f * X j)` in `MvPowerSeries (Fin 2) ℂ`. -/
lemma coeff_mul_X_eq (f : MvPowerSeries (Fin 2) ℂ) (j : Fin 2) (e : Fin 2 →₀ ℕ) :
    coeff e (f * X j) = if Finsupp.single j 1 ≤ e then coeff (e - Finsupp.single j 1) f else 0 := by
  rw [coeff_mul]
  by_cases hle : Finsupp.single j 1 ≤ e
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    rw [Finset.sum_eq_single (e - Finsupp.single j 1, Finsupp.single j 1)]
    · rw [coeff_X_eq]; simp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_X_eq]
      have hx2 : x.2 ≠ Finsupp.single j 1 := by
        intro hEq; apply hne
        exact Prod.ext (by rw [← hx, hEq, add_tsub_cancel_right]) hEq
      simp [hx2]
    · intro hnot; exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact tsub_add_cancel_of_le hle
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_X_eq]
    have hx2 : x.2 ≠ Finsupp.single j 1 := by
      intro hEq; apply hle; rw [← hx, hEq]; exact le_add_self
    simp [hx2]

lemma psDeriv0_embedX0 (φ : PowerSeries ℂ) :
    psDeriv 0 (embedX0 φ) = embedX0 (psDeriv1D φ) := by
  ext e
  rw [coeff_psDeriv, coeff_embedX0, coeff_embedX0]
  by_cases he1 : e 1 = 0
  · simp [he1, coeff_psDeriv1D]
  · simp [he1]

lemma psDeriv1_embedX0 (φ : PowerSeries ℂ) :
    psDeriv 1 (embedX0 φ) = 0 := by
  ext e
  rw [coeff_psDeriv, coeff_embedX0]
  simp

/-- Pullback of `f ∈ ℂ[[x, y]]` along `y = φ(x)` (`φ(0) = 0`) as a univariate power series in `x`. -/
noncomputable def evalCurve (f : MvPowerSeries (Fin 2) ℂ) (φ : PowerSeries ℂ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ coeff (Finsupp.single 0 n) (subst ![X 0, embedX0 φ] f)

lemma coeff_evalCurve (f : MvPowerSeries (Fin 2) ℂ) (φ : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (evalCurve f φ) =
      coeff (Finsupp.single 0 n) (subst ![X 0, embedX0 φ] f) := by
  simp [evalCurve]

lemma hasSubst_curve {φ : PowerSeries ℂ} (hφ : PowerSeries.constantCoeff φ = 0) :
    HasSubst ![X 0, embedX0 φ] :=
  hasSubst_of_constantCoeff_zero fun j ↦ by
    fin_cases j
    · exact constantCoeff_X 0
    · simp [constantCoeff_embedX0, hφ]

/-- Key locality of `evalCurve`: `coeff n (evalCurve f φ)` depends only on coefficients of `φ`
of degree `≤ n`. -/
lemma coeff_evalCurve_congr (f : MvPowerSeries (Fin 2) ℂ) {φ ψ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) (hψ : PowerSeries.constantCoeff ψ = 0)
    {n : ℕ} (hagree : ∀ k ≤ n, PowerSeries.coeff k φ = PowerSeries.coeff k ψ) :
    PowerSeries.coeff n (evalCurve f φ) = PowerSeries.coeff n (evalCurve f ψ) := by
  rw [coeff_evalCurve, coeff_evalCurve,
    coeff_subst (hasSubst_curve hφ), coeff_subst (hasSubst_curve hψ)]
  refine finsum_congr fun d ↦ ?_
  congr 1
  -- Show `coeff (single 0 n) (X 0 ^ d 0 * embedX0 φ ^ d 1) = coeff (single 0 n) (X 0 ^ d 0 * embedX0 ψ ^ d 1)`
  have hprod : ∀ (g : PowerSeries ℂ),
      (d.prod fun s m ↦ (![X 0, embedX0 g] s) ^ m) =
        (X 0 : MvPowerSeries (Fin 2) ℂ) ^ d 0 * (embedX0 g) ^ d 1 := fun g ↦ by
    rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
    simp
  rw [hprod φ, hprod ψ]
  have hpow : ∀ (m : ℕ) (g : PowerSeries ℂ), (embedX0 g) ^ m = embedX0 (g ^ m) := by
    intro m g
    induction m with
    | zero =>
      ext e; rw [pow_zero, pow_zero, coeff_embedX0, coeff_one]
      by_cases he : e = 0
      · subst he; simp
      · rw [ite_eq_right he]
        by_cases he1 : e 1 = 0
        · rw [ite_eq_left he1]
          have he0 : e 0 ≠ 0 := fun h0 ↦ he (by ext i; fin_cases i <;> simp [h0, he1])
          simp [PowerSeries.coeff_one, he0]
        · rw [ite_eq_right he1]
    | succ k ih => rw [pow_succ, pow_succ, ih, ← embedX0_mul]
  rw [hpow, hpow, coeff_X0_pow_mul', coeff_X0_pow_mul']
  split_ifs with hle
  · have hsub : Finsupp.single (0 : Fin 2) n - Finsupp.single 0 (d 0) =
        Finsupp.single 0 (n - d 0) := by
      ext i; fin_cases i <;> simp
    rw [hsub, coeff_embedX0, coeff_embedX0]
    simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
      Finsupp.single_eq_same]
    -- Show `coeff k (φ ^ m) = coeff k (ψ ^ m)` for `k ≤ n`!
    have hpow_agree : ∀ (m k : ℕ), k ≤ n →
        PowerSeries.coeff k (φ ^ m) = PowerSeries.coeff k (ψ ^ m) := by
      intro m
      induction m with
      | zero => intro k _; rfl
      | succ m ih =>
        intro k hk
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [ih p.1 (by omega), hagree p.2 (by omega)]
    exact hpow_agree (d 1) (n - d 0) (by omega)
  · rfl

/-- **Formal Cauchy–Kovalevskaya / Formal Frobenius**:
If `A, B ∈ ℂ[[x, y]]` with `constantCoeff B ≠ 0`, then there exists `φ ∈ x ℂ[[x]]` such that
`evalCurve A φ + evalCurve B φ * φ' = 0`. -/
private noncomputable def frobeniusStep (A B : MvPowerSeries (Fin 2) ℂ)
    (k : ℕ) (p : PowerSeries ℂ) : PowerSeries ℂ :=
  let rhs := PowerSeries.coeff k (evalCurve A p + evalCurve B p * psDeriv1D p)
  p + PowerSeries.monomial (k + 1) (-rhs / (constantCoeff B * ((k + 1 : ℕ) : ℂ)))

private noncomputable def frobeniusSeq (A B : MvPowerSeries (Fin 2) ℂ) : ℕ → PowerSeries ℂ
  | 0 => 0
  | k + 1 => frobeniusStep A B k (frobeniusSeq A B k)

private noncomputable def frobeniusSol (A B : MvPowerSeries (Fin 2) ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (frobeniusSeq A B n)

theorem exists_formal_frobenius (A B : MvPowerSeries (Fin 2) ℂ)
    (hB0 : constantCoeff B ≠ 0) :
    ∃ φ : PowerSeries ℂ,
      PowerSeries.constantCoeff φ = 0 ∧
      evalCurve A φ + evalCurve B φ * psDeriv1D φ = 0 := by
  classical
  set b₀ : ℂ := constantCoeff B
  have hseq_0 : frobeniusSeq A B 0 = 0 := rfl
  have hseq_succ : ∀ k, frobeniusSeq A B (k + 1) = frobeniusStep A B k (frobeniusSeq A B k) :=
    fun _ ↦ rfl
  have hseq_zero : ∀ n, PowerSeries.constantCoeff (frobeniusSeq A B n) = 0 := by
    intro n
    induction n with
    | zero => rw [hseq_0, map_zero]
    | succ k ih =>
      rw [hseq_succ k]
      simp only [frobeniusStep, map_add, ih, zero_add]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]
      simp
  have hseq_gt : ∀ n m, n < m → PowerSeries.coeff m (frobeniusSeq A B n) = 0 := by
    intro n
    induction n with
    | zero => intro m _; rw [hseq_0, map_zero]
    | succ k ih =>
      intro m hm
      rw [hseq_succ k]
      simp only [frobeniusStep, map_add, PowerSeries.coeff_monomial]
      rw [ih m (by omega), zero_add, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hseq_stable : ∀ n k, k ≤ n →
      PowerSeries.coeff k (frobeniusSeq A B n) = PowerSeries.coeff k (frobeniusSeq A B k) := by
    intro n
    induction n with
    | zero => intro k hk; simp [Nat.le_zero.mp hk]
    | succ m ih =>
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rfl
      · have hle : k ≤ m := by omega
        rw [hseq_succ m]
        simp only [frobeniusStep, map_add, PowerSeries.coeff_monomial]
        split_ifs with heq
        · omega
        · rw [add_zero]; exact ih k hle
  have hφ_coeff : ∀ n,
      PowerSeries.coeff n (frobeniusSol A B) = PowerSeries.coeff n (frobeniusSeq A B n) := fun n ↦ by
    simp [frobeniusSol]
  have hφ0 : PowerSeries.constantCoeff (frobeniusSol A B) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hφ_coeff 0, hseq_0, map_zero]
  have hφ_agree : ∀ n k, k ≤ n →
      PowerSeries.coeff k (frobeniusSol A B) = PowerSeries.coeff k (frobeniusSeq A B n) := by
    intro n k hk
    rw [hφ_coeff k, hseq_stable n k hk]
  refine ⟨frobeniusSol A B, hφ0, ?_⟩
  ext k
  rw [map_add, map_zero, PowerSeries.coeff_mul]
  have hA_eq : PowerSeries.coeff k (evalCurve A (frobeniusSol A B)) =
      PowerSeries.coeff k (evalCurve A (frobeniusSeq A B k)) :=
    coeff_evalCurve_congr A hφ0 (hseq_zero k) (hφ_agree k)
  have hB_eq : ∀ j ≤ k,
      PowerSeries.coeff j (evalCurve B (frobeniusSol A B)) =
        PowerSeries.coeff j (evalCurve B (frobeniusSeq A B k)) := by
    intro j hj
    exact coeff_evalCurve_congr B hφ0 (hseq_zero k) (fun m hm ↦ hφ_agree k m (by omega))
  have hB_0 : PowerSeries.coeff 0 (evalCurve B (frobeniusSol A B)) = b₀ := by
    rw [coeff_evalCurve, coeff_subst (hasSubst_curve hφ0)]
    rw [finsum_eq_single _ (0 : Fin 2 →₀ ℕ)]
    · simp [b₀, coeff_zero_eq_constantCoeff]
    · intro d hd
      have hpos : 0 < d 0 ∨ 0 < d 1 := by
        by_contra h0; push Not at h0
        exact hd (by ext i; fin_cases i <;> simp <;> omega)
      have hcc : coeff 0 (d.prod fun s m ↦ (![X 0, embedX0 (frobeniusSol A B)] s) ^ m) = 0 := by
        rw [coeff_zero_eq_constantCoeff, Finsupp.prod, map_prod]
        rcases hpos with h0 | h1
        · exact Finset.prod_eq_zero (i := (0 : Fin 2)) (Finsupp.mem_support_iff.mpr (by omega))
            (by simp [map_pow, zero_pow (by omega : d 0 ≠ 0)])
        · exact Finset.prod_eq_zero (i := (1 : Fin 2)) (Finsupp.mem_support_iff.mpr (by omega))
            (by simp [map_pow, constantCoeff_embedX0, hφ0, zero_pow (by omega : d 1 ≠ 0)])
      rw [Finsupp.single_zero, hcc, smul_zero]
  have hsum_split :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        PowerSeries.coeff p.1 (evalCurve B (frobeniusSol A B)) *
          PowerSeries.coeff p.2 (psDeriv1D (frobeniusSol A B)) =
      b₀ * (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) (frobeniusSol A B)) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        PowerSeries.coeff p.1 (evalCurve B (frobeniusSeq A B k)) *
          PowerSeries.coeff p.2 (psDeriv1D (frobeniusSeq A B k)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal (a := (0, k)).mpr (zero_add k))]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal (a := (0, k)).mpr (zero_add k))]
    have h0_L : PowerSeries.coeff 0 (evalCurve B (frobeniusSol A B)) *
        PowerSeries.coeff k (psDeriv1D (frobeniusSol A B)) =
        b₀ * (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) (frobeniusSol A B)) := by
      rw [hB_0, coeff_psDeriv1D]
    have h0_R : PowerSeries.coeff 0 (evalCurve B (frobeniusSeq A B k)) *
        PowerSeries.coeff k (psDeriv1D (frobeniusSeq A B k)) = 0 := by
      rw [coeff_psDeriv1D, hseq_gt k (k + 1) (by omega), mul_zero, mul_zero]
    rw [h0_L, h0_R, zero_add]
    apply congrArg (b₀ * (((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) (frobeniusSol A B)) + ·)
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_mem := (Finset.mem_erase.mp hp).2
    have hp_ne := (Finset.mem_erase.mp hp).1
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp_mem
    have hp2_lt : p.2 < k := by
      by_contra hge
      have hp2_eq : p.2 = k := by omega
      have hp1_eq : p.1 = 0 := by omega
      exact hp_ne (Prod.ext hp1_eq hp2_eq)
    rw [hB_eq p.1 (by omega), coeff_psDeriv1D, coeff_psDeriv1D,
      hφ_agree k (p.2 + 1) (by omega)]
  rw [hsum_split, hA_eq]
  have hφ_k1 : PowerSeries.coeff (k + 1) (frobeniusSol A B) =
      -(PowerSeries.coeff k (evalCurve A (frobeniusSeq A B k) +
          evalCurve B (frobeniusSeq A B k) * psDeriv1D (frobeniusSeq A B k))) /
        (b₀ * ((k + 1 : ℕ) : ℂ)) := by
    rw [hφ_coeff (k + 1), hseq_succ k]
    simp only [frobeniusStep, map_add, PowerSeries.coeff_monomial, ↓reduceIte,
      hseq_gt k (k + 1) (by omega), zero_add]
    rfl
  rw [hφ_k1]
  have hden : b₀ * ((k + 1 : ℕ) : ℂ) ≠ 0 :=
    mul_ne_zero hB0 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hmul : b₀ * (((k + 1 : ℕ) : ℂ) *
      (-(PowerSeries.coeff k (evalCurve A (frobeniusSeq A B k) +
          evalCurve B (frobeniusSeq A B k) * psDeriv1D (frobeniusSeq A B k))) /
        (b₀ * ((k + 1 : ℕ) : ℂ)))) =
      -(PowerSeries.coeff k (evalCurve A (frobeniusSeq A B k) +
          evalCurve B (frobeniusSeq A B k) * psDeriv1D (frobeniusSeq A B k))) := by
    field_simp [hB0, (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) : ((k + 1 : ℕ) : ℂ) ≠ 0)]
  rw [hmul, map_add, PowerSeries.coeff_mul]
  ring


/-! ## 5. Smooth Formal Separatrix Construction (`y = φ(x)`) and Blow-Up Tangent Cone -/

lemma polyToMvPS_C (p : PowerSeries ℂ) :
    polyToMvPS (Polynomial.C p) = embedX0 p := by
  ext e
  rw [coeff_polyToMvPS, coeff_embedX0, Polynomial.coeff_C]
  split_ifs with h1 <;> simp

lemma polyToMvPS_X_sub_C (φ : PowerSeries ℂ) :
    polyToMvPS (Polynomial.X - Polynomial.C φ) = X 1 - embedX0 φ := by
  rw [map_sub, ← pow_one Polynomial.X, polyToMvPS_X_pow, pow_one, polyToMvPS_C]

lemma isWeierstrassPoly_X_sub_C {φ : PowerSeries ℂ} (hφ : PowerSeries.constantCoeff φ = 0) :
    IsWeierstrassPoly (Polynomial.X - Polynomial.C φ) 1 := by
  refine ⟨Polynomial.monic_X_sub_C φ, Polynomial.natDegree_X_sub_C φ, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp [hφ]

lemma evalCurve_embedX0 (p φ : PowerSeries ℂ) (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (embedX0 p) φ = p := by
  ext n
  rw [coeff_evalCurve, coeff_subst (hasSubst_curve hφ)]
  rw [finsum_eq_single _ (Finsupp.single 0 n)]
  · rw [coeff_embedX0]
    simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
      Finsupp.single_eq_same, smul_eq_mul]
    rw [fin2_finsupp_prod _ _ (fun _ ↦ pow_zero _)]
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      pow_zero, mul_one, Matrix.cons_val_zero, X_pow_eq, coeff_monomial, ↓reduceIte]
  · intro d hd
    by_cases hd1 : d 1 = 0
    · have hne : d 0 ≠ n := fun h0 ↦ hd (by ext i; fin_cases i <;> simp [h0, hd1])
      rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _), hd1, pow_zero, mul_one]
      simp only [Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
      have hne' : Finsupp.single (0 : Fin 2) n ≠ Finsupp.single 0 (d 0) := fun h ↦
        hne (by have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) h; simpa using this.symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), smul_zero]
    · rw [coeff_embedX0, ite_eq_right_iff.mpr (fun h ↦ absurd h hd1), zero_smul]

lemma evalCurve_X1 (φ : PowerSeries ℂ) (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (X 1) φ = φ := by
  ext n
  rw [coeff_evalCurve, subst_X (hasSubst_curve hφ) 1, Matrix.cons_val_one, Matrix.cons_val_zero, coeff_embedX0]
  simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
    Finsupp.single_eq_same]

lemma evalCurve_add (f g : MvPowerSeries (Fin 2) ℂ) {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (f + g) φ = evalCurve f φ + evalCurve g φ := by
  ext n
  rw [coeff_evalCurve, map_add, coeff_evalCurve, coeff_evalCurve,
    ← substAlgHom_apply (hasSubst_curve hφ), map_add, map_add,
    substAlgHom_apply, substAlgHom_apply]

lemma evalCurve_sub (f g : MvPowerSeries (Fin 2) ℂ) {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (f - g) φ = evalCurve f φ - evalCurve g φ := by
  ext n
  rw [coeff_evalCurve, map_sub, coeff_evalCurve, coeff_evalCurve,
    ← substAlgHom_apply (hasSubst_curve hφ), map_sub, map_sub,
    substAlgHom_apply, substAlgHom_apply]

lemma evalCurve_mul (f g : MvPowerSeries (Fin 2) ℂ) {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (f * g) φ = evalCurve f φ * evalCurve g φ := by
  have h1 : ∀ h : MvPowerSeries (Fin 2) ℂ,
      embedX0 (evalCurve h φ) = subst ![X 0, embedX0 φ] h := by
    intro h
    ext e
    rw [coeff_embedX0]
    by_cases he1 : e 1 = 0
    · simp only [he1, ↓reduceIte, coeff_evalCurve]
      have heq : e = Finsupp.single 0 (e 0) := by ext i; fin_cases i <;> simp [he1]
      rw [← heq]
    · simp only [he1, ↓reduceIte]
      symm
      rw [coeff_subst (hasSubst_curve hφ)]
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpow : ∀ k, (embedX0 φ) ^ k = embedX0 (φ ^ k) := fun k ↦ by
        induction k with
        | zero =>
          ext m; rw [pow_zero, pow_zero, coeff_embedX0, coeff_one]
          by_cases hm : m = 0
          · subst hm; simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
            by_cases hm1 : m 1 = 0
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h)]
              have hm0 : m 0 ≠ 0 := fun h0 ↦ hm (by ext i; fin_cases i <;> simp [h0, hm1])
              simp [PowerSeries.coeff_one, hm0]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1)]
        | succ k ih => rw [pow_succ, pow_succ, ih, ← embedX0_mul]
      rw [hpow, coeff_X0_pow_mul']
      split_ifs with hle
      · rw [coeff_embedX0]
        have hsub1 : (e - Finsupp.single (0 : Fin 2) (d 0)) 1 ≠ 0 := by simp [he1]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsub1), smul_zero]
      · rw [smul_zero]
  have hmul : embedX0 (evalCurve (f * g) φ) = embedX0 (evalCurve f φ * evalCurve g φ) := by
    rw [embedX0_mul, h1, h1, h1, ← substAlgHom_apply (hasSubst_curve hφ), map_mul,
      substAlgHom_apply, substAlgHom_apply]
  ext n
  have h := congr_arg (coeff (Finsupp.single 0 n)) hmul
  simpa [coeff_embedX0] using h

/-- If `f ∈ ℂ[[x, y]]` vanishes on the formal curve `y = φ(x)` (`φ(0) = 0`), then
`y - φ(x)` divides `f` in `ℂ[[x, y]]`. -/
theorem dvd_X1_sub_embedX0_of_evalCurve_eq_zero {f : MvPowerSeries (Fin 2) ℂ}
    {φ : PowerSeries ℂ} (hφ : PowerSeries.constantCoeff φ = 0)
    (heval : evalCurve f φ = 0) :
    (X 1 - embedX0 φ) ∣ f := by
  have hW : IsWeierstrassPoly (Polynomial.X - Polynomial.C φ) 1 := isWeierstrassPoly_X_sub_C hφ
  have hreg : IsYRegular (X 1 - embedX0 φ) 1 := by
    rw [← polyToMvPS_X_sub_C]
    exact isYRegular_of_isWeierstrassPoly hW
  obtain ⟨q, r, hdiv, hr_deg⟩ := weierstrass_division hreg f
  let r₀ : PowerSeries ℂ := sliceX r 0
  -- Actually `r` has `y`-degree `< 1`, so `r = embedX0 (PowerSeries.mk fun i ↦ coeff (single 0 i) r)`.
  let r_ps : PowerSeries ℂ := PowerSeries.mk fun i ↦ coeff (Finsupp.single 0 i) r
  have hr_eq : r = embedX0 r_ps := by
    ext e
    rw [coeff_embedX0]
    by_cases he1 : e 1 = 0
    · simp only [he1, ↓reduceIte, r_ps, PowerSeries.coeff_mk]
      have heq : e = Finsupp.single 0 (e 0) := by ext i; fin_cases i <;> simp [he1]
      rw [← heq]
    · simp only [he1, ↓reduceIte]
      exact hr_deg e (by omega)
  have hr_zero : r_ps = 0 := by
    have h1 := congr_arg (fun g ↦ evalCurve g φ) hdiv
    rw [heval, evalCurve_add _ _ hφ, evalCurve_mul _ _ hφ, evalCurve_sub _ _ hφ,
      evalCurve_X1 φ hφ, evalCurve_embedX0 φ φ hφ, sub_self, mul_zero, zero_add,
      hr_eq, evalCurve_embedX0 r_ps φ hφ] at h1
    exact h1.symm
  refine ⟨q, ?_⟩
  rw [hdiv, hr_eq, hr_zero]
  have hem0 : embedX0 0 = 0 := by ext e; simp [coeff_embedX0]
  rw [hem0, add_zero, mul_comm]

/-- **Prime Formal Separatrix from Unit `B`**: If `A, B ∈ ℂ[[x, y]]` with `constantCoeff B ≠ 0`,
then there exists `φ ∈ x ℂ[[x]]` such that `p := X 1 - embedX0 φ` is a **prime** formal
separatrix of `A dx + B dy` at `(0, 0)`. -/
theorem exists_formal_separatrix_of_unit_B (A B : MvPowerSeries (Fin 2) ℂ)
    (hB0 : constantCoeff B ≠ 0) :
    ∃ φ : PowerSeries ℂ,
      PowerSeries.constantCoeff φ = 0 ∧
      Prime (X 1 - embedX0 φ) ∧
      (X 1 - embedX0 φ) ∣ (A * psDeriv 1 (X 1 - embedX0 φ) - B * psDeriv 0 (X 1 - embedX0 φ)) := by
  obtain ⟨φ, hφ0, hode⟩ := exists_formal_frobenius A B hB0
  refine ⟨φ, hφ0, ?_, ?_⟩
  · rw [← polyToMvPS_X_sub_C]
    refine prime_polyToMvPS_of_isWeierstrassPoly (isWeierstrassPoly_X_sub_C hφ0) le_rfl ?_
    have hnotunit : ¬ IsUnit (Polynomial.X - Polynomial.C φ : Polynomial (PowerSeries ℂ)) := fun hu ↦ by
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at h0
      exact one_ne_zero h0
    refine ⟨Polynomial.X_sub_C_ne_zero φ, hnotunit, ?_⟩
    intro P Q hdvd
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_mul] at hdvd
    rcases mul_eq_zero.mp hdvd with hP | hQ
    · exact Or.inl (Polynomial.dvd_iff_isRoot.mpr hP)
    · exact Or.inr (Polynomial.dvd_iff_isRoot.mpr hQ)
  · apply dvd_X1_sub_embedX0_of_evalCurve_eq_zero hφ0
    have hX1d : psDeriv 1 (X 1 : MvPowerSeries (Fin 2) ℂ) = 1 := by
      ext e; rw [coeff_psDeriv, coeff_X_eq, coeff_one]; by_cases h : e = 0 <;> simp [h]
    rw [psDeriv_sub, psDeriv_sub, hX1d, psDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      psDeriv1_embedX0, psDeriv0_embedX0, sub_zero, zero_sub, mul_one, mul_neg, sub_neg_eq_add]
    rw [evalCurve_add _ _ hφ0, evalCurve_mul _ _ hφ0, evalCurve_embedX0 _ _ hφ0]
    exact hode


/-! ## 6. Shifted Blow-Up Substitution `blowXC` and Non-Vanishing Tangent Cone -/

/-- Shifted blow-up substitution `(x, y) ↦ (x, x (c + y))` in `ℂ[[x, y]]`. -/
noncomputable def blowXC (c : ℂ) : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
  ![X 0, X 0 * (C c + X 1)]

lemma hasSubst_blowXC (c : ℂ) : HasSubst (blowXC c) :=
  hasSubst_of_constantCoeff_zero fun j ↦ by
    fin_cases j
    · exact constantCoeff_X 0
    · simp [blowXC, map_mul, constantCoeff_X]

lemma coeff_C_add_X1_pow_eq_zero_of_ne (c : ℂ) (m : ℕ) {a : Fin 2 →₀ ℕ} (ha : a 0 ≠ 0) :
    coeff a ((C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ m) = 0 := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero, coeff_one]
    have hne : a ≠ 0 := fun h ↦ ha (by rw [h]; simp)
    rw [ite_eq_right hne]
  | succ m ih =>
    rw [pow_succ, mul_add, map_add, coeff_mul_C, coeff_mul_X_eq]
    rw [ih ha, zero_mul, zero_add]
    split_ifs with hle
    · exact ih (by simp [ha])
    · rfl

lemma coeff_X0_pow_mul_C_add_X1_pow (c : ℂ) (k m : ℕ) (e : Fin 2 →₀ ℕ) :
    coeff e (X 0 ^ k * (C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ m) =
      if e 0 = k then coeff (Finsupp.single 1 (e 1)) ((C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ m)
      else 0 := by
  rw [coeff_X0_pow_mul']
  by_cases he0 : e 0 = k
  · simp only [he0, le_refl, ↓reduceIte]
    have hsub : e - Finsupp.single (0 : Fin 2) k = Finsupp.single 1 (e 1) := by
      ext i; fin_cases i <;> simp [he0]
    rw [hsub]
  · simp only [he0, ↓reduceIte]
    split_ifs with hle
    · exact coeff_C_add_X1_pow_eq_zero_of_ne c m (by simp; omega)
    · rfl

/-- Exact `X 0 ^ ν` factorization of `subst (blowXC c) g` when `g` vanishes in total degree `< ν`,
with constant term `MvPolynomial.eval ![1, c] (homogPart ν g)`. -/
theorem blowXC_factor (c : ℂ) {g : MvPowerSeries (Fin 2) ℂ} {ν : ℕ}
    (hg : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e g = 0) :
    ∃ g₁ : MvPowerSeries (Fin 2) ℂ,
      subst (blowXC c) g = X 0 ^ ν * g₁ ∧
      constantCoeff g₁ = MvPolynomial.eval ![1, c] (homogPart ν g) := by
  let g₁ : MvPowerSeries (Fin 2) ℂ :=
    fun e ↦ coeff (e + Finsupp.single 0 ν) (subst (blowXC c) g)
  have hprod : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun s m ↦ (blowXC c s) ^ m) =
        X 0 ^ (d 0 + d 1) * (C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ (d 1) := by
    intro d
    rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
    simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [pow_add]; ring
  refine ⟨g₁, ?_, ?_⟩
  · ext e
    rw [coeff_X0_pow_mul']
    split_ifs with hle
    · have hadd : e - Finsupp.single (0 : Fin 2) ν + Finsupp.single 0 ν = e := by
        ext i; fin_cases i <;> simp ; omega
      change coeff e (subst (blowXC c) g) =
        coeff (e - Finsupp.single (0 : Fin 2) ν + Finsupp.single 0 ν) (subst (blowXC c) g)
      rw [hadd]
    · rw [coeff_subst (hasSubst_blowXC c)]
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      by_cases hd : totalDeg d < ν
      · rw [hg d hd, zero_smul]
      · rw [hprod d, coeff_X0_pow_mul_C_add_X1_pow]
        have hne : e 0 ≠ d 0 + d 1 := by unfold totalDeg at hd; omega
        rw [ite_eq_right hne, smul_zero]
  · rw [← coeff_zero_eq_constantCoeff]
    change coeff (0 + Finsupp.single 0 ν) (subst (blowXC c) g) = _; rw [zero_add]
    rw [coeff_subst (hasSubst_blowXC c)]
    let S : Finset (Fin 2 →₀ ℕ) :=
      (Finset.range (ν + 1)).image (fun i ↦ Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (ν - i))
    rw [finsum_eq_sum_of_support_subset _ (s := S) (by
      intro d hd
      rw [Function.mem_support] at hd
      rw [hprod d, coeff_X0_pow_mul_C_add_X1_pow] at hd
      have hdeg : d 0 + d 1 = ν := by
        by_contra hne
        have hne' : (Finsupp.single (0 : Fin 2) ν) 0 ≠ d 0 + d 1 := by simp; omega
        simp at hd
        exact hne hd.1.symm
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨d 0, Finset.mem_range.mpr (by omega), ?_⟩
      ext i; fin_cases i <;> simp ; omega)]
    rw [Finset.sum_image (by
      intro i _ j _ hEq
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
      simpa using this)]
    unfold homogPart
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ ν := by rw [Finset.mem_range] at hi; omega
    set d : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (ν - i)
    have hd0 : d 0 = i := by simp [d]
    have hd1 : d 1 = ν - i := by simp [d]
    rw [hprod d, coeff_X0_pow_mul_C_add_X1_pow]
    have hsum : d 0 + d 1 = ν := by omega
    have hs0 : (Finsupp.single (0 : Fin 2) ν) 0 = d 0 + d 1 := by simp [hsum]
    have hs1 : (Finsupp.single (0 : Fin 2) ν) 1 = 0 := by simp
    rw [ite_eq_left hs0, hs1, Finsupp.single_zero, coeff_zero_eq_constantCoeff, map_pow, map_add,
      constantCoeff_C, constantCoeff_X, add_zero, smul_eq_mul, MvPolynomial.eval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp [hd0, hd1]

lemma evalCurve_C (a : ℂ) {φ : PowerSeries ℂ} (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (C a) φ = PowerSeries.C a := by
  have h1 : C a = embedX0 (PowerSeries.C a) := by
    ext e
    rw [coeff_C, coeff_embedX0]
    by_cases he : e = 0
    · subst he; simp
    · rw [ite_eq_right he]
      by_cases he1 : e 1 = 0
      · simp only [he1, ↓reduceIte, PowerSeries.coeff_C]
        have he0 : e 0 ≠ 0 := fun h0 ↦ he (by ext i; fin_cases i <;> simp [h0, he1])
        simp [he0]
      · simp [he1]
  rw [h1, evalCurve_embedX0 _ _ hφ]

lemma evalCurve_X0 {φ : PowerSeries ℂ} (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (X 0) φ = PowerSeries.X := by
  have h1 : (X 0 : MvPowerSeries (Fin 2) ℂ) = embedX0 PowerSeries.X := by
    ext e
    rw [coeff_X, coeff_embedX0]
    by_cases he1 : e 1 = 0
    · simp only [he1, ↓reduceIte, PowerSeries.coeff_X]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; rw [h1]; simp
      · exfalso; apply h1; ext i; fin_cases i <;> simp [he1, h2]
      · rfl
    · simp only [he1, ↓reduceIte]
      have hne : e ≠ Finsupp.single 0 1 := fun h ↦ he1 (by rw [h]; simp)
      rw [ite_eq_right hne]
  rw [h1, evalCurve_embedX0 _ _ hφ]

lemma evalCurve_pow (f : MvPowerSeries (Fin 2) ℂ) (k : ℕ) {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (f ^ k) φ = (evalCurve f φ) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← map_one C, evalCurve_C 1 hφ, map_one]
  | succ k ih => rw [pow_succ, pow_succ, evalCurve_mul _ _ hφ, ih]

/-- Functoriality of curve evaluation under the shifted blow-up `blowXC c`:
evaluating `subst (blowXC c) g` along `y = φ(x)` equals evaluating `g` along `y = x(c + φ(x))`. -/
theorem evalCurve_subst_blowXC (c : ℂ) (g : MvPowerSeries (Fin 2) ℂ) {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (subst (blowXC c) g) φ = evalCurve g (PowerSeries.X * (PowerSeries.C c + φ)) := by
  let ψ : PowerSeries ℂ := PowerSeries.X * (PowerSeries.C c + φ)
  have hψ : PowerSeries.constantCoeff ψ = 0 := by
    simp [ψ, map_mul, PowerSeries.constantCoeff_X]
  ext n
  -- Split `g = g_lo + g_hi` where `g_lo` is a finite sum of monomials of degree `≤ n`
  -- and `g_hi` vanishes in all total degrees `< n + 1`.
  let S : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let g_lo : MvPowerSeries (Fin 2) ℂ :=
    ∑ p ∈ S, C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) *
      X 0 ^ p.1 * X 1 ^ p.2
  let g_hi : MvPowerSeries (Fin 2) ℂ := g - g_lo
  have hg_hi_zero : ∀ e : Fin 2 →₀ ℕ, totalDeg e < n + 1 → coeff e g_hi = 0 := by
    intro e he
    have he0 : e 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by unfold totalDeg at he; omega)
    have he1 : e 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by unfold totalDeg at he; omega)
    have hmem : (e 0, e 1) ∈ S := Finset.mem_product.mpr ⟨he0, he1⟩
    have hlo_e : coeff e g_lo = coeff e g := by
      simp only [g_lo, map_sum]
      rw [Finset.sum_eq_single (e 0, e 1)]
      · rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
        have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
          ext i; fin_cases i <;> simp
        rw [hfmt]; simp
      · intro p _ hne
        rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
        have hne' : e ≠ Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 := by
          intro hEq; apply hne
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
          simp at h0 h1; exact Prod.ext h0.symm h1.symm
        simp [hne']
      · intro hnot; exact absurd hmem hnot
    simp [g_hi, hlo_e]
  have hsplit : g = g_lo + g_hi := (add_sub_cancel g_lo g).symm
  have hsub_add : subst (blowXC c) g = subst (blowXC c) g_lo + subst (blowXC c) g_hi := by
    rw [hsplit, ← substAlgHom_apply (hasSubst_blowXC c), map_add, substAlgHom_apply,
      substAlgHom_apply]
  rw [hsub_add, evalCurve_add _ _ hφ]
  conv_rhs => rw [hsplit, evalCurve_add _ _ hψ]
  rw [map_add, map_add]
  -- 1. Agreement on the finite polynomial `g_lo`.
  have hlo_eq : evalCurve (subst (blowXC c) g_lo) φ = evalCurve g_lo ψ := by
    have hsum_eval : ∀ (T : Finset (ℕ × ℕ)) (F : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ),
        evalCurve (∑ p ∈ T, F p) φ = ∑ p ∈ T, evalCurve (F p) φ := by
      intro T F
      induction T using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        rw [← map_zero C, evalCurve_C 0 hφ, map_zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, evalCurve_add _ _ hφ, ih]
    have hsum_eval_ψ : ∀ (T : Finset (ℕ × ℕ)) (F : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ),
        evalCurve (∑ p ∈ T, F p) ψ = ∑ p ∈ T, evalCurve (F p) ψ := by
      intro T F
      induction T using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        rw [← map_zero C, evalCurve_C 0 hψ, map_zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, evalCurve_add _ _ hψ, ih]
    have hsub_sum : subst (blowXC c) g_lo =
        ∑ p ∈ S, subst (blowXC c)
          (C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) *
            X 0 ^ p.1 * X 1 ^ p.2) := by
      dsimp only [g_lo]
      rw [← substAlgHom_apply (hasSubst_blowXC c), map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ substAlgHom_apply _ _
    rw [hsub_sum, hsum_eval, hsum_eval_ψ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsb : subst (blowXC c)
        (C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) *
          X 0 ^ p.1 * X 1 ^ p.2) =
        C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) *
          X 0 ^ p.1 * (X 0 * (C c + X 1)) ^ p.2 := by
      rw [← substAlgHom_apply (hasSubst_blowXC c), map_mul, map_mul, map_pow, map_pow,
        show C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) = algebraMap ℂ _ _ from rfl,
        AlgHom.commutes, substAlgHom_X, substAlgHom_X]
      rfl
    rw [hsb]
    simp only [evalCurve_mul _ _ hφ, evalCurve_mul _ _ hψ, evalCurve_pow _ _ hφ,
      evalCurve_pow _ _ hψ, evalCurve_C _ hφ, evalCurve_C _ hψ, evalCurve_X0 hφ,
      evalCurve_X0 hψ, evalCurve_X1 _ hφ, evalCurve_X1 _ hψ, evalCurve_add _ _ hφ]
    rfl
  -- 2. Both high-order remainders vanish at coefficient `n`.
  have hhi_lhs : PowerSeries.coeff n (evalCurve (subst (blowXC c) g_hi) φ) = 0 := by
    obtain ⟨h₁, hh₁, _⟩ := blowXC_factor c hg_hi_zero
    rw [hh₁, evalCurve_mul _ _ hφ, evalCurve_pow _ _ hφ, evalCurve_X0 hφ,
      PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · omega
    · rfl
  have hhi_rhs : PowerSeries.coeff n (evalCurve g_hi ψ) = 0 := by
    rw [coeff_evalCurve, coeff_subst (hasSubst_curve hψ)]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    by_cases hd : totalDeg d < n + 1
    · rw [hg_hi_zero d hd, zero_smul]
    · rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hψ_eq : embedX0 ψ = X 0 * embedX0 (PowerSeries.C c + φ) := by
        dsimp only [ψ]
        rw [embedX0_mul]
        congr 1
        ext e; rw [coeff_embedX0, coeff_X]
        by_cases he1 : e 1 = 0
        · simp only [he1, ↓reduceIte, PowerSeries.coeff_X]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2; ext i; fin_cases i <;> simp [he1, h1]
          · exfalso; apply h1; rw [h2]; simp
          · rfl
        · simp only [he1, ↓reduceIte]
          have hne : e ≠ Finsupp.single 0 1 := fun h ↦ he1 (by rw [h]; simp)
          rw [ite_eq_right hne]
      rw [hψ_eq, mul_pow, ← mul_assoc, ← pow_add, coeff_X0_pow_mul']
      have hlt : ¬ (d 0 + d 1 ≤ (Finsupp.single (0 : Fin 2) n) 0) := by
        simp; unfold totalDeg at hd; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), smul_zero]
  rw [hlo_eq, hhi_lhs, hhi_rhs]

/-- **Non-Vanishing Tangent Cone for Non-Dicritical Germs**:
If `(A, B)` is a non-dicritical germ in `ℂ[[x, y]]` vanishing in total degree `< ν` with at least
one nonzero degree-`ν` form (`homogPart ν A ≠ 0 ∨ homogPart ν B ≠ 0`), then its tangent cone
`tangentCone A B ν = x A_ν + y B_ν` is nonzero. -/
theorem tangentCone_ne_zero_of_isNonDicriticalGerm {A B : MvPowerSeries (Fin 2) ℂ} {ν : ℕ}
    (hnd : IsNonDicriticalGerm A B)
    (hA_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e A = 0)
    (hB_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e B = 0)
    (hAB_ne : homogPart ν A ≠ 0 ∨ homogPart ν B ≠ 0) :
    tangentCone A B ν ≠ 0 := by
  intro htc0
  -- 1. `homogPart ν B ≠ 0`: if `B_ν = 0`, then `X 0 * A_ν = 0`, so `A_ν = 0`, contradiction.
  have hBν_ne : homogPart ν B ≠ 0 := by
    intro hB0
    have hA0 : homogPart ν A = 0 := by
      unfold tangentCone at htc0
      rw [hB0, mul_zero, add_zero] at htc0
      exact (mul_eq_zero.mp htc0).resolve_left (MvPolynomial.X_ne_zero (0 : Fin 2))
    exact hAB_ne.elim (· hA0) (· hB0)
  -- 2. The univariate polynomial `P_B(c) = eval ![1, c] (homogPart ν B)` is nonzero,
  --    so `S_good = {c : ℂ | eval ![1, c] (homogPart ν B) ≠ 0}` is infinite.
  let PB : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart ν B)
  have hPB_eval : ∀ c : ℂ, PB.eval c = MvPolynomial.eval ![1, c] (homogPart ν B) := by
    intro c
    dsimp only [PB]
    induction homogPart ν B using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
      fin_cases j <;> simp
  have hPB_ne : PB ≠ 0 := by
    intro h0
    apply hBν_ne
    ext e
    rw [AddMonoidAlgebra.coeff_zero, coeff_homogPart]
    split_ifs with he
    · have hcoeff : PB.coeff (e 1) = coeff e B := by
        dsimp only [PB]
        unfold homogPart
        rw [MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff]
        have he0_le : e 0 ≤ ν := by unfold totalDeg at he; omega
        rw [Finset.sum_eq_single (e 0)]
        · rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
            show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, add_zero, zero_add,
            Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hsub : ν - e 0 = e 1 := by unfold totalDeg at he; omega
          have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (ν - e 0) = e := by
            ext i; fin_cases i <;> simp ; omega
          rw [hfmt, hsub]; simp
        · intro i hi hne
          have hi_le : i ≤ ν := by rw [Finset.mem_range] at hi; omega
          rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
            show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, add_zero, zero_add,
            Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hne' : e 1 ≠ ν - i := by
            intro hEq; apply hne
            unfold totalDeg at he; omega
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [h0, Polynomial.coeff_zero] at hcoeff
      exact hcoeff.symm
    · rfl
  have hS_inf : Set.Infinite { c : ℂ | MvPolynomial.eval ![1, c] (homogPart ν B) ≠ 0 } := by
    have hfin : ({ c : ℂ | MvPolynomial.eval ![1, c] (homogPart ν B) = 0 }).Finite := by
      refine (PB.roots.toFinset.finite_toSet).subset fun c hc ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPB_ne,
        Polynomial.IsRoot, hPB_eval]
      exact hc
    exact (Set.Infinite.sdiff (Set.infinite_univ (α := ℂ)) hfin).mono fun c hc ↦ hc.2
  -- 3. `X 0 * A + X 1 * B` vanishes in total degree `< ν + 2`.
  have hXAB_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν + 2 → coeff e (X 0 * A + X 1 * B) = 0 := by
    intro e he
    rw [map_add, mul_comm (X 0) A, mul_comm (X 1) B, coeff_mul_X_eq, coeff_mul_X_eq]
    have hle_iff : ∀ j : Fin 2, Finsupp.single j 1 ≤ e ↔ j ∈ e.support := by
      intro j
      rw [Finsupp.mem_support_iff]
      constructor
      · intro h; have := h j; simp at this; omega
      · intro h i
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [hij]
    by_cases hlt : totalDeg e < ν + 1
    · split_ifs with h0 h1 h1
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        have he1 : 1 ≤ e 1 := by simpa using h1 1
        rw [hA_lo _ (by unfold totalDeg at hlt ⊢; simp; omega),
            hB_lo _ (by unfold totalDeg at hlt ⊢; simp; omega), add_zero]
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        rw [hA_lo _ (by unfold totalDeg at hlt ⊢; simp; omega), add_zero]
      · have he1 : 1 ≤ e 1 := by simpa using h1 1
        rw [hB_lo _ (by unfold totalDeg at hlt ⊢; simp; omega), zero_add]
      · rw [add_zero]
    · have heq : totalDeg e = ν + 1 := by omega
      have hc0 := congr_arg (fun P : MvPolynomial (Fin 2) ℂ ↦ P.coeff e) htc0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
      unfold tangentCone at hc0
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm (MvPolynomial.X 0), mul_comm (MvPolynomial.X 1),
        MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X'] at hc0
      simp only [coeff_homogPart, ← hle_iff] at hc0
      by_cases h0 : Finsupp.single (0 : Fin 2) 1 ≤ e <;>
        by_cases h1 : Finsupp.single (1 : Fin 2) 1 ≤ e
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        have he1 : 1 ≤ e 1 := by simpa using h1 1
        have htd0 : totalDeg (e - Finsupp.single 0 1) = ν := by
          unfold totalDeg at heq ⊢; simp; omega
        have htd1 : totalDeg (e - Finsupp.single 1 1) = ν := by
          unfold totalDeg at heq ⊢; simp; omega
        simpa [h0, h1, htd0, htd1] using hc0
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        have htd0 : totalDeg (e - Finsupp.single 0 1) = ν := by
          unfold totalDeg at heq ⊢; simp; omega
        simpa [h0, h1, htd0] using hc0
      · have he1 : 1 ≤ e 1 := by simpa using h1 1
        have htd1 : totalDeg (e - Finsupp.single 1 1) = ν := by
          unfold totalDeg at heq ⊢; simp; omega
        simpa [h0, h1, htd1] using hc0
      · simp [h0, h1]
  -- 4. For every `c` with `eval ![1, c] (homogPart ν B) ≠ 0`, construct a prime separatrix
  --    `p_c = X 1 - embedX0 (X * (C c + φ_c))` of `(A, B)`.
  have hex_sep : ∀ c : ℂ, MvPolynomial.eval ![1, c] (homogPart ν B) ≠ 0 →
      ∃ φ : PowerSeries ℂ,
        PowerSeries.constantCoeff φ = 0 ∧
        let ψ := PowerSeries.X * (PowerSeries.C c + φ)
        let p := X 1 - embedX0 ψ
        Irreducible p ∧ constantCoeff p = 0 ∧
        p ∣ (A * psDeriv 1 p - B * psDeriv 0 p) := by
    intro c hcB
    obtain ⟨A₁, hA₁, _⟩ := blowXC_factor c hA_lo
    obtain ⟨B₁, hB₁, hB₁0⟩ := blowXC_factor c hB_lo
    obtain ⟨H, hH, _⟩ := blowXC_factor c hXAB_lo
    have hrel : A₁ + (C c + X 1) * B₁ = X 0 * H := by
      have h1 : subst (blowXC c) (X 0 * A + X 1 * B) =
          X 0 ^ (ν + 1) * (A₁ + (C c + X 1) * B₁) := by
        rw [← substAlgHom_apply (hasSubst_blowXC c), map_add, map_mul, map_mul,
          substAlgHom_X, substAlgHom_X, substAlgHom_apply, substAlgHom_apply]
        rw [hA₁, hB₁]
        simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ]
        ring
      have h2 : X 0 ^ (ν + 1) * (A₁ + (C c + X 1) * B₁) = X 0 ^ (ν + 1) * (X 0 * H) := by
        rw [← h1, hH, pow_succ]; ring
      have hX0_ne : (X 0 : MvPowerSeries (Fin 2) ℂ) ≠ 0 := fun h0 ↦
        (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_arg (coeff (Finsupp.single (0 : Fin 2) 1)) h0)
      exact mul_left_cancel₀ (pow_ne_zero (ν + 1) hX0_ne) h2
    have hB₁_ne : constantCoeff B₁ ≠ 0 := by rw [hB₁0]; exact hcB
    obtain ⟨φ, hφ0, hode⟩ := exists_formal_frobenius H B₁ hB₁_ne
    let ψ : PowerSeries ℂ := PowerSeries.X * (PowerSeries.C c + φ)
    have hψ0 : PowerSeries.constantCoeff ψ = 0 := by
      simp [ψ, map_mul, PowerSeries.constantCoeff_X]
    refine ⟨φ, hφ0, ?_, ?_, ?_⟩
    · -- `X 1 - embedX0 ψ` is irreducible (even prime) via Weierstrass
      have hprime : Prime (X 1 - embedX0 ψ) := by
        rw [← polyToMvPS_X_sub_C]
        refine prime_polyToMvPS_of_isWeierstrassPoly (isWeierstrassPoly_X_sub_C hψ0) le_rfl ?_
        have hnotunit : ¬ IsUnit (Polynomial.X - Polynomial.C ψ : Polynomial (PowerSeries ℂ)) := fun hu ↦ by
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          rw [Polynomial.natDegree_X_sub_C] at h0
          exact one_ne_zero h0
        refine ⟨Polynomial.X_sub_C_ne_zero ψ, hnotunit, ?_⟩
        intro P Q hdvd
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_mul] at hdvd
        rcases mul_eq_zero.mp hdvd with hP | hQ
        · exact Or.inl (Polynomial.dvd_iff_isRoot.mpr hP)
        · exact Or.inr (Polynomial.dvd_iff_isRoot.mpr hQ)
      exact hprime.irreducible
    · simp [map_sub, constantCoeff_X, ← coeff_zero_eq_constantCoeff, coeff_embedX0,
        PowerSeries.coeff_zero_eq_constantCoeff]
    · apply dvd_X1_sub_embedX0_of_evalCurve_eq_zero hψ0
      have hX1d : psDeriv 1 (X 1 : MvPowerSeries (Fin 2) ℂ) = 1 := by
        ext e; rw [coeff_psDeriv, coeff_X_eq, coeff_one]; by_cases h : e = 0 <;> simp [h]
      rw [psDeriv_sub, psDeriv_sub, hX1d,
        psDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        psDeriv1_embedX0, psDeriv0_embedX0, sub_zero, zero_sub, mul_one, mul_neg, sub_neg_eq_add]
      rw [evalCurve_add _ _ hψ0, evalCurve_mul _ _ hψ0, evalCurve_embedX0 _ _ hψ0]
      have hA_ψ : evalCurve A ψ = PowerSeries.X ^ ν * evalCurve A₁ φ := by
        rw [← evalCurve_subst_blowXC c A hφ0, hA₁, evalCurve_mul _ _ hφ0,
          evalCurve_pow _ _ hφ0, evalCurve_X0 hφ0]
      have hB_ψ : evalCurve B ψ = PowerSeries.X ^ ν * evalCurve B₁ φ := by
        rw [← evalCurve_subst_blowXC c B hφ0, hB₁, evalCurve_mul _ _ hφ0,
          evalCurve_pow _ _ hφ0, evalCurve_X0 hφ0]
      have hderiv_ψ : psDeriv1D ψ =
          (PowerSeries.C c + φ) + PowerSeries.X * psDeriv1D φ := by
        dsimp only [ψ]
        rw [psDeriv1D_mul, psDeriv1D_X, one_mul,
          psDeriv1D_add, psDeriv1D_C, zero_add]
      have hrel_eval : evalCurve A₁ φ + (PowerSeries.C c + φ) * evalCurve B₁ φ =
          PowerSeries.X * evalCurve H φ := by
        have h := congr_arg (fun f ↦ evalCurve f φ) hrel
        rw [evalCurve_add _ _ hφ0, evalCurve_mul _ _ hφ0, evalCurve_add _ _ hφ0,
          evalCurve_C c hφ0, evalCurve_X1 φ hφ0, evalCurve_mul _ _ hφ0, evalCurve_X0 hφ0] at h
        exact h
      rw [hA_ψ, hB_ψ, hderiv_ψ]
      calc PowerSeries.X ^ ν * evalCurve A₁ φ +
            PowerSeries.X ^ ν * evalCurve B₁ φ *
              ((PowerSeries.C c + φ) + PowerSeries.X * psDeriv1D φ)
          = PowerSeries.X ^ ν *
              ((evalCurve A₁ φ + (PowerSeries.C c + φ) * evalCurve B₁ φ) +
                PowerSeries.X * (evalCurve B₁ φ * psDeriv1D φ)) := by ring
        _ = PowerSeries.X ^ ν *
              (PowerSeries.X * evalCurve H φ +
                PowerSeries.X * (evalCurve B₁ φ * psDeriv1D φ)) := by
            rw [hrel_eval]
        _ = PowerSeries.X ^ (ν + 1) *
              (evalCurve H φ + evalCurve B₁ φ * psDeriv1D φ) := by
            rw [pow_succ]; ring
        _ = 0 := by rw [hode, mul_zero]
  -- 5. Injectivity of `c ↦ Ideal.span {p_c}` contradicts finiteness `hnd`.
  let S_good := { c : ℂ | MvPolynomial.eval ![1, c] (homogPart ν B) ≠ 0 }
  let sepIdeals := { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
      ∃ g : MvPowerSeries (Fin 2) ℂ,
        Irreducible g ∧ constantCoeff g = 0 ∧
        g ∣ (A * psDeriv 1 g - B * psDeriv 0 g) ∧
        I = Ideal.span {g} }
  have hmap : ∀ c : S_good,
      ∃ φ : PowerSeries ℂ, PowerSeries.constantCoeff φ = 0 ∧
        Ideal.span {X 1 - embedX0 (PowerSeries.X * (PowerSeries.C c.1 + φ))} ∈ sepIdeals := by
    rintro ⟨c, hc⟩
    obtain ⟨φ, hφ0, hirr, h0, hdvd⟩ := hex_sep c hc
    exact ⟨φ, hφ0, _, hirr, h0, hdvd, rfl⟩
  choose φ_fn hφ_fn0 hφ_mem using hmap
  let f_inj : S_good → Ideal (MvPowerSeries (Fin 2) ℂ) :=
    fun c ↦ Ideal.span {X 1 - embedX0 (PowerSeries.X * (PowerSeries.C c.1 + φ_fn c))}
  have hf_inj : Function.Injective f_inj := by
    intro c₁ c₂ hEq
    have hmem : X 1 - embedX0 (PowerSeries.X * (PowerSeries.C c₂.1 + φ_fn c₂)) ∈
        Ideal.span {X 1 - embedX0 (PowerSeries.X * (PowerSeries.C c₁.1 + φ_fn c₁))} := by
      dsimp only [f_inj] at hEq; rw [hEq]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨u, hu⟩
    let ψ₁ := PowerSeries.X * (PowerSeries.C c₁.1 + φ_fn c₁)
    let ψ₂ := PowerSeries.X * (PowerSeries.C c₂.1 + φ_fn c₂)
    have hψ₁0 : PowerSeries.constantCoeff ψ₁ = 0 := by
      simp [ψ₁, map_mul, PowerSeries.constantCoeff_X]
    have hev := congr_arg (fun g ↦ evalCurve g ψ₁) hu
    rw [evalCurve_sub _ _ hψ₁0, evalCurve_X1 _ hψ₁0, evalCurve_embedX0 _ _ hψ₁0,
      evalCurve_mul _ _ hψ₁0, evalCurve_sub _ _ hψ₁0, evalCurve_X1 _ hψ₁0,
      evalCurve_embedX0 _ _ hψ₁0, sub_self, zero_mul] at hev
    have hψ_eq : ψ₁ = ψ₂ := sub_eq_zero.mp hev
    have hc1 := congr_arg (PowerSeries.coeff 1) hψ_eq
    have hcoeff1 : ∀ (c : ℂ) (φ : PowerSeries ℂ), PowerSeries.constantCoeff φ = 0 →
        PowerSeries.coeff 1 (PowerSeries.X * (PowerSeries.C c + φ)) = c := by
      intro c φ hφ
      rw [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_C, hφ, add_zero]
    rw [hcoeff1 c₁.1 (φ_fn c₁) (hφ_fn0 c₁), hcoeff1 c₂.1 (φ_fn c₂) (hφ_fn0 c₂)] at hc1
    exact Subtype.ext hc1
  have : Finite sepIdeals := Set.finite_coe_iff.mpr hnd
  have hfin_good : S_good.Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective (fun c : S_good ↦ (⟨f_inj c, hφ_mem c⟩ : sepIdeals))
      (fun c₁ c₂ h ↦ hf_inj (congr_arg Subtype.val h)))
  exact hS_inf hfin_good

end LogarithmicRigidity
