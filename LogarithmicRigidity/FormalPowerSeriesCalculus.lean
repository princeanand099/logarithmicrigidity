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
2. Total-degree vanishing lemmas and the formal chain rule `psDeriv_subst` for
   `MvPowerSeries.subst`.
3. Invariance of `IsNonDicriticalGerm` under unit scaling and invertible formal coordinate
   changes (`isNonDicriticalGerm_of_equiv`).
4. The axis-normal-form knockout theorem (`isNonDicriticalGerm_of_axis_normal_form`): if a
   germ has rectified form `X₁ (μ₂ + a₁) dx - X₀ (μ₁ + b₁) dy` with `s μ₁ ≠ r μ₂` for all
   `r, s ≥ 1`, then its only formal separatrix ideals are `(X₀)` and `(X₁)` (at most 2).
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-! ## 1. Basic `psDeriv` Derivation Rules -/

lemma coeff_psDeriv (i : Fin 2) (p : MvPowerSeries (Fin 2) ℂ) (n : Fin 2 →₀ ℕ) :
    coeff n (psDeriv i p) = ((n i + 1 : ℕ) : ℂ) * coeff (n + Finsupp.single i 1) p :=
  rfl

lemma coeff_X_eq (i : Fin 2) (e : Fin 2 →₀ ℕ) :
    coeff e (X i : MvPowerSeries (Fin 2) ℂ) = if e = Finsupp.single i 1 then 1 else 0 := by
  rw [← pow_one (X i : MvPowerSeries (Fin 2) ℂ), X_pow_eq, coeff_monomial]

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
    have hi := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) h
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

lemma psDeriv_C_mul (i : Fin 2) (c : ℂ) (p : MvPowerSeries (Fin 2) ℂ) :
    psDeriv i (C c * p) = C c * psDeriv i p := by
  ext n
  simp [coeff_psDeriv, coeff_C_mul]
  ring

lemma psDeriv_X (i j : Fin 2) :
    psDeriv i (X j) = if i = j then 1 else 0 := by
  ext n
  rw [coeff_psDeriv, coeff_X_eq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · have hne : n + Finsupp.single i 1 ≠ Finsupp.single i 1 := by
        intro h
        exact hn (add_right_cancel (b := Finsupp.single i 1) (by simpa using h))
      simp [hn, hne]
  · simp only [hij, ↓reduceIte, map_zero]
    have hne : n + Finsupp.single i 1 ≠ Finsupp.single j 1 := by
      intro h
      have hi := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) h
      simp [hij] at hi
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
  rw [coeff_psDeriv, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum]
  have hsplit :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + Finsupp.single i 1),
        ((n i + 1 : ℕ) : ℂ) * (coeff x.1 p * coeff x.2 q) =
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + Finsupp.single i 1),
        (((x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)).1 i : ℕ) : ℂ) * (coeff x.1 p * coeff x.2 q)) +
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + Finsupp.single i 1),
        (((x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)).2 i : ℕ) : ℂ) * (coeff x.1 p * coeff x.2 q)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hdeg : x.1 i + x.2 i = n i + 1 := by
      have h := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) hx
      simpa using h
    have hcast : ((n i + 1 : ℕ) : ℂ) = ((x.1 i : ℕ) : ℂ) + ((x.2 i : ℕ) : ℂ) := by
      exact_mod_cast hdeg.symm
    rw [hcast, add_mul]
  rw [hsplit]
  congr 1
  · rw [← Finset.sum_filter_of_ne (p := fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ x.1 i ≠ 0) (by
      intro x _ hne h0; simp [h0] at hne)]
    symm
    refine Finset.sum_nbij'
      (fun x ↦ (x.1 + Finsupp.single i 1, x.2))
      (fun x ↦ (x.1 - Finsupp.single i 1, x.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      refine ⟨?_, by simp⟩
      calc (x.1 + Finsupp.single i 1) + x.2 = (x.1 + x.2) + Finsupp.single i 1 := by abel
        _ = n + Finsupp.single i 1 := by rw [hx]
    · intro x hx
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext j
      have hj := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f j) hx.1
      by_cases hji : j = i
      · subst hji; simp at hj ⊢; omega
      · simpa [hji] using hj
    · intro x _
      ext j <;> simp
    · intro x hx
      rw [Finset.mem_filter] at hx
      ext j
      · by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
      · rfl
    · intro x _
      simp [coeff_psDeriv]
      ring
  · rw [← Finset.sum_filter_of_ne (p := fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ x.2 i ≠ 0) (by
      intro x _ hne h0; simp [h0] at hne)]
    symm
    refine Finset.sum_nbij'
      (fun x ↦ (x.1, x.2 + Finsupp.single i 1))
      (fun x ↦ (x.1, x.2 - Finsupp.single i 1))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      refine ⟨?_, by simp⟩
      calc x.1 + (x.2 + Finsupp.single i 1) = (x.1 + x.2) + Finsupp.single i 1 := by abel
        _ = n + Finsupp.single i 1 := by rw [hx]
    · intro x hx
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext j
      have hj := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f j) hx.1
      by_cases hji : j = i
      · subst hji; simp at hj ⊢; omega
      · simpa [hji] using hj
    · intro x _
      ext j <;> simp
    · intro x hx
      rw [Finset.mem_filter] at hx
      ext j
      · rfl
      · by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
    · intro x _
      simp [coeff_psDeriv]
      ring

/-- Power rule for `psDeriv`. -/
lemma psDeriv_pow (i : Fin 2) (p : MvPowerSeries (Fin 2) ℂ) (k : ℕ) :
    psDeriv i (p ^ k) = C (k : ℂ) * p ^ (k - 1) * psDeriv i p := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      rw [pow_succ, psDeriv_mul, ih]
      simp only [Nat.add_sub_cancel, Nat.cast_succ, map_add, map_one]
      rw [pow_succ]
      ring

/-! ## 2. Total-Degree Vanishing and Formal Chain Rule -/

/-- Total degree `e 0 + e 1` of a multi-index `e : Fin 2 →₀ ℕ`. -/
def totalDeg (e : Fin 2 →₀ ℕ) : ℕ := e 0 + e 1

lemma totalDeg_add (a b : Fin 2 →₀ ℕ) : totalDeg (a + b) = totalDeg a + totalDeg b := by
  simp only [totalDeg, Finsupp.add_apply]
  omega

lemma fin2_finsupp_eq (e : Fin 2 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
  ext i
  fin_cases i <;> simp

lemma fin2_finsupp_prod {R : Type*} [CommSemiring R] (d : Fin 2 →₀ ℕ) (f : Fin 2 → ℕ → R)
    (hf0 : ∀ i, f i 0 = 1) :
    d.prod f = f 0 (d 0) * f 1 (d 1) := by
  rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun i _ ↦ hf0 i)]
  exact Fin.prod_univ_two _

lemma coeff_mul_eq_zero_of_totalDeg_lt {f g : MvPowerSeries (Fin 2) ℂ} {k m : ℕ}
    (hf : ∀ a, totalDeg a < k → coeff a f = 0)
    (hg : ∀ b, totalDeg b < m → coeff b g = 0)
    {e : Fin 2 →₀ ℕ} (he : totalDeg e < k + m) :
    coeff e (f * g) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg e := by
    rw [← totalDeg_add, hx]
  by_cases h1 : totalDeg x.1 < k
  · rw [hf x.1 h1, zero_mul]
  · have h2 : totalDeg x.2 < m := by omega
    rw [hg x.2 h2, mul_zero]

lemma coeff_pow_eq_zero_of_constantCoeff_zero {f : MvPowerSeries (Fin 2) ℂ}
    (hf : constantCoeff f = 0) (k : ℕ) :
    ∀ e, totalDeg e < k → coeff e (f ^ k) = 0 := by
  induction k with
  | zero => intro e he; omega
  | succ m ih =>
    intro e he
    rw [pow_succ]
    refine coeff_mul_eq_zero_of_totalDeg_lt ih (fun b hb ↦ ?_) he
    have hb0 : b = 0 := by
      ext i
      fin_cases i <;> simp only [totalDeg] at hb <;> simp <;> omega
    subst hb0
    simpa [coeff_zero_eq_constantCoeff] using hf

lemma coeff_subst_monomial_eq_zero_of_totalDeg_lt (Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ)
    (hΦ : ∀ j, constantCoeff (Φ j) = 0) (d e : Fin 2 →₀ ℕ) (h : totalDeg e < totalDeg d) :
    coeff e (d.prod fun s m ↦ (Φ s) ^ m) = 0 := by
  rw [fin2_finsupp_prod d (fun s m ↦ (Φ s) ^ m) (fun _ ↦ pow_zero _)]
  exact coeff_mul_eq_zero_of_totalDeg_lt
    (coeff_pow_eq_zero_of_constantCoeff_zero (hΦ 0) (d 0))
    (coeff_pow_eq_zero_of_constantCoeff_zero (hΦ 1) (d 1)) h

/-- Finite polynomial truncation of `g ∈ ℂ[[x, y]]` keeping all exponents `(a, b)` with
`a ≤ N` and `b ≤ N`. -/
noncomputable def truncPS (N : ℕ) (g : MvPowerSeries (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
    C (coeff (Finsupp.single 0 a + Finsupp.single 1 b) g) * (X 0 ^ a * X 1 ^ b)

lemma coeff_X0_pow_mul_X1_pow (a b : ℕ) (e : Fin 2 →₀ ℕ) :
    coeff e ((X 0 : MvPowerSeries (Fin 2) ℂ) ^ a * X 1 ^ b) =
      if e = Finsupp.single 0 a + Finsupp.single 1 b then 1 else 0 := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul, coeff_monomial]

lemma coeff_truncPS (N : ℕ) (g : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    coeff e (truncPS N g) = if e 0 ≤ N ∧ e 1 ≤ N then coeff e g else 0 := by
  classical
  simp only [truncPS, map_sum, coeff_C_mul, coeff_X0_pow_mul_X1_pow, mul_ite, mul_one, mul_zero]
  have hiff : ∀ a b : ℕ,
      e = Finsupp.single 0 a + Finsupp.single 1 b ↔ a = e 0 ∧ b = e 1 := by
    intro a b
    constructor
    · intro h
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact fin2_finsupp_eq e
  simp_rw [hiff]
  by_cases h0 : e 0 ≤ N
  · by_cases h1 : e 1 ≤ N
    · simp only [h0, h1, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (e 0)]
      · rw [Finset.sum_eq_single (e 1)]
        · simp [← fin2_finsupp_eq]
        · intro b _ hb; simp [hb]
        · intro hmem; simp [Finset.mem_range] at hmem; omega
      · intro a _ ha
        refine Finset.sum_eq_zero ?_
        intro b _; simp [ha]
      · intro hmem; simp [Finset.mem_range] at hmem; omega
    · simp only [h0, h1, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero ?_
      intro a _
      refine Finset.sum_eq_zero ?_
      intro b hb
      rw [Finset.mem_range] at hb
      have : b ≠ e 1 := by omega
      simp [this]
  · simp only [h0, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero ?_
    intro a ha
    rw [Finset.mem_range] at ha
    have : a ≠ e 0 := by omega
    refine Finset.sum_eq_zero ?_
    intro b _; simp [this]

lemma coeff_truncPS_of_totalDeg_le {N : ℕ} {g : MvPowerSeries (Fin 2) ℂ} {e : Fin 2 →₀ ℕ}
    (he : totalDeg e ≤ N) :
    coeff e (truncPS N g) = coeff e g := by
  rw [coeff_truncPS]
  have h0 : e 0 ≤ N := by simp only [totalDeg] at he; omega
  have h1 : e 1 ≤ N := by simp only [totalDeg] at he; omega
  simp [h0, h1]

lemma coeff_subst_eq_of_coeff_eq {Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (hΦ : ∀ j, constantCoeff (Φ j) = 0) {f g : MvPowerSeries (Fin 2) ℂ} {e : Fin 2 →₀ ℕ}
    (hfg : ∀ d, totalDeg d ≤ totalDeg e → coeff d f = coeff d g) :
    coeff e (subst Φ f) = coeff e (subst Φ g) := by
  have hsub := hasSubst_of_constantCoeff_zero hΦ
  rw [coeff_subst hsub, coeff_subst hsub]
  refine finsum_congr ?_
  intro d
  by_cases hd : totalDeg d ≤ totalDeg e
  · rw [hfg d hd]
  · have hlt : totalDeg e < totalDeg d := by omega
    rw [coeff_subst_monomial_eq_zero_of_totalDeg_lt Φ hΦ d e hlt, smul_zero, smul_zero]

lemma coeff_subst_truncPS (Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ)
    (hΦ : ∀ j, constantCoeff (Φ j) = 0) (N : ℕ) (g : MvPowerSeries (Fin 2) ℂ)
    {e : Fin 2 →₀ ℕ} (he : totalDeg e ≤ N) :
    coeff e (subst Φ g) = coeff e (subst Φ (truncPS N g)) :=
  coeff_subst_eq_of_coeff_eq hΦ fun _ hd ↦
    (coeff_truncPS_of_totalDeg_le (le_trans hd he)).symm

lemma subst_truncPS (Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ)
    (hΦ : ∀ j, constantCoeff (Φ j) = 0) (N : ℕ) (g : MvPowerSeries (Fin 2) ℂ) :
    subst Φ (truncPS N g) =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        C (coeff (Finsupp.single 0 a + Finsupp.single 1 b) g) * (Φ 0 ^ a * Φ 1 ^ b) := by
  have hsub := hasSubst_of_constantCoeff_zero hΦ
  rw [← substAlgHom_apply hsub]
  simp only [truncPS, map_sum, map_mul, map_pow, substAlgHom_X]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  exact AlgHom.commutes (substAlgHom hsub) _

/-- Formal chain rule for `psDeriv` and `MvPowerSeries.subst`. -/
theorem psDeriv_subst (Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ)
    (hΦ : ∀ j, constantCoeff (Φ j) = 0) (i : Fin 2) (g : MvPowerSeries (Fin 2) ℂ) :
    psDeriv i (subst Φ g) =
      subst Φ (psDeriv 0 g) * psDeriv i (Φ 0) +
      subst Φ (psDeriv 1 g) * psDeriv i (Φ 1) := by
  classical
  ext n
  set N := totalDeg n + 1
  have hdeg_ni : totalDeg (n + Finsupp.single i 1) = N := by
    rw [totalDeg_add]
    fin_cases i <;> simp [totalDeg, N]
  have hL : coeff n (psDeriv i (subst Φ g)) = coeff n (psDeriv i (subst Φ (truncPS N g))) := by
    rw [coeff_psDeriv, coeff_psDeriv, coeff_subst_truncPS Φ hΦ N g (le_of_eq hdeg_ni)]
  have hR0 : coeff n (subst Φ (psDeriv 0 g) * psDeriv i (Φ 0)) =
      coeff n (subst Φ (psDeriv 0 (truncPS N g)) * psDeriv i (Φ 0)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx1 : totalDeg x.1 ≤ totalDeg n := by
      have := totalDeg_add x.1 x.2
      rw [hx] at this; omega
    congr 1
    refine coeff_subst_eq_of_coeff_eq hΦ fun d hd ↦ ?_
    rw [coeff_psDeriv, coeff_psDeriv]
    have hd0 : totalDeg (d + Finsupp.single 0 1) ≤ N := by
      rw [totalDeg_add]
      have hs : totalDeg (Finsupp.single (0 : Fin 2) 1) = 1 := by simp [totalDeg]
      rw [hs]; omega
    rw [coeff_truncPS_of_totalDeg_le hd0]
  have hR1 : coeff n (subst Φ (psDeriv 1 g) * psDeriv i (Φ 1)) =
      coeff n (subst Φ (psDeriv 1 (truncPS N g)) * psDeriv i (Φ 1)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx1 : totalDeg x.1 ≤ totalDeg n := by
      have := totalDeg_add x.1 x.2
      rw [hx] at this; omega
    congr 1
    refine coeff_subst_eq_of_coeff_eq hΦ fun d hd ↦ ?_
    rw [coeff_psDeriv, coeff_psDeriv]
    have hd1 : totalDeg (d + Finsupp.single 1 1) ≤ N := by
      rw [totalDeg_add]
      have hs : totalDeg (Finsupp.single (1 : Fin 2) 1) = 1 := by simp [totalDeg]
      rw [hs]; omega
    rw [coeff_truncPS_of_totalDeg_le hd1]
  rw [hL, map_add, hR0, hR1, ← map_add]
  congr 1
  have hsub := hasSubst_of_constantCoeff_zero hΦ
  rw [subst_truncPS Φ hΦ N g, psDeriv_finset_sum]
  have hterm : ∀ a b : ℕ,
      psDeriv i (C (coeff (Finsupp.single 0 a + Finsupp.single 1 b) g) * (Φ 0 ^ a * Φ 1 ^ b)) =
      substAlgHom hsub
        (psDeriv 0 (C (coeff (Finsupp.single 0 a + Finsupp.single 1 b) g) *
          (X 0 ^ a * X 1 ^ b))) * psDeriv i (Φ 0) +
      substAlgHom hsub
        (psDeriv 1 (C (coeff (Finsupp.single 0 a + Finsupp.single 1 b) g) *
          (X 0 ^ a * X 1 ^ b))) * psDeriv i (Φ 1) := by
    intro a b
    have hX0 : psDeriv 0 (X 0 : MvPowerSeries (Fin 2) ℂ) = 1 := by simp [psDeriv_X]
    have hX10 : psDeriv 0 (X 1 : MvPowerSeries (Fin 2) ℂ) = 0 := by simp [psDeriv_X]
    have hX01 : psDeriv 1 (X 0 : MvPowerSeries (Fin 2) ℂ) = 0 := by simp [psDeriv_X]
    have hX1 : psDeriv 1 (X 1 : MvPowerSeries (Fin 2) ℂ) = 1 := by simp [psDeriv_X]
    have hC : ∀ c : ℂ, substAlgHom hsub (C c) = C c := fun c ↦ AlgHom.commutes (substAlgHom hsub) c
    simp only [psDeriv_mul, psDeriv_C, psDeriv_pow, hX0, hX10, hX01, hX1,
      mul_one, mul_zero, zero_mul, add_zero, zero_add, map_mul, map_pow,
      substAlgHom_X, hC]
    ring
  simp_rw [psDeriv_finset_sum, hterm, Finset.sum_add_distrib]
  have hsum : ∀ j : Fin 2,
      subst Φ (psDeriv j (truncPS N g)) =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        substAlgHom hsub (psDeriv j
          (C (coeff (Finsupp.single 0 a + Finsupp.single 1 b) g) * (X 0 ^ a * X 1 ^ b))) := by
    intro j
    rw [← substAlgHom_apply hsub]
    simp only [truncPS, psDeriv_finset_sum, map_sum]
  rw [hsum 0, hsum 1, Finset.sum_mul, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_ <;> rw [Finset.sum_mul]

/-! ## 3. Invariance of `IsNonDicriticalGerm` Under Unit Scaling and Automorphisms -/

lemma isNonDicriticalGerm_of_unit_mul {u a b : MvPowerSeries (Fin 2) ℂ} (_hu : IsUnit u)
    (h : IsNonDicriticalGerm (u * a) (u * b)) :
    IsNonDicriticalGerm a b := by
  refine h.subset ?_
  rintro I ⟨g, hgirr, hg0, hdvd, rfl⟩
  refine ⟨g, hgirr, hg0, ?_, rfl⟩
  have hEq : u * a * psDeriv 1 g - u * b * psDeriv 0 g =
      u * (a * psDeriv 1 g - b * psDeriv 0 g) := by ring
  rw [hEq]
  exact dvd_mul_of_dvd_right hdvd u

lemma subst_self_eq (f : MvPowerSeries (Fin 2) ℂ) :
    subst (X (R := ℂ)) f = f := by
  have hX : HasSubst (X (σ := Fin 2) (R := ℂ)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ constantCoeff_X j
  ext n
  rw [coeff_subst hX]
  rw [finsum_eq_single _ n]
  · have hprod : (n.prod fun s m ↦ (X s : MvPowerSeries (Fin 2) ℂ) ^ m) = monomial n 1 := by
      rw [fin2_finsupp_prod n (fun s m ↦ (X s : MvPowerSeries (Fin 2) ℂ) ^ m)
        (fun _ ↦ pow_zero _), X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul,
        ← fin2_finsupp_eq n]
    rw [hprod, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    have hprod : (d.prod fun s m ↦ (X s : MvPowerSeries (Fin 2) ℂ) ^ m) = monomial d 1 := by
      rw [fin2_finsupp_prod d (fun s m ↦ (X s : MvPowerSeries (Fin 2) ℂ) ^ m)
        (fun _ ↦ pow_zero _), X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul,
        ← fin2_finsupp_eq d]
    rw [hprod, coeff_monomial_ne hd.symm, smul_zero]

lemma constantCoeff_subst_zero {Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (hΦ : ∀ j, constantCoeff (Φ j) = 0) {g : MvPowerSeries (Fin 2) ℂ}
    (hg : constantCoeff g = 0) :
    constantCoeff (subst Φ g) = 0 := by
  have hsub := hasSubst_of_constantCoeff_zero hΦ
  rw [← coeff_zero_eq_constantCoeff, coeff_subst hsub]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  by_cases hd : d = 0
  · subst hd
    rw [coeff_zero_eq_constantCoeff, hg, zero_smul]
  · have hpos : 0 < totalDeg d := by
      by_contra h0
      apply hd
      ext i; fin_cases i <;> simp only [totalDeg] at h0 <;> simp <;> omega
    have hzero : coeff 0 (d.prod fun s m ↦ (Φ s) ^ m) = 0 :=
      coeff_subst_monomial_eq_zero_of_totalDeg_lt Φ hΦ d 0 (by simpa [totalDeg] using hpos)
    rw [hzero, smul_zero]

/-- Invariance of `IsNonDicriticalGerm` under an invertible formal coordinate change `Φ`
with inverse `Ψ`. -/
theorem isNonDicriticalGerm_of_equiv
    (Φ Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ)
    (hΦ : ∀ j, constantCoeff (Φ j) = 0)
    (hΨ : ∀ j, constantCoeff (Ψ j) = 0)
    (hΨΦ : ∀ j, subst Ψ (Φ j) = X j)
    (hΦΨ : ∀ j, subst Φ (Ψ j) = X j)
    (a b : MvPowerSeries (Fin 2) ℂ)
    (hnd : IsNonDicriticalGerm
      (psDeriv 0 (Φ 0) * subst Φ a + psDeriv 0 (Φ 1) * subst Φ b)
      (psDeriv 1 (Φ 0) * subst Φ a + psDeriv 1 (Φ 1) * subst Φ b)) :
    IsNonDicriticalGerm a b := by
  have hsubΦ : HasSubst Φ := hasSubst_of_constantCoeff_zero hΦ
  have hsubΨ : HasSubst Ψ := hasSubst_of_constantCoeff_zero hΨ
  let fΦ : MvPowerSeries (Fin 2) ℂ →+* MvPowerSeries (Fin 2) ℂ :=
    (substAlgHom (R := ℂ) hsubΦ).toRingHom
  let fΨ : MvPowerSeries (Fin 2) ℂ →+* MvPowerSeries (Fin 2) ℂ :=
    (substAlgHom (R := ℂ) hsubΨ).toRingHom
  have hfΦ_apply : ∀ g, fΦ g = subst Φ g := fun g ↦ substAlgHom_apply hsubΦ g
  have hfΨ_apply : ∀ g, fΨ g = subst Ψ g := fun g ↦ substAlgHom_apply hsubΨ g
  have hleft : ∀ g, fΨ (fΦ g) = g := by
    intro g
    rw [hfΦ_apply, hfΨ_apply, subst_comp_subst_apply hsubΦ hsubΨ]
    have hfun : (fun s ↦ subst Ψ (Φ s)) = X := funext hΨΦ
    rw [hfun, subst_self_eq]
  have hright : ∀ g, fΦ (fΨ g) = g := by
    intro g
    rw [hfΨ_apply, hfΦ_apply, subst_comp_subst_apply hsubΨ hsubΦ]
    have hfun : (fun s ↦ subst Φ (Ψ s)) = X := funext hΦΨ
    rw [hfun, subst_self_eq]
  let e : MvPowerSeries (Fin 2) ℂ ≃+* MvPowerSeries (Fin 2) ℂ :=
    { fΦ with
      invFun := fΨ
      left_inv := hleft
      right_inv := hright }
  have he_apply : ∀ g, e g = subst Φ g := hfΦ_apply
  set J := psDeriv 0 (Φ 0) * psDeriv 1 (Φ 1) - psDeriv 0 (Φ 1) * psDeriv 1 (Φ 0)
  let S_ab := { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
    ∃ g : MvPowerSeries (Fin 2) ℂ,
      Irreducible g ∧ constantCoeff g = 0 ∧
      g ∣ (a * psDeriv 1 g - b * psDeriv 0 g) ∧ I = Ideal.span {g} }
  let S_ab' := { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
    ∃ g : MvPowerSeries (Fin 2) ℂ,
      Irreducible g ∧ constantCoeff g = 0 ∧
      g ∣ ((psDeriv 0 (Φ 0) * subst Φ a + psDeriv 0 (Φ 1) * subst Φ b) * psDeriv 1 g -
           (psDeriv 1 (Φ 0) * subst Φ a + psDeriv 1 (Φ 1) * subst Φ b) * psDeriv 0 g) ∧
      I = Ideal.span {g} }
  have hmap_inj : Set.InjOn (Ideal.map e.toRingHom) S_ab := by
    intro I₁ _ I₂ _ hEq
    have h1 := congr_arg (Ideal.map e.symm.toRingHom) hEq
    simpa [Ideal.map_map] using h1
  have hmap_sub : Ideal.map e.toRingHom '' S_ab ⊆ S_ab' := by
    rintro _ ⟨I, ⟨g, hgirr, hg0, ⟨k, hk⟩, rfl⟩, rfl⟩
    refine ⟨e g, ?_, ?_, ?_, ?_⟩
    · exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hgirr
    · rw [he_apply]; exact constantCoeff_subst_zero hΦ hg0
    · refine ⟨J * e k, ?_⟩
      have hchain0 := psDeriv_subst Φ hΦ 0 g
      have hchain1 := psDeriv_subst Φ hΦ 1 g
      have he_eq : e (a * psDeriv 1 g - b * psDeriv 0 g) = e (g * k) := congr_arg e hk
      rw [map_sub, map_mul, map_mul, map_mul] at he_eq
      simp only [he_apply] at he_eq
      rw [he_apply, he_apply, hchain0, hchain1]
      calc (psDeriv 0 (Φ 0) * subst Φ a + psDeriv 0 (Φ 1) * subst Φ b) *
            (subst Φ (psDeriv 0 g) * psDeriv 1 (Φ 0) + subst Φ (psDeriv 1 g) * psDeriv 1 (Φ 1)) -
          (psDeriv 1 (Φ 0) * subst Φ a + psDeriv 1 (Φ 1) * subst Φ b) *
            (subst Φ (psDeriv 0 g) * psDeriv 0 (Φ 0) + subst Φ (psDeriv 1 g) * psDeriv 0 (Φ 1))
          = J * (subst Φ a * subst Φ (psDeriv 1 g) - subst Φ b * subst Φ (psDeriv 0 g)) := by
            simp only [J]; ring
        _ = J * (subst Φ g * subst Φ k) := by rw [he_eq]
        _ = subst Φ g * (J * subst Φ k) := by ring
    · rw [Ideal.map_span, Set.image_singleton]
      rfl
  exact (hnd.subset hmap_sub).of_finite_image hmap_inj

/-! ## 4. Axis-Restriction Knockout (Axis Normal Form) -/

/-- Coefficient of `V^k` in `g(0, V)`. -/
noncomputable def evalU0 (g : MvPowerSeries (Fin 2) ℂ) (k : ℕ) : ℂ :=
  coeff (Finsupp.single 1 k) g

/-- Coefficient of `U^k` in `g(U, 0)`. -/
noncomputable def evalV0 (g : MvPowerSeries (Fin 2) ℂ) (k : ℕ) : ℂ :=
  coeff (Finsupp.single 0 k) g

lemma X0_dvd_iff (g : MvPowerSeries (Fin 2) ℂ) :
    (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g ↔ ∀ k : ℕ, evalU0 g k = 0 := by
  constructor
  · rintro ⟨h, rfl⟩ k
    simp only [evalU0]
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_X_eq]
    split_ifs with h1
    · exfalso
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
      rw [h1] at this
      simp at this
    · simp
  · intro h
    let q : MvPowerSeries (Fin 2) ℂ := fun n ↦ coeff (n + Finsupp.single 0 1) g
    refine ⟨q, ?_⟩
    ext n
    by_cases hn : n 0 = 0
    · have hneq : n = Finsupp.single 1 (n 1) := by
        ext i; fin_cases i <;> simp [hn]
      rw [hneq, coeff_mul]
      have h0 : coeff (Finsupp.single 1 (n 1)) g = 0 := h (n 1)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_X_eq]
      split_ifs with h1
      · exfalso
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
        rw [h1] at this
        simp at this
      · simp
    · rw [coeff_mul]
      rw [Finset.sum_eq_single (Finsupp.single 0 1, n - Finsupp.single 0 1)]
      · rw [coeff_X_eq]
        simp only [↓reduceIte, one_mul]
        have hadd : (n - Finsupp.single 0 1) + Finsupp.single 0 1 = n := by
          ext i; fin_cases i <;> simp; omega
        exact congr_arg (fun m ↦ coeff m g) hadd.symm
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_X_eq]
        split_ifs with h1
        · exfalso
          apply hne
          ext i
          · rw [h1]
          · have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) hx
            rw [h1] at this
            fin_cases i <;> simp at this ⊢ <;> omega
        · simp
      · intro hmem
        exfalso
        apply hmem
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext i; fin_cases i <;> simp; omega

lemma X1_dvd_iff (g : MvPowerSeries (Fin 2) ℂ) :
    (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ g ↔ ∀ k : ℕ, evalV0 g k = 0 := by
  constructor
  · rintro ⟨h, rfl⟩ k
    simp only [evalV0]
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_X_eq]
    split_ifs with h1
    · exfalso
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
      rw [h1] at this
      simp at this
    · simp
  · intro h
    let q : MvPowerSeries (Fin 2) ℂ := fun n ↦ coeff (n + Finsupp.single 1 1) g
    refine ⟨q, ?_⟩
    ext n
    by_cases hn : n 1 = 0
    · have hneq : n = Finsupp.single 0 (n 0) := by
        ext i; fin_cases i <;> simp [hn]
      rw [hneq, coeff_mul]
      have h0 : coeff (Finsupp.single 0 (n 0)) g = 0 := h (n 0)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_X_eq]
      split_ifs with h1
      · exfalso
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
        rw [h1] at this
        simp at this
      · simp
    · rw [coeff_mul]
      rw [Finset.sum_eq_single (Finsupp.single 1 1, n - Finsupp.single 1 1)]
      · rw [coeff_X_eq]
        simp only [↓reduceIte, one_mul]
        have hadd : (n - Finsupp.single 1 1) + Finsupp.single 1 1 = n := by
          ext i; fin_cases i <;> simp; omega
        exact congr_arg (fun m ↦ coeff m g) hadd.symm
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_X_eq]
        split_ifs with h1
        · exfalso
          apply hne
          ext i
          · rw [h1]
          · have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) hx
            rw [h1] at this
            fin_cases i <;> simp at this ⊢ <;> omega
        · simp
      · intro hmem
        exfalso
        apply hmem
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext i; fin_cases i <;> simp; omega

lemma evalU0_mul_min (f g : MvPowerSeries (Fin 2) ℂ) (r : ℕ)
    (hg : ∀ j < r, evalU0 g j = 0) :
    evalU0 (f * g) r = constantCoeff f * evalU0 g r := by
  classical
  simp only [evalU0, coeff_mul]
  rw [Finset.sum_eq_single (0, Finsupp.single 1 r)]
  · rw [coeff_zero_eq_constantCoeff]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx0 : x.1 0 = 0 ∧ x.2 0 = 0 := by
      have h := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx
      simp at h; omega
    have hx1 : x.1 1 + x.2 1 = r := by
      have h := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hx
      simpa using h
    have hx2_eq : x.2 = Finsupp.single 1 (x.2 1) := by
      ext i; fin_cases i <;> simp [hx0.2]
    by_cases hlt : x.2 1 < r
    · rw [hx2_eq]
      change coeff x.1 f * evalU0 g (x.2 1) = 0
      rw [hg (x.2 1) hlt, mul_zero]
    · exfalso
      apply hne
      have hx10 : x.1 1 = 0 := by omega
      have hx2r : x.2 1 = r := by omega
      ext i
      · fin_cases i <;> simp [hx0.1, hx10]
      · fin_cases i <;> simp [hx0.2, hx2r]
  · intro hmem
    exfalso; apply hmem; simp

lemma evalV0_mul_min (f g : MvPowerSeries (Fin 2) ℂ) (s : ℕ)
    (hg : ∀ j < s, evalV0 g j = 0) :
    evalV0 (f * g) s = constantCoeff f * evalV0 g s := by
  classical
  simp only [evalV0, coeff_mul]
  rw [Finset.sum_eq_single (0, Finsupp.single 0 s)]
  · rw [coeff_zero_eq_constantCoeff]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx1 : x.1 1 = 0 ∧ x.2 1 = 0 := by
      have h := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hx
      simp at h; omega
    have hx0 : x.1 0 + x.2 0 = s := by
      have h := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx
      simpa using h
    have hx2_eq : x.2 = Finsupp.single 0 (x.2 0) := by
      ext i; fin_cases i <;> simp [hx1.2]
    by_cases hlt : x.2 0 < s
    · rw [hx2_eq]
      change coeff x.1 f * evalV0 g (x.2 0) = 0
      rw [hg (x.2 0) hlt, mul_zero]
    · exfalso
      apply hne
      have hx10 : x.1 0 = 0 := by omega
      have hx2s : x.2 0 = s := by omega
      ext i
      · fin_cases i <;> simp [hx1.1, hx10]
      · fin_cases i <;> simp [hx1.2, hx2s]
  · intro hmem
    exfalso; apply hmem; simp

lemma evalU0_X1_mul (h : MvPowerSeries (Fin 2) ℂ) (r : ℕ) (hr : 1 ≤ r) :
    evalU0 (X 1 * h) r = evalU0 h (r - 1) := by
  classical
  simp only [evalU0, coeff_mul]
  rw [Finset.sum_eq_single (Finsupp.single 1 1, Finsupp.single 1 (r - 1))]
  · rw [coeff_X_eq]; simp
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_X_eq]
    split_ifs with h1
    · exfalso
      apply hne
      ext i
      · rw [h1]
      · have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m i) hx
        rw [h1] at this
        fin_cases i <;> simp at this ⊢ <;> omega
    · simp
  · intro hmem
    exfalso; apply hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i; fin_cases i <;> simp; omega

lemma evalV0_X0_mul (h : MvPowerSeries (Fin 2) ℂ) (s : ℕ) (hs : 1 ≤ s) :
    evalV0 (X 0 * h) s = evalV0 h (s - 1) := by
  classical
  simp only [evalV0, coeff_mul]
  rw [Finset.sum_eq_single (Finsupp.single 0 1, Finsupp.single 0 (s - 1))]
  · rw [coeff_X_eq]; simp
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_X_eq]
    split_ifs with h1
    · exfalso
      apply hne
      ext i
      · rw [h1]
      · have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m i) hx
        rw [h1] at this
        fin_cases i <;> simp at this ⊢ <;> omega
    · simp
  · intro hmem
    exfalso; apply hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i; fin_cases i <;> simp; omega

/-- **Axis-Normal-Form Non-Dicriticality Theorem**: If a local foliation germ has the
rectified form `a = X₁ (μ₂ + a₁)`, `b = -X₀ (μ₁ + b₁)` with `a₁(0, 0) = b₁(0, 0) = 0` and
no positive rational resonance (`s μ₁ ≠ r μ₂` for all `r, s ≥ 1`), then its only formal
separatrix ideals are `(X₀)` and `(X₁)`, so it is non-dicritical. -/
theorem isNonDicriticalGerm_of_axis_normal_form
    (μ₁ μ₂ : ℂ) (a₁ b₁ : MvPowerSeries (Fin 2) ℂ)
    (ha₁ : constantCoeff a₁ = 0) (hb₁ : constantCoeff b₁ = 0)
    (hres : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → (s : ℂ) * μ₁ ≠ (r : ℂ) * μ₂) :
    IsNonDicriticalGerm (X 1 * (C μ₂ + a₁)) (-(X 0 * (C μ₁ + b₁))) := by
  classical
  have hfin : ({Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℂ)},
      Ideal.span {(X 1 : MvPowerSeries (Fin 2) ℂ)}} : Set _).Finite := by
    simp
  refine hfin.subset ?_
  rintro I ⟨g, hgirr, hg0, ⟨k, hk⟩, rfl⟩
  by_cases h0 : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g
  · left
    rcases h0 with ⟨u, rfl⟩
    have hX0_nu : ¬ IsUnit (X 0 : MvPowerSeries (Fin 2) ℂ) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_X]
      exact not_isUnit_zero
    have hu : IsUnit u := (hgirr.isUnit_or_isUnit rfl).resolve_left hX0_nu
    exact Ideal.span_singleton_mul_right_unit hu (X 0)
  · by_cases h1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ g
    · right
      rcases h1 with ⟨u, rfl⟩
      have hX1_nu : ¬ IsUnit (X 1 : MvPowerSeries (Fin 2) ℂ) := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_X]
        exact not_isUnit_zero
      have hu : IsUnit u := (hgirr.isUnit_or_isUnit rfl).resolve_left hX1_nu
      exact Ideal.span_singleton_mul_right_unit hu (X 1)
    · exfalso
      have hexU : ∃ r : ℕ, evalU0 g r ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 ((X0_dvd_iff g).mpr h)
      have hexV : ∃ s : ℕ, evalV0 g s ≠ 0 := by
        by_contra h
        push Not at h
        exact h1 ((X1_dvd_iff g).mpr h)
      set r := Nat.find hexU
      set s := Nat.find hexV
      have hr_ne : evalU0 g r ≠ 0 := Nat.find_spec hexU
      have hs_ne : evalV0 g s ≠ 0 := Nat.find_spec hexV
      have hr_min : ∀ j < r, evalU0 g j = 0 := fun j hj ↦ by
        by_contra hne; exact Nat.find_min hexU hj hne
      have hs_min : ∀ j < s, evalV0 g j = 0 := fun j hj ↦ by
        by_contra hne; exact Nat.find_min hexV hj hne
      have hr_pos : 1 ≤ r := by
        by_contra hle
        have hr0 : r = 0 := by omega
        apply hr_ne
        rw [hr0]; simpa [evalU0, coeff_zero_eq_constantCoeff] using hg0
      have hs_pos : 1 ≤ s := by
        by_contra hle
        have hs0 : s = 0 := by omega
        apply hs_ne
        rw [hs0]; simpa [evalV0, coeff_zero_eq_constantCoeff] using hg0
      have hkU : constantCoeff k = (r : ℂ) * μ₂ := by
        have hEq := congr_arg (fun p ↦ evalU0 p r) hk
        have hX0_zero : evalU0 (-(X 0 * (C μ₁ + b₁)) * psDeriv 0 g) r = 0 := by
          have hdvd : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ -(X 0 * (C μ₁ + b₁)) * psDeriv 0 g :=
            ⟨-((C μ₁ + b₁) * psDeriv 0 g), by ring⟩
          exact (X0_dvd_iff _).mp hdvd r
        have hsub : evalU0 (X 1 * (C μ₂ + a₁) * psDeriv 1 g -
            -(X 0 * (C μ₁ + b₁)) * psDeriv 0 g) r =
            evalU0 (X 1 * ((C μ₂ + a₁) * psDeriv 1 g)) r := by
          have h1 : evalU0 (X 1 * (C μ₂ + a₁) * psDeriv 1 g -
              -(X 0 * (C μ₁ + b₁)) * psDeriv 0 g) r =
              evalU0 (X 1 * (C μ₂ + a₁) * psDeriv 1 g) r -
              evalU0 (-(X 0 * (C μ₁ + b₁)) * psDeriv 0 g) r := by
            simp [evalU0]
          rw [h1, hX0_zero, sub_zero, mul_assoc]
        rw [hsub, evalU0_X1_mul _ r hr_pos] at hEq
        have hderiv_min : ∀ j < r - 1, evalU0 (psDeriv 1 g) j = 0 := by
          intro j hj
          simp only [evalU0, coeff_psDeriv, Finsupp.single_apply, ↓reduceIte]
          have hadd : Finsupp.single (1 : Fin 2) j + Finsupp.single 1 1 =
              Finsupp.single 1 (j + 1) := by
            ext i; fin_cases i <;> simp
          rw [hadd]
          change ((j + 1 : ℕ) : ℂ) * evalU0 g (j + 1) = 0
          rw [hr_min (j + 1) (by omega), mul_zero]
        rw [evalU0_mul_min _ _ (r - 1) hderiv_min] at hEq
        have hgk : evalU0 (g * k) r = constantCoeff k * evalU0 g r := by
          rw [mul_comm]; exact evalU0_mul_min k g r hr_min
        rw [hgk] at hEq
        have hc : constantCoeff (C μ₂ + a₁) = μ₂ := by
          simp [map_add, constantCoeff_C, ha₁]
        have hdg : evalU0 (psDeriv 1 g) (r - 1) = (r : ℂ) * evalU0 g r := by
          simp only [evalU0, coeff_psDeriv, Finsupp.single_apply, ↓reduceIte]
          have hadd : Finsupp.single (1 : Fin 2) (r - 1) + Finsupp.single 1 1 =
              Finsupp.single 1 r := by
            ext i; fin_cases i <;> simp; omega
          have hr1 : r - 1 + 1 = r := by omega
          rw [hadd, hr1]
        rw [hc, hdg] at hEq
        have hmul : (constantCoeff k - (r : ℂ) * μ₂) * evalU0 g r = 0 := by
          linear_combination -hEq
        rcases mul_eq_zero.mp hmul with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hr_ne
      have hkV : constantCoeff k = (s : ℂ) * μ₁ := by
        have hEq := congr_arg (fun p ↦ evalV0 p s) hk
        have hX1_zero : evalV0 (X 1 * (C μ₂ + a₁) * psDeriv 1 g) s = 0 := by
          have hdvd : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ X 1 * (C μ₂ + a₁) * psDeriv 1 g :=
            ⟨(C μ₂ + a₁) * psDeriv 1 g, by ring⟩
          exact (X1_dvd_iff _).mp hdvd s
        have hsub : evalV0 (X 1 * (C μ₂ + a₁) * psDeriv 1 g -
            -(X 0 * (C μ₁ + b₁)) * psDeriv 0 g) s =
            evalV0 (X 0 * ((C μ₁ + b₁) * psDeriv 0 g)) s := by
          have h1 : X 1 * (C μ₂ + a₁) * psDeriv 1 g -
              -(X 0 * (C μ₁ + b₁)) * psDeriv 0 g =
              X 1 * (C μ₂ + a₁) * psDeriv 1 g +
              X 0 * ((C μ₁ + b₁) * psDeriv 0 g) := by ring
          rw [h1]
          have h2 : evalV0 (X 1 * (C μ₂ + a₁) * psDeriv 1 g +
              X 0 * ((C μ₁ + b₁) * psDeriv 0 g)) s =
              evalV0 (X 1 * (C μ₂ + a₁) * psDeriv 1 g) s +
              evalV0 (X 0 * ((C μ₁ + b₁) * psDeriv 0 g)) s := by
            simp [evalV0]
          rw [h2, hX1_zero, zero_add]
        rw [hsub, evalV0_X0_mul _ s hs_pos] at hEq
        have hderiv_min : ∀ j < s - 1, evalV0 (psDeriv 0 g) j = 0 := by
          intro j hj
          simp only [evalV0, coeff_psDeriv, Finsupp.single_apply, ↓reduceIte]
          have hadd : Finsupp.single (0 : Fin 2) j + Finsupp.single 0 1 =
              Finsupp.single 0 (j + 1) := by
            ext i; fin_cases i <;> simp
          rw [hadd]
          change ((j + 1 : ℕ) : ℂ) * evalV0 g (j + 1) = 0
          rw [hs_min (j + 1) (by omega), mul_zero]
        rw [evalV0_mul_min _ _ (s - 1) hderiv_min] at hEq
        have hgk : evalV0 (g * k) s = constantCoeff k * evalV0 g s := by
          rw [mul_comm]; exact evalV0_mul_min k g s hs_min
        rw [hgk] at hEq
        have hc : constantCoeff (C μ₁ + b₁) = μ₁ := by
          simp [map_add, constantCoeff_C, hb₁]
        have hdg : evalV0 (psDeriv 0 g) (s - 1) = (s : ℂ) * evalV0 g s := by
          simp only [evalV0, coeff_psDeriv, Finsupp.single_apply, ↓reduceIte]
          have hadd : Finsupp.single (0 : Fin 2) (s - 1) + Finsupp.single 0 1 =
              Finsupp.single 0 s := by
            ext i; fin_cases i <;> simp; omega
          have hs1 : s - 1 + 1 = s := by omega
          rw [hadd, hs1]
        rw [hc, hdg] at hEq
        have hmul : (constantCoeff k - (s : ℂ) * μ₁) * evalV0 g s = 0 := by
          linear_combination -hEq
        rcases mul_eq_zero.mp hmul with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hs_ne
      exact hres r s hr_pos hs_pos (hkV.symm.trans hkU)

end LogarithmicRigidity
