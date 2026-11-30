/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Preliminaries
import LogarithmicRigidity.FormalPowerSeriesCalculus

/-!
# Formal Separatrix Theorem and Complete Proof of Lemma 2.1

This module proves **Lemma 2.1 (`lemma_2_1_nondicritical_germ`)** completely unconditionally
on top of Mathlib `v4.35.0` with zero custom axioms:

1. **Eigenvalues & non-resonance**: Given a non-degenerate `2 × 2` Jacobian `J` with
   `τ = (tr J)² / det J ∉ [4, ∞)`, its eigenvalues `μ₁, μ₂ ∈ ℂ*` satisfy `s μ₁ ≠ r μ₂`
   for all `r, s ≥ 1` (hence `μ₁ ≠ μ₂` and `μ₁ - n μ₂ ≠ 0`, `μ₂ - n μ₁ ≠ 0` for all `n ≥ 2`).
2. **Linear diagonalization**: An explicit `M ∈ GL₂(ℂ)` conjugates the linear part to
   `diag(μ₁, μ₂)`.
3. **Formal separatrices**: Strong recursion constructs unique formal power series
   `φ(v) = ∑_{n ≥ 2} α_n v^n` and `ψ(u) = ∑_{n ≥ 2} β_n u^n` solving the formal invariance
   equations `P(φ(v), v) = φ'(v) Q(φ(v), v)` and `Q(u, ψ(u)) = ψ'(u) P(u, ψ(u))`.
4. **Rectification & axis-normal-form knockout**: Picard iteration builds the inverse formal
   automorphism `Φ` of `Ψ(u, v) = (u - φ(v), v - ψ(u))`, rectifying the germ to
   `X₁ (μ₂ + a₁) dx - X₀ (μ₁ + b₁) dy`, where `isNonDicriticalGerm_of_axis_normal_form`
   concludes that only `(X₀)` and `(X₁)` can be formal separatrix ideals.
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-! ## 1. Eigenvalues and Linear Diagonalization -/

lemma eigenvalues_of_nonDicriticalTau (p10 p01 q10 q01 : ℂ)
    (hdet : p10 * q01 - p01 * q10 ≠ 0)
    (htau : IsNonDicriticalTau (tauRatio (p10 + q01) (p10 * q01 - p01 * q10))) :
    ∃ μ₁ μ₂ : ℂ,
      μ₁ + μ₂ = p10 + q01 ∧
      μ₁ * μ₂ = p10 * q01 - p01 * q10 ∧
      μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧
      (∀ r s : ℕ, 1 ≤ r → 1 ≤ s → (s : ℂ) * μ₁ ≠ (r : ℂ) * μ₂) := by
  set tr := p10 + q01
  set det := p10 * q01 - p01 * q10
  set δ := Complex.sqrt (tr ^ 2 - 4 * det)
  refine ⟨(tr + δ) / 2, (tr - δ) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · have hδ : δ ^ 2 = tr ^ 2 - 4 * det := Complex.sq_sqrt (tr ^ 2 - 4 * det)
    linear_combination -hδ / 4
  · intro h0
    have hδ : δ ^ 2 = tr ^ 2 - 4 * det := Complex.sq_sqrt (tr ^ 2 - 4 * det)
    have hmul : (tr + δ) / 2 * ((tr - δ) / 2) = det := by linear_combination -hδ / 4
    rw [h0, zero_mul] at hmul
    exact hdet hmul.symm
  · intro h0
    have hδ : δ ^ 2 = tr ^ 2 - 4 * det := Complex.sq_sqrt (tr ^ 2 - 4 * det)
    have hmul : (tr + δ) / 2 * ((tr - δ) / 2) = det := by linear_combination -hδ / 4
    rw [h0, mul_zero] at hmul
    exact hdet hmul.symm
  · intro r s hr hs hEq
    have hδ : δ ^ 2 = tr ^ 2 - 4 * det := Complex.sq_sqrt (tr ^ 2 - 4 * det)
    have hsum : (tr + δ) / 2 + (tr - δ) / 2 = tr := by ring
    have hprod : (tr + δ) / 2 * ((tr - δ) / 2) = det := by linear_combination -hδ / 4
    have hμ₁ : (tr + δ) / 2 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact hdet hprod.symm
    have hμ₂ : (tr - δ) / 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod; exact hdet hprod.symm
    have hcrit := (lemma_2_1_tau_ratio_criterion _ _ hμ₁ hμ₂).2.2
    rw [hsum, hprod] at hcrit
    have hq_pos : (0 : ℚ) < (r : ℚ) / (s : ℚ) := by positivity
    apply hcrit htau ((r : ℚ) / (s : ℚ)) hq_pos
    have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    field_simp [hμ₂, hs_ne]
    linear_combination hEq

lemma linear_diag_exists (p10 p01 q10 q01 μ₁ μ₂ : ℂ)
    (hsum : μ₁ + μ₂ = p10 + q01)
    (hprod : μ₁ * μ₂ = p10 * q01 - p01 * q10)
    (hne : μ₁ ≠ μ₂) :
    ∃ M00 M01 M10 M11 : ℂ,
      M00 * M11 - M01 * M10 ≠ 0 ∧
      p10 * M00 + p01 * M10 = μ₁ * M00 ∧
      q10 * M00 + q01 * M10 = μ₁ * M10 ∧
      p10 * M01 + p01 * M11 = μ₂ * M01 ∧
      q10 * M01 + q01 * M11 = μ₂ * M11 := by
  by_cases hp01 : p01 ≠ 0
  · refine ⟨p01, p01, μ₁ - p10, μ₂ - p10, ?_, by ring, ?_, by ring, ?_⟩
    · have hfac : p01 * (μ₂ - p10) - p01 * (μ₁ - p10) = p01 * (μ₂ - μ₁) := by ring
      rw [hfac]
      exact mul_ne_zero hp01 (sub_ne_zero.mpr hne.symm)
    · linear_combination -hprod + μ₁ * hsum
    · linear_combination -hprod + μ₂ * hsum
  · push Not at hp01
    by_cases hq10 : q10 ≠ 0
    · refine ⟨μ₁ - q01, μ₂ - q01, q10, q10, ?_, ?_, by ring, ?_, by ring⟩
      · have hfac : (μ₁ - q01) * q10 - (μ₂ - q01) * q10 = (μ₁ - μ₂) * q10 := by ring
        rw [hfac]
        exact mul_ne_zero (sub_ne_zero.mpr hne) hq10
      · rw [hp01] at hprod ⊢; linear_combination -hprod + μ₁ * hsum
      · rw [hp01] at hprod ⊢; linear_combination -hprod + μ₂ * hsum
    · push Not at hq10
      have hfac : (p10 - μ₁) * (p10 - μ₂) = 0 := by
        rw [hp01, hq10] at hprod
        linear_combination hprod - p10 * hsum
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have hp : p10 = μ₁ := sub_eq_zero.mp h1
        have hq : q01 = μ₂ := by linear_combination -hsum + hp
        refine ⟨1, 0, 0, 1, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
          simp [hp01, hq10, hp, hq]
      · have hp : p10 = μ₂ := sub_eq_zero.mp h2
        have hq : q01 = μ₁ := by linear_combination -hsum + hp
        refine ⟨0, 1, 1, 0, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
          simp [hp01, hq10, hp, hq]

/-! ## 2. Higher-Order Substitution Agreement Lemmas -/

lemma coeff_pow_eq_of_lt {φ₁ φ₂ : MvPowerSeries (Fin 2) ℂ} {n : ℕ}
    (h1 : ∀ e, totalDeg e ≤ 1 → coeff e φ₁ = 0)
    (h2 : ∀ e, totalDeg e ≤ 1 → coeff e φ₂ = 0)
    (heq : ∀ e, totalDeg e < n → coeff e φ₁ = coeff e φ₂) :
    ∀ k : ℕ, 2 ≤ k → ∀ e, totalDeg e ≤ n → coeff e (φ₁ ^ k) = coeff e (φ₂ ^ k) := by
  classical
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    intro e he
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg e := by
      rw [← totalDeg_add, hx]
    by_cases hx2 : totalDeg x.2 ≤ 1
    · rw [h1 x.2 hx2, h2 x.2 hx2, mul_zero, mul_zero]
    · have hx1_lt : totalDeg x.1 < n := by omega
      have h10 : ∀ a, totalDeg a < 2 → coeff a φ₁ = 0 := fun a ha ↦ h1 a (by omega)
      have h20 : ∀ a, totalDeg a < 2 → coeff a φ₂ = 0 := fun a ha ↦ h2 a (by omega)
      by_cases hm : m = 1
      · subst hm
        simp only [pow_one]
        by_cases hx1 : totalDeg x.1 ≤ 1
        · rw [h1 x.1 hx1, h2 x.1 hx1, zero_mul, zero_mul]
        · have hx2_lt : totalDeg x.2 < n := by omega
          rw [heq x.1 hx1_lt, heq x.2 hx2_lt]
      · have hm2 : 2 ≤ m := by omega
        by_cases hx1 : totalDeg x.1 < 2
        · have hz1 : coeff x.1 (φ₁ ^ m) = 0 :=
            coeff_pow_eq_zero_of_constantCoeff_zero
              (by simpa [coeff_zero_eq_constantCoeff] using h1 0 (by simp [totalDeg])) m x.1
              (by omega)
          have hz2 : coeff x.1 (φ₂ ^ m) = 0 :=
            coeff_pow_eq_zero_of_constantCoeff_zero
              (by simpa [coeff_zero_eq_constantCoeff] using h2 0 (by simp [totalDeg])) m x.1
              (by omega)
          rw [hz1, hz2, zero_mul, zero_mul]
        · have hx2_lt : totalDeg x.2 < n := by omega
          rw [ih hm2 x.1 (le_of_lt hx1_lt), heq x.2 hx2_lt]

lemma coeff_subst_order_ge_two_eq {H φ₁ φ₂ : MvPowerSeries (Fin 2) ℂ} {n : ℕ}
    (hH : ∀ d, totalDeg d ≤ 1 → coeff d H = 0)
    (h1 : ∀ e, totalDeg e ≤ 1 → coeff e φ₁ = 0)
    (h2 : ∀ e, totalDeg e ≤ 1 → coeff e φ₂ = 0)
    (heq : ∀ e, totalDeg e < n → coeff e φ₁ = coeff e φ₂)
    {e : Fin 2 →₀ ℕ} (he : totalDeg e ≤ n) :
    coeff e (subst ![φ₁, X 1] H) = coeff e (subst ![φ₂, X 1] H) := by
  classical
  have hsub1 : HasSubst (![φ₁, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j
      · simpa [coeff_zero_eq_constantCoeff] using h1 0 (by simp [totalDeg])
      · exact constantCoeff_X 1
  have hsub2 : HasSubst (![φ₂, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j
      · simpa [coeff_zero_eq_constantCoeff] using h2 0 (by simp [totalDeg])
      · exact constantCoeff_X 1
  rw [coeff_subst hsub1, coeff_subst hsub2]
  refine finsum_congr fun d ↦ ?_
  by_cases hd : totalDeg d ≤ 1
  · rw [hH d hd, zero_smul, zero_smul]
  · congr 1
    rw [fin2_finsupp_prod d (fun s m ↦ (![φ₁, X 1] s) ^ m) (fun _ ↦ pow_zero _),
        fin2_finsupp_prod d (fun s m ↦ (![φ₂, X 1] s) ^ m) (fun _ ↦ pow_zero _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rcases Nat.lt_trichotomy (d 0) 1 with h0 | h0 | h0
    · have hd0 : d 0 = 0 := by omega
      rw [hd0, pow_zero, pow_zero]
    · rw [h0, pow_one, pow_one, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hd1 : 1 ≤ d 1 := by simp only [totalDeg] at hd; omega
      rw [X_pow_eq, coeff_monomial]
      split_ifs with hx2
      · subst hx2
        have hsum : totalDeg x.1 + d 1 = totalDeg e := by
          have := totalDeg_add x.1 (Finsupp.single 1 (d 1))
          rw [hx] at this
          simpa [totalDeg] using this
        have hx1_lt : totalDeg x.1 < n := by omega
        rw [heq x.1 hx1_lt]
      · simp
    · have hd0 : 2 ≤ d 0 := by omega
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg e := by
        rw [← totalDeg_add, hx]
      rw [coeff_pow_eq_of_lt h1 h2 heq (d 0) hd0 x.1 (by omega)]

lemma coeff_subst_order_ge_two_vanish {H : MvPowerSeries (Fin 2) ℂ}
    (hH : ∀ d, totalDeg d ≤ 1 → coeff d H = 0)
    (Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ) (hΦ : ∀ j, constantCoeff (Φ j) = 0)
    {e : Fin 2 →₀ ℕ} (he : totalDeg e ≤ 1) :
    coeff e (subst Φ H) = 0 := by
  have hsub := hasSubst_of_constantCoeff_zero hΦ
  rw [coeff_subst hsub]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  by_cases hd : totalDeg d ≤ 1
  · rw [hH d hd, zero_smul]
  · have hlt : totalDeg e < totalDeg d := by omega
    rw [coeff_subst_monomial_eq_zero_of_totalDeg_lt Φ hΦ d e hlt, smul_zero]

lemma coeff_subst_only_X1 {H φ : MvPowerSeries (Fin 2) ℂ}
    (hφ0 : constantCoeff φ = 0) (hφ_only : ∀ e, e 0 ≠ 0 → coeff e φ = 0)
    {e : Fin 2 →₀ ℕ} (he : e 0 ≠ 0) :
    coeff e (subst ![φ, X 1] H) = 0 := by
  classical
  have hsub : HasSubst (![φ, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j
      · exact hφ0
      · exact constantCoeff_X 1
  have hpow : ∀ k : ℕ, ∀ a : Fin 2 →₀ ℕ, a 0 ≠ 0 → coeff a (φ ^ k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro a ha
      rw [pow_zero, coeff_one]
      have hne : a ≠ 0 := fun h ↦ ha (by rw [h]; rfl)
      simp [hne]
    | succ m ih =>
      intro a ha
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
      simp at h0
      by_cases h1 : x.1 0 ≠ 0
      · rw [ih x.1 h1, zero_mul]
      · have h2 : x.2 0 ≠ 0 := by omega
        rw [hφ_only x.2 h2, mul_zero]
  rw [coeff_subst hsub]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  rw [fin2_finsupp_prod d (fun s m ↦ (![φ, X 1] s) ^ m) (fun _ ↦ pow_zero _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hz : coeff e (φ ^ d 0 * X 1 ^ d 1) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [X_pow_eq, coeff_monomial]
    split_ifs with hx2
    · subst hx2
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
      simp at h0
      rw [hpow (d 0) x.1 (by omega), zero_mul]
    · simp
  rw [hz, smul_zero]

/-! ## 3. Formal Separatrix Construction (`φ(v)` and `ψ(u)`) -/

/-- Build a formal power series depending only on `X 1` from a coefficient sequence `α : ℕ → ℂ`. -/
noncomputable def seriesOfV (α : ℕ → ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun e ↦ if e 0 = 0 then α (e 1) else 0

lemma coeff_seriesOfV (α : ℕ → ℂ) (e : Fin 2 →₀ ℕ) :
    coeff e (seriesOfV α) = if e 0 = 0 then α (e 1) else 0 :=
  rfl

/-- Construct the formal separatrix `φ(v) = ∑_{n ≥ 2} α_n v^n` solving
`P(φ(v), v) = φ'(v) Q(φ(v), v)` for a diagonalized germ without resonance `μ₁ = n μ₂`. -/
theorem exists_formal_separatrix_v (μ₁ μ₂ : ℂ)
    (hnores : ∀ n : ℕ, 2 ≤ n → μ₁ - (n : ℂ) * μ₂ ≠ 0)
    (P₂ Q₂ : MvPowerSeries (Fin 2) ℂ)
    (hP₂ : ∀ e, totalDeg e ≤ 1 → coeff e P₂ = 0)
    (hQ₂ : ∀ e, totalDeg e ≤ 1 → coeff e Q₂ = 0) :
    ∃ φ : MvPowerSeries (Fin 2) ℂ,
      (∀ e, e 0 ≠ 0 → coeff e φ = 0) ∧
      (∀ e, totalDeg e ≤ 1 → coeff e φ = 0) ∧
      subst ![φ, X 1] (C μ₁ * X 0 + P₂) =
        psDeriv 1 φ * subst ![φ, X 1] (C μ₂ * X 1 + Q₂) := by
  classical
  let α : ℕ → ℂ := Nat.strongRecOn (motive := fun _ ↦ ℂ) · fun n rec ↦
    if hn : n < 2 then 0
    else
      let φ_prev := seriesOfV (fun k ↦ if h : k < n then rec k h else 0)
      (coeff (Finsupp.single 1 n)
        (psDeriv 1 φ_prev * subst ![φ_prev, X 1] Q₂ - subst ![φ_prev, X 1] P₂)) /
      (μ₁ - (n : ℂ) * μ₂)
  have hα_eq : ∀ n, α n =
      if hn : n < 2 then 0
      else
        let φ_prev := seriesOfV (fun k ↦ if h : k < n then α k else 0)
        (coeff (Finsupp.single 1 n)
          (psDeriv 1 φ_prev * subst ![φ_prev, X 1] Q₂ - subst ![φ_prev, X 1] P₂)) /
        (μ₁ - (n : ℂ) * μ₂) := by
    intro n
    dsimp only [α]
    rw [Nat.strongRecOn_beta]
  have hα0 : α 0 = 0 := by rw [hα_eq]; simp
  have hα1 : α 1 = 0 := by rw [hα_eq]; simp
  let φ := seriesOfV α
  have hφ_only : ∀ e, e 0 ≠ 0 → coeff e φ = 0 := fun e he ↦ by simp [φ, coeff_seriesOfV, he]
  have hφ_ord : ∀ e, totalDeg e ≤ 1 → coeff e φ = 0 := by
    intro e he
    simp only [φ, coeff_seriesOfV]
    split_ifs with h0
    · have he1 : e 1 = 0 ∨ e 1 = 1 := by simp only [totalDeg] at he; omega
      rcases he1 with h | h <;> rw [h]
      · exact hα0
      · exact hα1
    · rfl
  have hφ0 : constantCoeff φ = 0 := by
    simpa [coeff_zero_eq_constantCoeff] using hφ_ord 0 (by simp [totalDeg])
  refine ⟨φ, hφ_only, hφ_ord, ?_⟩
  have hsubφ : HasSubst (![φ, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j
      · exact hφ0
      · exact constantCoeff_X 1
  have hLHS : subst ![φ, X 1] (C μ₁ * X 0 + P₂) = C μ₁ * φ + subst ![φ, X 1] P₂ := by
    change substAlgHom hsubφ (C μ₁ * X 0 + P₂) = _
    simp only [map_add, map_mul, substAlgHom_X, AlgHom.commutes, Matrix.cons_val_zero]
    rfl
  have hRHS : subst ![φ, X 1] (C μ₂ * X 1 + Q₂) = C μ₂ * X 1 + subst ![φ, X 1] Q₂ := by
    change substAlgHom hsubφ (C μ₂ * X 1 + Q₂) = _
    simp only [map_add, map_mul, substAlgHom_X, AlgHom.commutes,
      Matrix.cons_val_one, Matrix.head_cons]
    rfl
  rw [hLHS, hRHS, mul_add]
  ext e
  by_cases he0 : e 0 ≠ 0
  · have h1 : coeff e (C μ₁ * φ) = 0 := by rw [coeff_C_mul, hφ_only e he0, mul_zero]
    have h2 : coeff e (subst ![φ, X 1] P₂) = 0 := coeff_subst_only_X1 hφ0 hφ_only he0
    have h3 : coeff e (psDeriv 1 φ * (C μ₂ * X 1)) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_C_mul, coeff_X_eq]
      split_ifs with hx2
      · subst hx2
        have hx10 : x.1 0 ≠ 0 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
          simp at this; omega
        rw [coeff_psDeriv, hφ_only (x.1 + Finsupp.single 1 1) (by simpa using hx10),
          mul_zero, zero_mul]
      · simp
    have h4 : coeff e (psDeriv 1 φ * subst ![φ, X 1] Q₂) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
      simp at h0
      by_cases hx10 : x.1 0 ≠ 0
      · rw [coeff_psDeriv, hφ_only (x.1 + Finsupp.single 1 1) (by simpa using hx10),
          mul_zero, zero_mul]
      · have hx20 : x.2 0 ≠ 0 := by omega
        rw [coeff_subst_only_X1 hφ0 hφ_only hx20, mul_zero]
    rw [map_add, map_add, h1, h2, h3, h4]
  · push Not at he0
    have he_eq : e = Finsupp.single 1 (e 1) := by
      ext i; fin_cases i <;> simp [he0]
    rw [he_eq]
    set n := e 1
    by_cases hn : n < 2
    · have hdeg : totalDeg (Finsupp.single (1 : Fin 2) n) ≤ 1 := by
        simp only [totalDeg, Finsupp.single_apply]; omega
      have h1 : coeff (Finsupp.single 1 n) (C μ₁ * φ) = 0 := by
        rw [coeff_C_mul, hφ_ord _ hdeg, mul_zero]
      have h2 : coeff (Finsupp.single 1 n) (subst ![φ, X 1] P₂) = 0 :=
        coeff_subst_order_ge_two_vanish hP₂ ![φ, X 1]
          (fun j ↦ by fin_cases j <;> [exact hφ0; exact constantCoeff_X 1]) hdeg
      have h3 : coeff (Finsupp.single 1 n) (psDeriv 1 φ * (C μ₂ * X 1)) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_C_mul, coeff_X_eq]
        split_ifs with hx2
        · subst hx2
          have hsum := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
          simp at hsum
          have hx10 : x.1 0 = 0 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
            simp at this; omega
          have hx11 : x.1 1 = 0 := by omega
          have hdeg' : totalDeg (x.1 + Finsupp.single 1 1) ≤ 1 := by
            simp only [totalDeg, Finsupp.add_apply, Finsupp.single_apply]; omega
          rw [coeff_psDeriv, hφ_ord _ hdeg', mul_zero, zero_mul]
        · simp
      have h4 : coeff (Finsupp.single 1 n) (psDeriv 1 φ * subst ![φ, X 1] Q₂) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hsum : totalDeg x.1 + totalDeg x.2 = n := by
          have := totalDeg_add x.1 x.2
          rw [hx] at this; simpa [totalDeg] using this
        have hx2_deg : totalDeg x.2 ≤ 1 := by omega
        rw [coeff_subst_order_ge_two_vanish hQ₂ ![φ, X 1]
          (fun j ↦ by fin_cases j <;> [exact hφ0; exact constantCoeff_X 1]) hx2_deg, mul_zero]
      rw [map_add, map_add, h1, h2, h3, h4]
    · have hn2 : 2 ≤ n := by omega
      let φ_prev := seriesOfV (fun k ↦ if k < n then α k else 0)
      have hprev_ord : ∀ a, totalDeg a ≤ 1 → coeff a φ_prev = 0 := by
        intro a ha
        simp only [φ_prev, coeff_seriesOfV]
        split_ifs with h0 hlt
        · have ha1 : a 1 = 0 ∨ a 1 = 1 := by simp only [totalDeg] at ha; omega
          rcases ha1 with h | h <;> rw [h]
          · exact hα0
          · exact hα1
        · rfl
        · rfl
      have hprev_eq : ∀ a, totalDeg a < n → coeff a φ_prev = coeff a φ := by
        intro a ha
        simp only [φ_prev, φ, coeff_seriesOfV]
        split_ifs with h0 hlt
        · rfl
        · exfalso; simp only [totalDeg] at ha; omega
        · rfl
      have hP₂_eq : coeff (Finsupp.single 1 n) (subst ![φ_prev, X 1] P₂) =
          coeff (Finsupp.single 1 n) (subst ![φ, X 1] P₂) :=
        coeff_subst_order_ge_two_eq hP₂ hprev_ord hφ_ord hprev_eq
          (by simp [totalDeg])
      have hQ₂_mul_eq : coeff (Finsupp.single 1 n) (psDeriv 1 φ_prev * subst ![φ_prev, X 1] Q₂) =
          coeff (Finsupp.single 1 n) (psDeriv 1 φ * subst ![φ, X 1] Q₂) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hsum : totalDeg x.1 + totalDeg x.2 = n := by
          have := totalDeg_add x.1 x.2
          rw [hx] at this; simpa [totalDeg] using this
        by_cases hx2 : totalDeg x.2 ≤ 1
        · have hz1 : coeff x.2 (subst ![φ_prev, X 1] Q₂) = 0 :=
            coeff_subst_order_ge_two_vanish hQ₂ ![φ_prev, X 1]
              (fun j ↦ by
                fin_cases j
                · simpa [coeff_zero_eq_constantCoeff] using hprev_ord 0 (by simp [totalDeg])
                · exact constantCoeff_X 1) hx2
          have hz2 : coeff x.2 (subst ![φ, X 1] Q₂) = 0 :=
            coeff_subst_order_ge_two_vanish hQ₂ ![φ, X 1]
              (fun j ↦ by fin_cases j <;> [exact hφ0; exact constantCoeff_X 1]) hx2
          rw [hz1, hz2, mul_zero, mul_zero]
        · have hx1_deg : totalDeg (x.1 + Finsupp.single 1 1) < n := by
            rw [totalDeg_add]; simp only [totalDeg, Finsupp.single_apply]; omega
          rw [coeff_psDeriv, coeff_psDeriv, hprev_eq _ hx1_deg,
              coeff_subst_order_ge_two_eq hQ₂ hprev_ord hφ_ord hprev_eq (by omega)]
      have hα_spec := hα_eq n
      simp only [hn, ↓reduceDIte] at hα_spec
      have hmul_spec : (μ₁ - (n : ℂ) * μ₂) * α n =
          coeff (Finsupp.single 1 n) (psDeriv 1 φ * subst ![φ, X 1] Q₂) -
          coeff (Finsupp.single 1 n) (subst ![φ, X 1] P₂) := by
        rw [hα_spec, mul_div_cancel₀ _ (hnores n hn2)]
        rw [map_sub, hQ₂_mul_eq, hP₂_eq]
      have hlin_L : coeff (Finsupp.single 1 n) (C μ₁ * φ) = μ₁ * α n := by
        rw [coeff_C_mul]; simp [φ, coeff_seriesOfV]
      have hlin_R : coeff (Finsupp.single 1 n) (psDeriv 1 φ * (C μ₂ * X 1)) =
          (n : ℂ) * μ₂ * α n := by
        have hcomm : psDeriv 1 φ * (C μ₂ * X 1) = C μ₂ * (X 1 * psDeriv 1 φ) := by ring
        rw [hcomm, coeff_C_mul]
        change μ₂ * evalU0 (X 1 * psDeriv 1 φ) n = _
        rw [evalU0_X1_mul _ n (by omega)]
        simp only [evalU0, coeff_psDeriv, Finsupp.single_apply, ↓reduceIte]
        have hadd : Finsupp.single (1 : Fin 2) (n - 1) + Finsupp.single 1 1 =
            Finsupp.single 1 n := by
          ext i; fin_cases i <;> simp <;> omega
        have hn1 : n - 1 + 1 = n := by omega
        rw [hadd, hn1]
        simp only [φ, coeff_seriesOfV, Finsupp.single_apply, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_zero, ↓reduceIte]
        ring
      rw [map_add, map_add, hlin_L, hlin_R]
      linear_combination hmul_spec

/-! ## 4. Coordinate Swap and Symmetric Separatrix `ψ(u)` -/

/-- Swap coordinates `X 0 ↔ X 1` in `ℂ[[x, y]]`. -/
noncomputable def swapPS (f : MvPowerSeries (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  subst ![X 1, X 0] f

lemma hasSubst_swap : HasSubst (![X 1, X 0] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
  hasSubst_of_constantCoeff_zero fun j ↦ by fin_cases j <;> exact constantCoeff_X _

lemma swapPS_swapPS (f : MvPowerSeries (Fin 2) ℂ) : swapPS (swapPS f) = f := by
  simp only [swapPS]
  rw [subst_comp_subst_apply hasSubst_swap hasSubst_swap]
  have hfun : (fun s : Fin 2 ↦ subst ![X 1, X 0] (![X 1, X 0] s)) = X := by
    ext j
    fin_cases j <;> simp [subst_X hasSubst_swap]
  rw [hfun, subst_self_eq]

lemma coeff_swapPS (f : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    coeff e (swapPS f) = coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0)) f := by
  classical
  simp only [swapPS, coeff_subst hasSubst_swap]
  set e' := Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single 1 (e 0)
  rw [finsum_eq_single _ e']
  · rw [fin2_finsupp_prod e' (fun s m ↦ (![X 1, X 0] s) ^ m) (fun _ ↦ pow_zero _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, add_zero, zero_add]
    rw [mul_comm, coeff_X0_pow_mul_X1_pow, ← fin2_finsupp_eq e]
    simp
  · intro d hd
    rw [fin2_finsupp_prod d (fun s m ↦ (![X 1, X 0] s) ^ m) (fun _ ↦ pow_zero _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [mul_comm, coeff_X0_pow_mul_X1_pow]
    have hne : e ≠ Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0) := by
      intro hEq
      apply hd
      ext i
      have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hEq
      have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hEq
      fin_cases i <;> simp [e'] at h0 h1 ⊢ <;> omega
    simp [hne]

lemma psDeriv_swapPS_0 (f : MvPowerSeries (Fin 2) ℂ) :
    psDeriv 0 (swapPS f) = swapPS (psDeriv 1 f) := by
  have h0 : ∀ j : Fin 2, constantCoeff (![X 1, X 0] j : MvPowerSeries (Fin 2) ℂ) = 0 := by
    intro j; fin_cases j <;> exact constantCoeff_X _
  simp only [swapPS]
  rw [psDeriv_subst ![X 1, X 0] h0 0 f]
  simp [psDeriv_X]

/-- Symmetric formal separatrix `ψ(u) = ∑_{n ≥ 2} β_n u^n` solving
`Q(u, ψ(u)) = ψ'(u) P(u, ψ(u))`. -/
theorem exists_formal_separatrix_u (μ₁ μ₂ : ℂ)
    (hnores : ∀ n : ℕ, 2 ≤ n → μ₂ - (n : ℂ) * μ₁ ≠ 0)
    (P₂ Q₂ : MvPowerSeries (Fin 2) ℂ)
    (hP₂ : ∀ e, totalDeg e ≤ 1 → coeff e P₂ = 0)
    (hQ₂ : ∀ e, totalDeg e ≤ 1 → coeff e Q₂ = 0) :
    ∃ ψ : MvPowerSeries (Fin 2) ℂ,
      (∀ e, e 1 ≠ 0 → coeff e ψ = 0) ∧
      (∀ e, totalDeg e ≤ 1 → coeff e ψ = 0) ∧
      subst ![X 0, ψ] (C μ₂ * X 1 + Q₂) =
        psDeriv 0 ψ * subst ![X 0, ψ] (C μ₁ * X 0 + P₂) := by
  have hsw : ∀ (H : MvPowerSeries (Fin 2) ℂ),
      (∀ e, totalDeg e ≤ 1 → coeff e H = 0) →
      ∀ e, totalDeg e ≤ 1 → coeff e (swapPS H) = 0 := by
    intro H hH e he
    rw [coeff_swapPS]
    refine hH _ ?_
    simp only [totalDeg, Finsupp.add_apply, Finsupp.single_apply] at he ⊢
    omega
  obtain ⟨φ, hφ_only, hφ_ord, hφ_eq⟩ :=
    exists_formal_separatrix_v μ₂ μ₁ hnores (swapPS Q₂) (swapPS P₂)
      (hsw Q₂ hQ₂) (hsw P₂ hP₂)
  let ψ := swapPS φ
  refine ⟨ψ, ?_, hsw φ hφ_ord, ?_⟩
  · intro e he
    rw [coeff_swapPS]
    refine hφ_only _ ?_
    simp [he]
  · have hφ0 : constantCoeff φ = 0 := by
      simpa [coeff_zero_eq_constantCoeff] using hφ_ord 0 (by simp [totalDeg])
    have hψ0 : constantCoeff ψ = 0 := by
      simpa [coeff_zero_eq_constantCoeff] using hsw φ hφ_ord 0 (by simp [totalDeg])
    have hsub1 : HasSubst (![φ, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by fin_cases j <;> [exact hφ0; exact constantCoeff_X 1]
    have hsub2 : HasSubst (![X 0, ψ] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by fin_cases j <;> [exact constantCoeff_X 0; exact hψ0]
    have hEq := congr_arg swapPS hφ_eq
    have hswap_mul : swapPS (psDeriv 1 φ * subst ![φ, X 1] (C μ₁ * X 1 + swapPS P₂)) =
        swapPS (psDeriv 1 φ) * swapPS (subst ![φ, X 1] (C μ₁ * X 1 + swapPS P₂)) :=
      map_mul (substAlgHom (R := ℂ) hasSubst_swap) _ _
    rw [hswap_mul, ← psDeriv_swapPS_0 φ] at hEq
    have hcomp : ∀ H : MvPowerSeries (Fin 2) ℂ,
        swapPS (subst ![φ, X 1] (swapPS H)) = subst ![X 0, ψ] H := by
      intro H
      simp only [swapPS]
      rw [subst_comp_subst_apply hasSubst_swap hsub1,
          subst_comp_subst_apply (HasSubst.comp hsub1 hasSubst_swap) hasSubst_swap]
      congr 1
      ext j
      fin_cases j
      · simp [subst_X hsub1, subst_X hasSubst_swap]
      · simp [subst_X hsub1, ψ, swapPS]
    have hswap_Q : C μ₂ * X 0 + swapPS Q₂ = swapPS (C μ₂ * X 1 + Q₂) := by
      change _ = substAlgHom (R := ℂ) hasSubst_swap (C μ₂ * X 1 + Q₂)
      simp only [map_add, map_mul, substAlgHom_X, AlgHom.commutes,
        Matrix.cons_val_one, Matrix.head_cons]
      rfl
    have hswap_P : C μ₁ * X 1 + swapPS P₂ = swapPS (C μ₁ * X 0 + P₂) := by
      change _ = substAlgHom (R := ℂ) hasSubst_swap (C μ₁ * X 0 + P₂)
      simp only [map_add, map_mul, substAlgHom_X, AlgHom.commutes, Matrix.cons_val_zero]
      rfl
    rw [hswap_Q, hswap_P, hcomp, hcomp] at hEq
    exact hEq

/-! ## 5. Rectification Automorphism via Picard Iteration -/

lemma coeff_subst_both_order_ge_two {H : MvPowerSeries (Fin 2) ℂ}
    (hH : ∀ d, totalDeg d ≤ 1 → coeff d H = 0)
    {Φ₁ Φ₂ : Fin 2 → MvPowerSeries (Fin 2) ℂ} {d : ℕ}
    (h1 : ∀ j, constantCoeff (Φ₁ j) = 0)
    (h2 : ∀ j, constantCoeff (Φ₂ j) = 0)
    (heq : ∀ j e, totalDeg e ≤ d → coeff e (Φ₁ j) = coeff e (Φ₂ j))
    {e : Fin 2 →₀ ℕ} (he : totalDeg e ≤ d + 1) :
    coeff e (subst Φ₁ H) = coeff e (subst Φ₂ H) := by
  classical
  have hsub1 := hasSubst_of_constantCoeff_zero h1
  have hsub2 := hasSubst_of_constantCoeff_zero h2
  have hpow : ∀ j k : ℕ, 1 ≤ k → ∀ a, totalDeg a ≤ d + 1 →
      (k = 1 → totalDeg a ≤ d) → coeff a (Φ₁ j ^ k) = coeff a (Φ₂ j ^ k) := by
    intro j k hk
    induction k with
    | zero => omega
    | succ m ih =>
      intro a ha hm1
      cases m with
      | zero =>
        simp only [pow_one]
        exact heq j a (hm1 rfl)
      | succ r =>
        rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg a := by
          rw [← totalDeg_add, hx]
        by_cases hx2 : totalDeg x.2 = 0
        · have hx20 : x.2 = 0 := by
            ext i; fin_cases i <;> simp only [totalDeg] at hx2 <;> simp <;> omega
          subst hx20
          rw [coeff_zero_eq_constantCoeff, h1 j, h2 j, mul_zero, mul_zero]
        · have hx1_le : totalDeg x.1 ≤ d := by omega
          by_cases hx1 : totalDeg x.1 = 0
          · have hz1 : coeff x.1 (Φ₁ j ^ (r + 1)) = 0 :=
              coeff_pow_eq_zero_of_constantCoeff_zero (h1 j) (r + 1) x.1 (by omega)
            have hz2 : coeff x.1 (Φ₂ j ^ (r + 1)) = 0 :=
              coeff_pow_eq_zero_of_constantCoeff_zero (h2 j) (r + 1) x.1 (by omega)
            rw [hz1, hz2, zero_mul, zero_mul]
          · have hx2_le : totalDeg x.2 ≤ d := by omega
            rw [ih (by omega) x.1 (by omega) (fun _ ↦ hx1_le), heq j x.2 hx2_le]
  rw [coeff_subst hsub1, coeff_subst hsub2]
  refine finsum_congr fun m ↦ ?_
  by_cases hm : totalDeg m ≤ 1
  · rw [hH m hm, zero_smul, zero_smul]
  · congr 1
    rw [fin2_finsupp_prod m (fun s k ↦ (Φ₁ s) ^ k) (fun _ ↦ pow_zero _),
        fin2_finsupp_prod m (fun s k ↦ (Φ₂ s) ^ k) (fun _ ↦ pow_zero _)]
    by_cases hm0 : m 0 = 0
    · have hm1 : 2 ≤ m 1 := by simp only [totalDeg] at hm; omega
      rw [hm0, pow_zero, pow_zero, one_mul, one_mul]
      exact hpow 1 (m 1) (by omega) e he (fun h ↦ by omega)
    · by_cases hm1 : m 1 = 0
      · have hm0' : 2 ≤ m 0 := by simp only [totalDeg] at hm; omega
        rw [hm1, pow_zero, pow_zero, mul_one, mul_one]
        exact hpow 0 (m 0) (by omega) e he (fun h ↦ by omega)
      · rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg e := by
          rw [← totalDeg_add, hx]
        by_cases hx1 : totalDeg x.1 = 0
        · rw [coeff_pow_eq_zero_of_constantCoeff_zero (h1 0) (m 0) x.1 (by omega),
              coeff_pow_eq_zero_of_constantCoeff_zero (h2 0) (m 0) x.1 (by omega),
              zero_mul, zero_mul]
        · by_cases hx2 : totalDeg x.2 = 0
          · rw [coeff_pow_eq_zero_of_constantCoeff_zero (h1 1) (m 1) x.2 (by omega),
                coeff_pow_eq_zero_of_constantCoeff_zero (h2 1) (m 1) x.2 (by omega),
                mul_zero, mul_zero]
          · rw [hpow 0 (m 0) (by omega) x.1 (by omega) (fun _ ↦ by omega),
                hpow 1 (m 1) (by omega) x.2 (by omega) (fun _ ↦ by omega)]

/-- Construct the formal inverse `Φ` of `Ψ = (X₀ - φ, X₁ - ψ)` via Picard iteration. -/
theorem exists_rectifying_equiv (φ ψ : MvPowerSeries (Fin 2) ℂ)
    (hφ : ∀ e, totalDeg e ≤ 1 → coeff e φ = 0)
    (hψ : ∀ e, totalDeg e ≤ 1 → coeff e ψ = 0) :
    ∃ Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ,
      (∀ j, constantCoeff (Φ j) = 0) ∧
      (∀ j e, totalDeg e = 1 → coeff e (Φ j) = coeff e (X j)) ∧
      Φ 0 = X 0 + subst Φ φ ∧
      Φ 1 = X 1 + subst Φ ψ ∧
      (∀ j, subst Φ (![X 0 - φ, X 1 - ψ] j) = X j) ∧
      (∀ j, subst ![X 0 - φ, X 1 - ψ] (Φ j) = X j) := by
  let seq : ℕ → (Fin 2 → MvPowerSeries (Fin 2) ℂ) := fun d ↦
    Nat.rec ![0, 0] (fun _ prev ↦ ![X 0 + subst prev φ, X 1 + subst prev ψ]) d
  have hseq0 : ∀ d j, constantCoeff (seq d j) = 0 := by
    intro d
    induction d with
    | zero => intro j; fin_cases j <;> simp [seq]
    | succ k ih =>
      intro j
      fin_cases j
      · change constantCoeff (X 0 + subst (seq k) φ) = 0
        rw [map_add, constantCoeff_X, zero_add]
        exact constantCoeff_subst_zero ih
          (by simpa [coeff_zero_eq_constantCoeff] using hφ 0 (by simp [totalDeg]))
      · change constantCoeff (X 1 + subst (seq k) ψ) = 0
        rw [map_add, constantCoeff_X, zero_add]
        exact constantCoeff_subst_zero ih
          (by simpa [coeff_zero_eq_constantCoeff] using hψ 0 (by simp [totalDeg]))
  have hstab : ∀ d j e, totalDeg e ≤ d → coeff e (seq (d + 1) j) = coeff e (seq d j) := by
    intro d
    induction d with
    | zero =>
      intro j e he
      have he0 : e = 0 := by
        ext i; fin_cases i <;> simp only [totalDeg] at he <;> simp <;> omega
      subst he0
      rw [coeff_zero_eq_constantCoeff, coeff_zero_eq_constantCoeff, hseq0 1 j, hseq0 0 j]
    | succ k ih =>
      intro j e he
      fin_cases j
      · change coeff e (X 0 + subst (seq (k + 1)) φ) = coeff e (X 0 + subst (seq k) φ)
        rw [map_add, map_add]
        congr 1
        exact coeff_subst_both_order_ge_two hφ (hseq0 (k + 1)) (hseq0 k) ih he
      · change coeff e (X 1 + subst (seq (k + 1)) ψ) = coeff e (X 1 + subst (seq k) ψ)
        rw [map_add, map_add]
        congr 1
        exact coeff_subst_both_order_ge_two hψ (hseq0 (k + 1)) (hseq0 k) ih he
  have hstab_le : ∀ d₁ d₂ j e, totalDeg e ≤ d₁ → d₁ ≤ d₂ →
      coeff e (seq d₂ j) = coeff e (seq d₁ j) := by
    intro d₁ d₂ j e he hle
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      rw [hstab m j e (le_trans he hm), ih]
  let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun j e ↦ coeff e (seq (totalDeg e) j)
  have hΦ_eq_seq : ∀ d j e, totalDeg e ≤ d → coeff e (Φ j) = coeff e (seq d j) := by
    intro d j e he
    exact (hstab_le (totalDeg e) d j e le_rfl he).symm
  have hΦ0 : ∀ j, constantCoeff (Φ j) = 0 := by
    intro j
    rw [← coeff_zero_eq_constantCoeff, hΦ_eq_seq 0 j 0 (by simp [totalDeg]),
      coeff_zero_eq_constantCoeff, hseq0 0 j]
  have hΦ_lin : ∀ j e, totalDeg e = 1 → coeff e (Φ j) = coeff e (X j) := by
    intro j e he
    rw [hΦ_eq_seq 1 j e (le_of_eq he)]
    fin_cases j
    · change coeff e (X 0 + subst (seq 0) φ) = coeff e (X 0)
      rw [map_add, coeff_subst_order_ge_two_vanish hφ (seq 0) (hseq0 0) (le_of_eq he), add_zero]
    · change coeff e (X 1 + subst (seq 0) ψ) = coeff e (X 1)
      rw [map_add, coeff_subst_order_ge_two_vanish hψ (seq 0) (hseq0 0) (le_of_eq he), add_zero]
  have hΦ_fixed0 : Φ 0 = X 0 + subst Φ φ := by
    ext e
    set d := totalDeg e
    rw [hΦ_eq_seq (d + 1) 0 e (by omega)]
    change coeff e (X 0 + subst (seq d) φ) = coeff e (X 0 + subst Φ φ)
    rw [map_add, map_add]
    congr 1
    exact coeff_subst_both_order_ge_two hφ (hseq0 d) hΦ0
      (fun j a ha ↦ (hΦ_eq_seq d j a ha).symm) (by omega)
  have hΦ_fixed1 : Φ 1 = X 1 + subst Φ ψ := by
    ext e
    set d := totalDeg e
    rw [hΦ_eq_seq (d + 1) 1 e (by omega)]
    change coeff e (X 1 + subst (seq d) ψ) = coeff e (X 1 + subst Φ ψ)
    rw [map_add, map_add]
    congr 1
    exact coeff_subst_both_order_ge_two hψ (hseq0 d) hΦ0
      (fun j a ha ↦ (hΦ_eq_seq d j a ha).symm) (by omega)
  have hsubΦ := hasSubst_of_constantCoeff_zero hΦ0
  let Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0 - φ, X 1 - ψ]
  have hΨ0 : ∀ j, constantCoeff (Ψ j) = 0 := by
    intro j
    fin_cases j
    · change constantCoeff (X 0 - φ) = 0
      rw [map_sub, constantCoeff_X, ← coeff_zero_eq_constantCoeff, hφ 0 (by simp [totalDeg]),
        sub_zero]
    · change constantCoeff (X 1 - ψ) = 0
      rw [map_sub, constantCoeff_X, ← coeff_zero_eq_constantCoeff, hψ 0 (by simp [totalDeg]),
        sub_zero]
  have hsubΨ := hasSubst_of_constantCoeff_zero hΨ0
  have hΦΨ : ∀ j, subst Φ (Ψ j) = X j := by
    intro j
    fin_cases j
    · change substAlgHom (R := ℂ) hsubΦ (X 0 - φ) = X 0
      rw [map_sub, substAlgHom_X]
      change Φ 0 - subst Φ φ = X 0
      rw [hΦ_fixed0]; ring
    · change substAlgHom (R := ℂ) hsubΦ (X 1 - ψ) = X 1
      rw [map_sub, substAlgHom_X]
      change Φ 1 - subst Φ ψ = X 1
      rw [hΦ_fixed1]; ring
  have hΨΦ : ∀ j, subst Ψ (Φ j) = X j := by
    have hind : ∀ d j e, totalDeg e ≤ d → coeff e (subst Ψ (Φ j)) = coeff e (X j) := by
      intro d
      induction d with
      | zero =>
        intro j e he
        have he0 : e = 0 := by
          ext i; fin_cases i <;> simp only [totalDeg] at he <;> simp <;> omega
        subst he0
        rw [coeff_zero_eq_constantCoeff, coeff_zero_eq_constantCoeff,
          constantCoeff_subst_zero hΨ0 (hΦ0 j), constantCoeff_X]
      | succ k ih =>
        intro j e he
        have hcomp : ∀ H, subst Ψ (subst Φ H) = subst (fun s ↦ subst Ψ (Φ s)) H :=
          fun H ↦ subst_comp_subst_apply hsubΦ hsubΨ H
        have hcomp0 : ∀ s, constantCoeff (subst Ψ (Φ s)) = 0 :=
          fun s ↦ constantCoeff_subst_zero hΨ0 (hΦ0 s)
        fin_cases j
        · have hstep : subst Ψ (Φ 0) = (X 0 - φ) + subst (fun s ↦ subst Ψ (Φ s)) φ := by
            conv_lhs => rw [hΦ_fixed0]
            change substAlgHom (R := ℂ) hsubΨ (X 0 + subst Φ φ) = _
            rw [map_add, substAlgHom_X]
            change (X 0 - φ) + subst Ψ (subst Φ φ) = _
            rw [hcomp]
          rw [hstep, map_add, map_sub]
          have hφ_eq := coeff_subst_both_order_ge_two hφ hcomp0
            (fun s ↦ constantCoeff_X s) ih he
          rw [subst_self_eq] at hφ_eq
          rw [hφ_eq]; ring
        · have hstep : subst Ψ (Φ 1) = (X 1 - ψ) + subst (fun s ↦ subst Ψ (Φ s)) ψ := by
            conv_lhs => rw [hΦ_fixed1]
            change substAlgHom (R := ℂ) hsubΨ (X 1 + subst Φ ψ) = _
            rw [map_add, substAlgHom_X]
            change (X 1 - ψ) + subst Ψ (subst Φ ψ) = _
            rw [hcomp]
          rw [hstep, map_add, map_sub]
          have hψ_eq := coeff_subst_both_order_ge_two hψ hcomp0
            (fun s ↦ constantCoeff_X s) ih he
          rw [subst_self_eq] at hψ_eq
          rw [hψ_eq]; ring
    intro j; ext e; exact hind (totalDeg e) j e le_rfl
  exact ⟨Φ, hΦ0, hΦ_lin, hΦ_fixed0, hΦ_fixed1, hΦΨ, hΨΦ⟩

/-! ## 6. Complete Proof of Lemma 2.1 (`lemma_2_1_nondicritical_germ`) -/

private lemma subst_ignore_0 {φ : MvPowerSeries (Fin 2) ℂ}
    (hφ : ∀ e, e 0 ≠ 0 → coeff e φ = 0)
    (Φ₁ Φ₂ : Fin 2 → MvPowerSeries (Fin 2) ℂ)
    (h1 : ∀ j, constantCoeff (Φ₁ j) = 0) (h2 : ∀ j, constantCoeff (Φ₂ j) = 0)
    (h1eq : Φ₁ 1 = Φ₂ 1) :
    subst Φ₁ φ = subst Φ₂ φ := by
  have hsub1 := hasSubst_of_constantCoeff_zero h1
  have hsub2 := hasSubst_of_constantCoeff_zero h2
  ext e
  rw [coeff_subst hsub1, coeff_subst hsub2]
  refine finsum_congr fun d ↦ ?_
  by_cases hd0 : d 0 ≠ 0
  · rw [hφ d hd0, zero_smul, zero_smul]
  · push Not at hd0
    congr 1
    rw [fin2_finsupp_prod d (fun s m ↦ (Φ₁ s) ^ m) (fun _ ↦ pow_zero _),
        fin2_finsupp_prod d (fun s m ↦ (Φ₂ s) ^ m) (fun _ ↦ pow_zero _),
        hd0, pow_zero, pow_zero, h1eq]

private lemma subst_ignore_1 {ψ : MvPowerSeries (Fin 2) ℂ}
    (hψ : ∀ e, e 1 ≠ 0 → coeff e ψ = 0)
    (Φ₁ Φ₂ : Fin 2 → MvPowerSeries (Fin 2) ℂ)
    (h1 : ∀ j, constantCoeff (Φ₁ j) = 0) (h2 : ∀ j, constantCoeff (Φ₂ j) = 0)
    (h0eq : Φ₁ 0 = Φ₂ 0) :
    subst Φ₁ ψ = subst Φ₂ ψ := by
  have hsub1 := hasSubst_of_constantCoeff_zero h1
  have hsub2 := hasSubst_of_constantCoeff_zero h2
  ext e
  rw [coeff_subst hsub1, coeff_subst hsub2]
  refine finsum_congr fun d ↦ ?_
  by_cases hd1 : d 1 ≠ 0
  · rw [hψ d hd1, zero_smul, zero_smul]
  · push Not at hd1
    congr 1
    rw [fin2_finsupp_prod d (fun s m ↦ (Φ₁ s) ^ m) (fun _ ↦ pow_zero _),
        fin2_finsupp_prod d (fun s m ↦ (Φ₂ s) ^ m) (fun _ ↦ pow_zero _),
        hd1, pow_zero, pow_zero, h0eq]

/-- **Diagonalized-Germ Non-Dicriticality**: A diagonalized germ `a = μ₂ X₁ + a₂`,
`b = -μ₁ X₀ + b₂` with no positive rational resonance is non-dicritical. -/
theorem isNonDicriticalGerm_of_diagonalized (μ₁ μ₂ : ℂ)
    (hres : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → (s : ℂ) * μ₁ ≠ (r : ℂ) * μ₂)
    (a₂ b₂ : MvPowerSeries (Fin 2) ℂ)
    (ha₂ : ∀ e, totalDeg e ≤ 1 → coeff e a₂ = 0)
    (hb₂ : ∀ e, totalDeg e ≤ 1 → coeff e b₂ = 0) :
    IsNonDicriticalGerm (C μ₂ * X 1 + a₂) (-(C μ₁ * X 0) + b₂) := by
  have hnores1 : ∀ n : ℕ, 2 ≤ n → μ₁ - (n : ℂ) * μ₂ ≠ 0 := by
    intro n hn h0
    exact hres n 1 (by omega) le_rfl (by linear_combination h0)
  have hnores2 : ∀ n : ℕ, 2 ≤ n → μ₂ - (n : ℂ) * μ₁ ≠ 0 := by
    intro n hn h0
    exact hres 1 n le_rfl (by omega) (by linear_combination -h0)
  have hnb₂ : ∀ e, totalDeg e ≤ 1 → coeff e (-b₂) = 0 := fun e he ↦ by simp [hb₂ e he]
  obtain ⟨φ, hφ_only, hφ_ord, hφ_eq⟩ :=
    exists_formal_separatrix_v μ₁ μ₂ hnores1 (-b₂) a₂ hnb₂ ha₂
  obtain ⟨ψ, hψ_only, hψ_ord, hψ_eq⟩ :=
    exists_formal_separatrix_u μ₁ μ₂ hnores2 (-b₂) a₂ hnb₂ ha₂
  obtain ⟨Φ, hΦ0, hΦ_lin, hΦ_fix0, hΦ_fix1, hΦΨ, hΨΦ⟩ :=
    exists_rectifying_equiv φ ψ hφ_ord hψ_ord
  set a := C μ₂ * X 1 + a₂
  set b := -(C μ₁ * X 0) + b₂
  let Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0 - φ, X 1 - ψ]
  have hΨ0 : ∀ j, constantCoeff (Ψ j) = 0 := by
    intro j; fin_cases j
    · change constantCoeff (X 0 - φ) = 0
      rw [map_sub, constantCoeff_X, ← coeff_zero_eq_constantCoeff, hφ_ord 0 (by simp [totalDeg]),
        sub_zero]
    · change constantCoeff (X 1 - ψ) = 0
      rw [map_sub, constantCoeff_X, ← coeff_zero_eq_constantCoeff, hψ_ord 0 (by simp [totalDeg]),
        sub_zero]
  refine isNonDicriticalGerm_of_equiv Φ Ψ hΦ0 hΨ0 hΨΦ hΦΨ a b ?_
  set a' := psDeriv 0 (Φ 0) * subst Φ a + psDeriv 0 (Φ 1) * subst Φ b
  set b' := psDeriv 1 (Φ 0) * subst Φ a + psDeriv 1 (Φ 1) * subst Φ b
  have hsubΦ := hasSubst_of_constantCoeff_zero hΦ0
  -- Chain rule on `subst Φ (X 0 - φ) = X 0` gives `∂₁ Φ₀ = subst Φ (∂₁ φ) * ∂₁ Φ₁`.
  have hrel0 : psDeriv 1 (Φ 0) = subst Φ (psDeriv 1 φ) * psDeriv 1 (Φ 1) := by
    have h := congr_arg (psDeriv 1) (hΦΨ 0)
    rw [psDeriv_X, if_neg (by decide)] at h
    rw [psDeriv_subst Φ hΦ0 1 (X 0 - φ)] at h
    have hd0 : psDeriv 0 (X 0 - φ) = 1 := by
      rw [psDeriv_sub, psDeriv_X, if_pos rfl]
      have h0 : psDeriv 0 φ = 0 := by
        ext e; rw [coeff_psDeriv, hφ_only _ (by simp), mul_zero, map_zero]
      rw [h0, sub_zero]
    have hd1 : psDeriv 1 (X 0 - φ) = -psDeriv 1 φ := by
      rw [psDeriv_sub, psDeriv_X, if_neg (by decide), zero_sub]
    rw [hd0, hd1] at h
    have h1 : subst Φ (1 : MvPowerSeries (Fin 2) ℂ) = 1 := map_one (substAlgHom (R := ℂ) hsubΦ)
    have hneg : subst Φ (-psDeriv 1 φ) = -subst Φ (psDeriv 1 φ) :=
      map_neg (substAlgHom (R := ℂ) hsubΦ) _
    rw [h1, hneg, one_mul] at h
    linear_combination h
  -- Chain rule on `subst Φ (X 1 - ψ) = X 1` gives `∂₀ Φ₁ = subst Φ (∂₀ ψ) * ∂₀ Φ₀`.
  have hrel1 : psDeriv 0 (Φ 1) = subst Φ (psDeriv 0 ψ) * psDeriv 0 (Φ 0) := by
    have h := congr_arg (psDeriv 0) (hΦΨ 1)
    rw [psDeriv_X, if_neg (by decide)] at h
    rw [psDeriv_subst Φ hΦ0 0 (X 1 - ψ)] at h
    have hd0 : psDeriv 0 (X 1 - ψ) = -psDeriv 0 ψ := by
      rw [psDeriv_sub, psDeriv_X, if_neg (by decide), zero_sub]
    have hd1 : psDeriv 1 (X 1 - ψ) = 1 := by
      rw [psDeriv_sub, psDeriv_X, if_pos rfl]
      have h0 : psDeriv 1 ψ = 0 := by
        ext e; rw [coeff_psDeriv, hψ_only _ (by simp), mul_zero, map_zero]
      rw [h0, sub_zero]
    rw [hd0, hd1] at h
    have h1 : subst Φ (1 : MvPowerSeries (Fin 2) ℂ) = 1 := map_one (substAlgHom (R := ℂ) hsubΦ)
    have hneg : subst Φ (-psDeriv 0 ψ) = -subst Φ (psDeriv 0 ψ) :=
      map_neg (substAlgHom (R := ℂ) hsubΦ) _
    rw [h1, hneg, one_mul] at h
    linear_combination h
  -- Hence `b' = ∂₁ Φ₁ * subst Φ (∂₁ φ * a + b)` and `a' = ∂₀ Φ₀ * subst Φ (a + ∂₀ ψ * b)`.
  have hb'_fac : b' = psDeriv 1 (Φ 1) * subst Φ (psDeriv 1 φ * a + b) := by
    have hm : subst Φ (psDeriv 1 φ * a + b) = subst Φ (psDeriv 1 φ) * subst Φ a + subst Φ b := by
      change substAlgHom (R := ℂ) hsubΦ _ = _
      simp only [map_add, map_mul]
    rw [hm, show b' = psDeriv 1 (Φ 0) * subst Φ a + psDeriv 1 (Φ 1) * subst Φ b from rfl, hrel0]
    ring
  have ha'_fac : a' = psDeriv 0 (Φ 0) * subst Φ (a + psDeriv 0 ψ * b) := by
    have hm : subst Φ (a + psDeriv 0 ψ * b) = subst Φ a + subst Φ (psDeriv 0 ψ) * subst Φ b := by
      change substAlgHom (R := ℂ) hsubΦ _ = _
      simp only [map_add, map_mul]
    rw [hm, show a' = psDeriv 0 (Φ 0) * subst Φ a + psDeriv 0 (Φ 1) * subst Φ b from rfl, hrel1]
    ring
  -- Show `X 0 ∣ subst Φ (psDeriv 1 φ * a + b)` via `subst ![0, X 1]`.
  have hX0_dvd_b' : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ b' := by
    rw [hb'_fac]
    refine dvd_mul_of_dvd_right ?_ _
    rw [X0_dvd_iff]
    intro k
    have hsubU0 : HasSubst (![0, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        fin_cases j <;> [exact map_zero _; exact constantCoeff_X 1]
    have hcoeff_U0 : ∀ H : MvPowerSeries (Fin 2) ℂ,
        evalU0 H k = coeff (Finsupp.single 1 k) (subst ![0, X 1] H) := by
      intro H
      rw [coeff_subst hsubU0]
      rw [finsum_eq_single _ (Finsupp.single 1 k)]
      · rw [fin2_finsupp_prod _ (fun s m ↦ (![0, X 1] s) ^ m) (fun _ ↦ pow_zero _)]
        simp [evalU0, X_pow_eq]
      · intro d hd
        rw [fin2_finsupp_prod _ (fun s m ↦ (![0, X 1] s) ^ m) (fun _ ↦ pow_zero _)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        by_cases hd0 : d 0 = 0
        · rw [hd0, pow_zero, one_mul, X_pow_eq, coeff_monomial]
          have hne : Finsupp.single (1 : Fin 2) (d 1) ≠ Finsupp.single 1 k := by
            intro hEq
            apply hd
            ext i; fin_cases i <;> simp [hd0]
            have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hEq
            simpa using this
          simp [hne]
        · rw [zero_pow hd0, zero_mul, map_zero, smul_zero]
    rw [hcoeff_U0, subst_comp_subst_apply hsubΦ hsubU0]
    have hΦU0 : subst ![0, X 1] (Φ 0) = subst ![0, subst ![0, X 1] (Φ 1)] φ := by
      conv_lhs => rw [hΦ_fix0]
      change substAlgHom (R := ℂ) hsubU0 (X 0 + subst Φ φ) = _
      rw [map_add, substAlgHom_X]
      simp only [Matrix.cons_val_zero, zero_add]
      change subst ![0, X 1] (subst Φ φ) = _
      rw [subst_comp_subst_apply hsubΦ hsubU0]
      exact subst_ignore_0 hφ_only _ _
        (fun j ↦ constantCoeff_subst_zero (fun i ↦ by
          fin_cases i <;> [exact map_zero _; exact constantCoeff_X 1]) (hΦ0 j))
        (fun j ↦ by
          fin_cases j
          · exact map_zero _
          · exact constantCoeff_subst_zero (fun i ↦ by
              fin_cases i <;> [exact map_zero _; exact constantCoeff_X 1]) (hΦ0 1))
        rfl
    have hU0_eq : (fun s : Fin 2 ↦ subst ![0, X 1] (Φ s)) =
        (fun s : Fin 2 ↦ subst ![0, subst ![0, X 1] (Φ 1)] (![φ, X 1] s)) := by
      ext j
      fin_cases j
      · exact hΦU0
      · have hsubW : HasSubst (![0, subst ![0, X 1] (Φ 1)] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
          hasSubst_of_constantCoeff_zero fun i ↦ by
            fin_cases i
            · exact map_zero _
            · exact constantCoeff_subst_zero (fun l ↦ by
                fin_cases l <;> [exact map_zero _; exact constantCoeff_X 1]) (hΦ0 1)
        simp [subst_X hsubW]
    rw [hU0_eq]
    have hsubW : HasSubst (![0, subst ![0, X 1] (Φ 1)] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        · exact map_zero _
        · exact constantCoeff_subst_zero (fun l ↦ by
            fin_cases l <;> [exact map_zero _; exact constantCoeff_X 1]) (hΦ0 1)
    have hsubφ : HasSubst (![φ, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        fin_cases j
        · simpa [coeff_zero_eq_constantCoeff] using hφ_ord 0 (by simp [totalDeg])
        · exact constantCoeff_X 1
    rw [← subst_comp_subst_apply hsubφ hsubW]
    have hvan : subst ![φ, X 1] (psDeriv 1 φ * a + b) = 0 := by
      change substAlgHom (R := ℂ) hsubφ (psDeriv 1 φ * a + b) = 0
      rw [map_add, map_mul]
      have hφ_self : subst ![φ, X 1] (psDeriv 1 φ) = psDeriv 1 φ := by
        have h1 : subst ![φ, X 1] (psDeriv 1 φ) = subst X (psDeriv 1 φ) := by
          refine subst_ignore_0 (fun e he ↦ ?_) ![φ, X 1] X
            (fun j ↦ by
              fin_cases j
              · simpa [coeff_zero_eq_constantCoeff] using hφ_ord 0 (by simp [totalDeg])
              · exact constantCoeff_X 1)
            (fun j ↦ constantCoeff_X j) rfl
          rw [coeff_psDeriv, hφ_only _ (by simpa using he), mul_zero]
        rw [h1, subst_self_eq]
      change subst ![φ, X 1] (psDeriv 1 φ) * subst ![φ, X 1] a + subst ![φ, X 1] b = 0
      rw [hφ_self]
      have hb_eq : b = -(C μ₁ * X 0 + (-b₂)) := by simp only [b]; ring
      rw [hb_eq]
      change psDeriv 1 φ * subst ![φ, X 1] (C μ₂ * X 1 + a₂) +
        substAlgHom (R := ℂ) hsubφ (-(C μ₁ * X 0 + (-b₂))) = 0
      rw [map_neg]
      change psDeriv 1 φ * subst ![φ, X 1] (C μ₂ * X 1 + a₂) +
        -(subst ![φ, X 1] (C μ₁ * X 0 + (-b₂))) = 0
      rw [hφ_eq]; ring
    rw [hvan, map_zero, map_zero]
  -- Symmetrically, show `X 1 ∣ subst Φ (a + psDeriv 0 ψ * b)` via `subst ![X 0, 0]`.
  have hX1_dvd_a' : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ a' := by
    rw [ha'_fac]
    refine dvd_mul_of_dvd_right ?_ _
    rw [X1_dvd_iff]
    intro k
    have hsubV0 : HasSubst (![X 0, 0] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        fin_cases j <;> [exact constantCoeff_X 0; exact map_zero _]
    have hcoeff_V0 : ∀ H : MvPowerSeries (Fin 2) ℂ,
        evalV0 H k = coeff (Finsupp.single 0 k) (subst ![X 0, 0] H) := by
      intro H
      rw [coeff_subst hsubV0]
      rw [finsum_eq_single _ (Finsupp.single 0 k)]
      · rw [fin2_finsupp_prod _ (fun s m ↦ (![X 0, 0] s) ^ m) (fun _ ↦ pow_zero _)]
        simp [evalV0, X_pow_eq]
      · intro d hd
        rw [fin2_finsupp_prod _ (fun s m ↦ (![X 0, 0] s) ^ m) (fun _ ↦ pow_zero _)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        by_cases hd1 : d 1 = 0
        · rw [hd1, pow_zero, mul_one, X_pow_eq, coeff_monomial]
          have hne : Finsupp.single (0 : Fin 2) (d 0) ≠ Finsupp.single 0 k := by
            intro hEq
            apply hd
            ext i; fin_cases i <;> simp [hd1]
            have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hEq
            simpa using this
          simp [hne]
        · rw [zero_pow hd1, mul_zero, map_zero, smul_zero]
    rw [hcoeff_V0, subst_comp_subst_apply hsubΦ hsubV0]
    have hΦV0 : subst ![X 0, 0] (Φ 1) = subst ![subst ![X 0, 0] (Φ 0), 0] ψ := by
      conv_lhs => rw [hΦ_fix1]
      change substAlgHom (R := ℂ) hsubV0 (X 1 + subst Φ ψ) = _
      rw [map_add, substAlgHom_X]
      simp only [Matrix.cons_val_one, Matrix.head_cons, zero_add]
      change subst ![X 0, 0] (subst Φ ψ) = _
      rw [subst_comp_subst_apply hsubΦ hsubV0]
      exact subst_ignore_1 hψ_only _ _
        (fun j ↦ constantCoeff_subst_zero (fun i ↦ by
          fin_cases i <;> [exact constantCoeff_X 0; exact map_zero _]) (hΦ0 j))
        (fun j ↦ by
          fin_cases j
          · exact constantCoeff_subst_zero (fun i ↦ by
              fin_cases i <;> [exact constantCoeff_X 0; exact map_zero _]) (hΦ0 0)
          · exact map_zero _)
        rfl
    have hsubW : HasSubst (![subst ![X 0, 0] (Φ 0), 0] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        · exact constantCoeff_subst_zero (fun l ↦ by
            fin_cases l <;> [exact constantCoeff_X 0; exact map_zero _]) (hΦ0 0)
        · exact map_zero _
    have hV0_eq : (fun s : Fin 2 ↦ subst ![X 0, 0] (Φ s)) =
        (fun s : Fin 2 ↦ subst ![subst ![X 0, 0] (Φ 0), 0] (![X 0, ψ] s)) := by
      ext j
      fin_cases j
      · simp [subst_X hsubW]
      · exact hΦV0
    rw [hV0_eq]
    have hsubψ : HasSubst (![X 0, ψ] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        fin_cases j
        · exact constantCoeff_X 0
        · simpa [coeff_zero_eq_constantCoeff] using hψ_ord 0 (by simp [totalDeg])
    rw [← subst_comp_subst_apply hsubψ hsubW]
    have hvan : subst ![X 0, ψ] (a + psDeriv 0 ψ * b) = 0 := by
      change substAlgHom (R := ℂ) hsubψ (a + psDeriv 0 ψ * b) = 0
      rw [map_add, map_mul]
      have hψ_self : subst ![X 0, ψ] (psDeriv 0 ψ) = psDeriv 0 ψ := by
        have h1 : subst ![X 0, ψ] (psDeriv 0 ψ) = subst X (psDeriv 0 ψ) := by
          refine subst_ignore_1 (fun e he ↦ ?_) ![X 0, ψ] X
            (fun j ↦ by
              fin_cases j
              · exact constantCoeff_X 0
              · simpa [coeff_zero_eq_constantCoeff] using hψ_ord 0 (by simp [totalDeg]))
            (fun j ↦ constantCoeff_X j) rfl
          rw [coeff_psDeriv, hψ_only _ (by simpa using he), mul_zero]
        rw [h1, subst_self_eq]
      change subst ![X 0, ψ] a + subst ![X 0, ψ] (psDeriv 0 ψ) * subst ![X 0, ψ] b = 0
      rw [hψ_self]
      have hb_eq : b = -(C μ₁ * X 0 + (-b₂)) := by simp only [b]; ring
      rw [hb_eq]
      change subst ![X 0, ψ] (C μ₂ * X 1 + a₂) +
        psDeriv 0 ψ * substAlgHom (R := ℂ) hsubψ (-(C μ₁ * X 0 + (-b₂))) = 0
      rw [map_neg]
      change subst ![X 0, ψ] (C μ₂ * X 1 + a₂) +
        psDeriv 0 ψ * -(subst ![X 0, ψ] (C μ₁ * X 0 + (-b₂))) = 0
      rw [hψ_eq]; ring
    rw [hvan, map_zero, map_zero]
  -- Extract quotients `a' = X 1 * (C μ₂ + a₁)` and `b' = -(X 0 * (C μ₁ + b₁))`.
  rcases hX1_dvd_a' with ⟨qa, hqa⟩
  rcases hX0_dvd_b' with ⟨qb, hqb⟩
  have hqa0 : constantCoeff qa = μ₂ := by
    have h1 : coeff (Finsupp.single 1 1) a' = constantCoeff qa := by
      rw [hqa]
      change evalU0 (X 1 * qa) 1 = _
      rw [evalU0_X1_mul qa 1 le_rfl]
      simp [evalU0, coeff_zero_eq_constantCoeff]
    rw [← h1]
    have hΦ00 : constantCoeff (psDeriv 0 (Φ 0)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_psDeriv]
      simp [hΦ_lin 0 (Finsupp.single 0 1) (by simp [totalDeg]), coeff_X_eq]
    have hΦ01 : constantCoeff (psDeriv 0 (Φ 1)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_psDeriv]
      simp [hΦ_lin 1 (Finsupp.single 0 1) (by simp [totalDeg]), coeff_X_eq]
    have ha_lin : coeff (Finsupp.single 1 1) (subst Φ a) = μ₂ := by
      change coeff (Finsupp.single 1 1) (substAlgHom (R := ℂ) hsubΦ (C μ₂ * X 1 + a₂)) = μ₂
      rw [map_add, map_mul, substAlgHom_X, AlgHom.commutes]
      change coeff (Finsupp.single 1 1) (C μ₂ * Φ 1 + subst Φ a₂) = μ₂
      rw [map_add, coeff_C_mul, hΦ_lin 1 _ (by simp [totalDeg]), coeff_X_eq,
        coeff_subst_order_ge_two_vanish ha₂ Φ hΦ0 (by simp [totalDeg])]
      simp
    have ha_0 : constantCoeff (subst Φ a) = 0 := by
      refine constantCoeff_subst_zero hΦ0 ?_
      simp [a, map_add, map_mul, constantCoeff_X, ← coeff_zero_eq_constantCoeff,
        ha₂ 0 (by simp [totalDeg])]
    have hb_0 : constantCoeff (subst Φ b) = 0 := by
      refine constantCoeff_subst_zero hΦ0 ?_
      simp [b, map_add, map_neg, map_mul, constantCoeff_X, ← coeff_zero_eq_constantCoeff,
        hb₂ 0 (by simp [totalDeg])]
    have hmul_lin : ∀ f g : MvPowerSeries (Fin 2) ℂ, constantCoeff g = 0 →
        coeff (Finsupp.single 1 1) (f * g) = constantCoeff f * coeff (Finsupp.single 1 1) g := by
      intro f g hg0
      change evalU0 (f * g) 1 = _
      exact evalU0_mul_min f g 1 (fun j hj ↦ by
        have hj0 : j = 0 := by omega
        subst hj0; simpa [evalU0, coeff_zero_eq_constantCoeff] using hg0)
    simp only [a', map_add, hmul_lin _ _ ha_0, hmul_lin _ _ hb_0, hΦ00, hΦ01, ha_lin]
    ring
  have hqb0 : constantCoeff qb = -μ₁ := by
    have h1 : coeff (Finsupp.single 0 1) b' = constantCoeff qb := by
      rw [hqb]
      change evalV0 (X 0 * qb) 1 = _
      rw [evalV0_X0_mul qb 1 le_rfl]
      simp [evalV0, coeff_zero_eq_constantCoeff]
    rw [← h1]
    have hΦ11 : constantCoeff (psDeriv 1 (Φ 1)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_psDeriv]
      simp [hΦ_lin 1 (Finsupp.single 1 1) (by simp [totalDeg]), coeff_X_eq]
    have hΦ10 : constantCoeff (psDeriv 1 (Φ 0)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_psDeriv]
      simp [hΦ_lin 0 (Finsupp.single 1 1) (by simp [totalDeg]), coeff_X_eq]
    have hb_lin : coeff (Finsupp.single 0 1) (subst Φ b) = -μ₁ := by
      change coeff (Finsupp.single 0 1) (substAlgHom (R := ℂ) hsubΦ (-(C μ₁ * X 0) + b₂)) = -μ₁
      rw [map_add, map_neg, map_mul, substAlgHom_X, AlgHom.commutes]
      change coeff (Finsupp.single 0 1) (-(C μ₁ * Φ 0) + subst Φ b₂) = -μ₁
      rw [map_add, map_neg, coeff_C_mul, hΦ_lin 0 _ (by simp [totalDeg]), coeff_X_eq,
        coeff_subst_order_ge_two_vanish hb₂ Φ hΦ0 (by simp [totalDeg])]
      simp
    have ha_0 : constantCoeff (subst Φ a) = 0 := by
      refine constantCoeff_subst_zero hΦ0 ?_
      simp [a, map_add, map_mul, constantCoeff_X, ← coeff_zero_eq_constantCoeff,
        ha₂ 0 (by simp [totalDeg])]
    have hb_0 : constantCoeff (subst Φ b) = 0 := by
      refine constantCoeff_subst_zero hΦ0 ?_
      simp [b, map_add, map_neg, map_mul, constantCoeff_X, ← coeff_zero_eq_constantCoeff,
        hb₂ 0 (by simp [totalDeg])]
    have hmul_lin : ∀ f g : MvPowerSeries (Fin 2) ℂ, constantCoeff g = 0 →
        coeff (Finsupp.single 0 1) (f * g) = constantCoeff f * coeff (Finsupp.single 0 1) g := by
      intro f g hg0
      change evalV0 (f * g) 1 = _
      exact evalV0_mul_min f g 1 (fun j hj ↦ by
        have hj0 : j = 0 := by omega
        subst hj0; simpa [evalV0, coeff_zero_eq_constantCoeff] using hg0)
    simp only [b', map_add, hmul_lin _ _ ha_0, hmul_lin _ _ hb_0, hΦ10, hΦ11, hb_lin]
    ring
  have ha'_eq : a' = X 1 * (C μ₂ + (qa - C μ₂)) := by rw [hqa]; ring
  have hb'_eq : b' = -(X 0 * (C μ₁ + (-qb - C μ₁))) := by rw [hqb]; ring
  rw [ha'_eq, hb'_eq]
  exact isNonDicriticalGerm_of_axis_normal_form μ₁ μ₂ (qa - C μ₂) (-qb - C μ₁)
    (by simp [map_sub, constantCoeff_C, hqa0])
    (by simp [map_sub, map_neg, constantCoeff_C, hqb0])
    hres

/-- **Lemma 2.1 (Full)**: Any non-degenerate local foliation germ `a dx + b dy` on `(ℂ², 0)`
whose Jacobian matrix `J` at `(0, 0)` has `det J ≠ 0` and `τ = (tr J)² / det J ∉ [4, ∞)`
is non-dicritical (admits only finitely many formal separatrices). -/
theorem lemma_2_1_nondicritical_germ (a b : MvPowerSeries (Fin 2) ℂ)
    (ha0 : MvPowerSeries.constantCoeff a = 0)
    (hb0 : MvPowerSeries.constantCoeff b = 0)
    (hdet :
      let bx := MvPowerSeries.coeff (Finsupp.single 0 1) b
      let by_ := MvPowerSeries.coeff (Finsupp.single 1 1) b
      let ax := MvPowerSeries.coeff (Finsupp.single 0 1) a
      let ay := MvPowerSeries.coeff (Finsupp.single 1 1) a
      (-bx) * ay - (-by_) * ax ≠ 0)
    (htau :
      let bx := MvPowerSeries.coeff (Finsupp.single 0 1) b
      let by_ := MvPowerSeries.coeff (Finsupp.single 1 1) b
      let ax := MvPowerSeries.coeff (Finsupp.single 0 1) a
      let ay := MvPowerSeries.coeff (Finsupp.single 1 1) a
      IsNonDicriticalTau (tauRatio (-bx + ay) ((-bx) * ay - (-by_) * ax))) :
    IsNonDicriticalGerm a b := by
  set bx := coeff (Finsupp.single 0 1) b
  set by_ := coeff (Finsupp.single 1 1) b
  set ax := coeff (Finsupp.single 0 1) a
  set ay := coeff (Finsupp.single 1 1) a
  obtain ⟨μ₁, μ₂, hsum, hprod, _, _, hres⟩ :=
    eigenvalues_of_nonDicriticalTau (-bx) (-by_) ax ay hdet htau
  have hne : μ₁ ≠ μ₂ := fun h ↦ hres 1 1 le_rfl le_rfl (by simp [h])
  obtain ⟨M00, M01, M10, M11, hd, he1, he2, he3, he4⟩ :=
    linear_diag_exists (-bx) (-by_) ax ay μ₁ μ₂ hsum hprod hne
  set d := M00 * M11 - M01 * M10
  let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
    ![C M00 * X 0 + C M01 * X 1, C M10 * X 0 + C M11 * X 1]
  let Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
    ![C (d⁻¹ * M11) * X 0 + C (-(d⁻¹ * M01)) * X 1,
      C (-(d⁻¹ * M10)) * X 0 + C (d⁻¹ * M00) * X 1]
  have hΦ0 : ∀ j, constantCoeff (Φ j) = 0 := by
    intro j; fin_cases j <;> simp [Φ, map_add, map_mul, constantCoeff_X]
  have hΨ0 : ∀ j, constantCoeff (Ψ j) = 0 := by
    intro j; fin_cases j <;> simp [Ψ, map_add, map_mul, constantCoeff_X]
  have hsubΦ := hasSubst_of_constantCoeff_zero hΦ0
  have hsubΨ := hasSubst_of_constantCoeff_zero hΨ0
  have hΨΦ : ∀ j, subst Ψ (Φ j) = X j := by
    intro j
    fin_cases j
    · change substAlgHom (R := ℂ) hsubΨ (C M00 * X 0 + C M01 * X 1) = X 0
      simp only [map_add, map_mul, substAlgHom_X, AlgHom.commutes,
        Ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h1 : C M00 * (C (d⁻¹ * M11) * X 0 + C (-(d⁻¹ * M01)) * X 1) +
          C M01 * (C (-(d⁻¹ * M10)) * X 0 + C (d⁻¹ * M00) * X 1) =
          C (d⁻¹ * (M00 * M11 - M01 * M10)) * X 0 := by
        simp only [← map_mul, ← map_add, ← map_sub]; ring
      rw [h1, show M00 * M11 - M01 * M10 = d from rfl, inv_mul_cancel₀ hd, map_one, one_mul]
    · change substAlgHom (R := ℂ) hsubΨ (C M10 * X 0 + C M11 * X 1) = X 1
      simp only [map_add, map_mul, substAlgHom_X, AlgHom.commutes,
        Ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h1 : C M10 * (C (d⁻¹ * M11) * X 0 + C (-(d⁻¹ * M01)) * X 1) +
          C M11 * (C (-(d⁻¹ * M10)) * X 0 + C (d⁻¹ * M00) * X 1) =
          C (d⁻¹ * (M00 * M11 - M01 * M10)) * X 1 := by
        simp only [← map_mul, ← map_add, ← map_sub]; ring
      rw [h1, show M00 * M11 - M01 * M10 = d from rfl, inv_mul_cancel₀ hd, map_one, one_mul]
  have hΦΨ : ∀ j, subst Φ (Ψ j) = X j := by
    intro j
    fin_cases j
    · change substAlgHom (R := ℂ) hsubΦ (C (d⁻¹ * M11) * X 0 + C (-(d⁻¹ * M01)) * X 1) = X 0
      simp only [map_add, map_mul, substAlgHom_X, AlgHom.commutes,
        Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h1 : C (d⁻¹ * M11) * (C M00 * X 0 + C M01 * X 1) +
          C (-(d⁻¹ * M01)) * (C M10 * X 0 + C M11 * X 1) =
          C (d⁻¹ * (M00 * M11 - M01 * M10)) * X 0 := by
        simp only [← map_mul, ← map_add, ← map_sub]; ring
      rw [h1, show M00 * M11 - M01 * M10 = d from rfl, inv_mul_cancel₀ hd, map_one, one_mul]
    · change substAlgHom (R := ℂ) hsubΦ (C (-(d⁻¹ * M10)) * X 0 + C (d⁻¹ * M00) * X 1) = X 1
      simp only [map_add, map_mul, substAlgHom_X, AlgHom.commutes,
        Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h1 : C (-(d⁻¹ * M10)) * (C M00 * X 0 + C M01 * X 1) +
          C (d⁻¹ * M00) * (C M10 * X 0 + C M11 * X 1) =
          C (d⁻¹ * (M00 * M11 - M01 * M10)) * X 1 := by
        simp only [← map_mul, ← map_add, ← map_sub]; ring
      rw [h1, show M00 * M11 - M01 * M10 = d from rfl, inv_mul_cancel₀ hd, map_one, one_mul]
  refine isNonDicriticalGerm_of_equiv Φ Ψ hΦ0 hΨ0 hΨΦ hΦΨ a b ?_
  have hu : IsUnit (C d⁻¹ : MvPowerSeries (Fin 2) ℂ) :=
    (MvPowerSeries.isUnit_iff_constantCoeff).mpr
      (by rw [constantCoeff_C]; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hd))
  refine isNonDicriticalGerm_of_unit_mul hu ?_
  have hpd00 : psDeriv 0 (Φ 0) = C M00 := by
    simp [Φ, psDeriv_add, psDeriv_C_mul, psDeriv_X]
  have hpd01 : psDeriv 0 (Φ 1) = C M10 := by
    simp [Φ, psDeriv_add, psDeriv_C_mul, psDeriv_X]
  have hpd10 : psDeriv 1 (Φ 0) = C M01 := by
    simp [Φ, psDeriv_add, psDeriv_C_mul, psDeriv_X]
  have hpd11 : psDeriv 1 (Φ 1) = C M11 := by
    simp [Φ, psDeriv_add, psDeriv_C_mul, psDeriv_X]
  rw [hpd00, hpd01, hpd10, hpd11]
  set a' := C d⁻¹ * (C M00 * subst Φ a + C M10 * subst Φ b)
  set b' := C d⁻¹ * (C M01 * subst Φ a + C M11 * subst Φ b)
  have hlin_subst : ∀ (f : MvPowerSeries (Fin 2) ℂ), constantCoeff f = 0 →
      coeff (Finsupp.single 0 1) (subst Φ f) =
        coeff (Finsupp.single 0 1) f * M00 + coeff (Finsupp.single 1 1) f * M10 ∧
      coeff (Finsupp.single 1 1) (subst Φ f) =
        coeff (Finsupp.single 0 1) f * M01 + coeff (Finsupp.single 1 1) f * M11 := by
    intro f hf0
    have hf_tr : ∀ e, totalDeg e ≤ 1 →
        coeff e (subst Φ f) =
        coeff e (C (coeff (Finsupp.single 0 1) f) * Φ 0 +
                 C (coeff (Finsupp.single 1 1) f) * Φ 1) := by
      intro e he
      rw [coeff_subst_truncPS Φ hΦ0 1 f he, subst_truncPS Φ hΦ0 1 f]
      have h1 : ∀ a_i b_i : ℕ, a_i ∈ Finset.range 2 → b_i ∈ Finset.range 2 →
          coeff e (C (coeff (Finsupp.single 0 a_i + Finsupp.single 1 b_i) f) *
            (Φ 0 ^ a_i * Φ 1 ^ b_i)) =
          if a_i = 1 ∧ b_i = 0 then coeff e (C (coeff (Finsupp.single 0 1) f) * Φ 0)
          else if a_i = 0 ∧ b_i = 1 then coeff e (C (coeff (Finsupp.single 1 1) f) * Φ 1)
          else 0 := by
        intro ai bi hai hbi
        rw [Finset.mem_range] at hai hbi
        interval_cases ai <;> interval_cases bi
        · simp [coeff_zero_eq_constantCoeff, hf0]
        · simp
        · simp
        · simp only [pow_one, one_ne_zero, and_false, ↓reduceIte, false_and]
          rw [coeff_C_mul]
          have hz : coeff e (Φ 0 * Φ 1) = 0 :=
            coeff_mul_eq_zero_of_totalDeg_lt
              (fun x hx ↦ by
                have hx0 : x = 0 := by
                  ext i; fin_cases i <;> simp only [totalDeg] at hx <;> simp <;> omega
                subst hx0; simpa [coeff_zero_eq_constantCoeff] using hΦ0 0)
              (fun y hy ↦ by
                have hy0 : y = 0 := by
                  ext i; fin_cases i <;> simp only [totalDeg] at hy <;> simp <;> omega
                subst hy0; simpa [coeff_zero_eq_constantCoeff] using hΦ0 1)
              (by omega)
          rw [hz, mul_zero]
      rw [map_sum]
      simp_rw [map_sum]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [h1 0 0 (by decide) (by decide), h1 0 1 (by decide) (by decide),
          h1 1 0 (by decide) (by decide), h1 1 1 (by decide) (by decide)]
      simp [map_add, add_comm]
    constructor
    · rw [hf_tr _ (by simp [totalDeg])]
      simp [Φ, map_add, coeff_C_mul, coeff_X_eq]
    · rw [hf_tr _ (by simp [totalDeg])]
      simp [Φ, map_add, coeff_C_mul, coeff_X_eq]
  have ha_lin := hlin_subst a ha0
  have hb_lin := hlin_subst b hb0
  have ha'0 : constantCoeff a' = 0 := by
    simp [a', map_mul, map_add, constantCoeff_subst_zero hΦ0 ha0,
      constantCoeff_subst_zero hΦ0 hb0]
  have hb'0 : constantCoeff b' = 0 := by
    simp [b', map_mul, map_add, constantCoeff_subst_zero hΦ0 ha0,
      constantCoeff_subst_zero hΦ0 hb0]
  have ha'_10 : coeff (Finsupp.single 0 1) a' = 0 := by
    simp only [a', map_add, coeff_C_mul, ha_lin.1, hb_lin.1]
    have h0 : M00 * (ax * M00 + ay * M10) + M10 * (bx * M00 + by_ * M10) = 0 := by
      linear_combination M00 * he2 - M10 * he1
    rw [h0, mul_zero]
  have ha'_01 : coeff (Finsupp.single 1 1) a' = μ₂ := by
    simp only [a', map_add, coeff_C_mul, ha_lin.2, hb_lin.2]
    have h1 : M00 * (ax * M01 + ay * M11) + M10 * (bx * M01 + by_ * M11) = d * μ₂ := by
      linear_combination M00 * he4 - M10 * he3
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have hb'_10 : coeff (Finsupp.single 0 1) b' = -μ₁ := by
    simp only [b', map_add, coeff_C_mul, ha_lin.1, hb_lin.1]
    have h1 : M01 * (ax * M00 + ay * M10) + M11 * (bx * M00 + by_ * M10) = -(d * μ₁) := by
      linear_combination M01 * he2 - M11 * he1
    rw [h1, mul_neg, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have hb'_01 : coeff (Finsupp.single 1 1) b' = 0 := by
    simp only [b', map_add, coeff_C_mul, ha_lin.2, hb_lin.2]
    have h0 : M01 * (ax * M01 + ay * M11) + M11 * (bx * M01 + by_ * M11) = 0 := by
      linear_combination M01 * he4 - M11 * he3
    rw [h0, mul_zero]
  have ha'_split : a' = C μ₂ * X 1 + (a' - C μ₂ * X 1) := by ring
  have hb'_split : b' = -(C μ₁ * X 0) + (b' + C μ₁ * X 0) := by ring
  rw [ha'_split, hb'_split]
  refine isNonDicriticalGerm_of_diagonalized μ₁ μ₂ hres (a' - C μ₂ * X 1) (b' + C μ₁ * X 0) ?_ ?_
  · intro e he
    have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
      have h01 : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by
        simp only [totalDeg] at he; omega
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
    rcases hcases with rfl | rfl | rfl
    · simp [map_sub, coeff_zero_eq_constantCoeff, ha'0, constantCoeff_X]
    · simp [map_sub, coeff_C_mul, ha'_10, coeff_X_eq]
    · simp [map_sub, coeff_C_mul, ha'_01, coeff_X_eq]
  · intro e he
    have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
      have h01 : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by
        simp only [totalDeg] at he; omega
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
    rcases hcases with rfl | rfl | rfl
    · simp [map_add, coeff_zero_eq_constantCoeff, hb'0, constantCoeff_X]
    · simp [map_add, coeff_C_mul, hb'_10, coeff_X_eq]
    · simp [map_add, coeff_C_mul, hb'_01, coeff_X_eq]

end LogarithmicRigidity
