/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import LogarithmicRigidity.FormalSeparatrix

/-!
# Formal Blow-Up Core Calculus in `ℂ[[X₀, X₁]]`

General formal power series criteria for non-dicritical germs, coordinate-axis normal forms,
primality of `X₀` and `X₁`, blow-up chart factorization (`blowX_factor`, `blowV_factor`),
and order-of-vanishing cofactor bounds.
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-! ## 1. Eigenvalue Non-Resonance Criterion and Axis-Normal-Form Divisibility -/

/-- Any local foliation germ `a dx + b dy` on `(ℂ², 0)` whose Jacobian has eigenvalues
`μ₁, μ₂` satisfying `s μ₁ ≠ r μ₂` for all `r, s ≥ 1` is non-dicritical. -/
theorem isNonDicriticalGerm_of_eigenvalues (a b : MvPowerSeries (Fin 2) ℂ)
    (ha0 : constantCoeff a = 0) (hb0 : constantCoeff b = 0)
    (μ₁ μ₂ : ℂ)
    (hsum : μ₁ + μ₂ =
      -(coeff (Finsupp.single 0 1) b) + coeff (Finsupp.single 1 1) a)
    (hprod : μ₁ * μ₂ =
      (-(coeff (Finsupp.single 0 1) b)) * coeff (Finsupp.single 1 1) a -
      (-(coeff (Finsupp.single 1 1) b)) * coeff (Finsupp.single 0 1) a)
    (hres : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → (s : ℂ) * μ₁ ≠ (r : ℂ) * μ₂) :
    IsNonDicriticalGerm a b := by
  set bx := coeff (Finsupp.single 0 1) b
  set by_ := coeff (Finsupp.single 1 1) b
  set ax := coeff (Finsupp.single 0 1) a
  set ay := coeff (Finsupp.single 1 1) a
  have h01_ne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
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
  have hsubC : ∀ {Ψ' : Fin 2 → MvPowerSeries (Fin 2) ℂ} (h : HasSubst Ψ') (c : ℂ),
      substAlgHom (R := ℂ) h (C c) = C c :=
    fun h c ↦ AlgHom.commutes (substAlgHom (R := ℂ) h) c
  have hΨΦ : ∀ j, subst Ψ (Φ j) = X j := by
    intro j
    rw [← MvPowerSeries.coe_substAlgHom (R := ℂ) hsubΨ]
    fin_cases j
    · dsimp only [Φ, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [AlgHom.map_add, AlgHom.map_mul, AlgHom.map_mul, hsubC, hsubC,
        substAlgHom_X, substAlgHom_X]
      dsimp only [Ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show C M00 * (C (d⁻¹ * M11) * X 0 + C (-(d⁻¹ * M01)) * X 1) +
          C M01 * (C (-(d⁻¹ * M10)) * X 0 + C (d⁻¹ * M00) * X 1) =
          (C M00 * C (d⁻¹ * M11) + C M01 * C (-(d⁻¹ * M10))) * X 0 +
          (C M00 * C (-(d⁻¹ * M01)) + C M01 * C (d⁻¹ * M00)) * X 1 by ring]
      simp only [← map_mul, ← map_add]
      have h0 : M00 * -(d⁻¹ * M01) + M01 * (d⁻¹ * M00) = 0 := by ring
      have h2 : M00 * (d⁻¹ * M11) + M01 * -(d⁻¹ * M10) = d⁻¹ * d := by dsimp [d]; ring
      rw [h0, h2, inv_mul_cancel₀ hd, map_zero, map_one, zero_mul, one_mul, add_zero]
    · dsimp only [Φ, Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      rw [AlgHom.map_add, AlgHom.map_mul, AlgHom.map_mul, hsubC, hsubC,
        substAlgHom_X, substAlgHom_X]
      dsimp only [Ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show C M10 * (C (d⁻¹ * M11) * X 0 + C (-(d⁻¹ * M01)) * X 1) +
          C M11 * (C (-(d⁻¹ * M10)) * X 0 + C (d⁻¹ * M00) * X 1) =
          (C M10 * C (d⁻¹ * M11) + C M11 * C (-(d⁻¹ * M10))) * X 0 +
          (C M10 * C (-(d⁻¹ * M01)) + C M11 * C (d⁻¹ * M00)) * X 1 by ring]
      simp only [← map_mul, ← map_add]
      have h0 : M10 * (d⁻¹ * M11) + M11 * -(d⁻¹ * M10) = 0 := by ring
      have h2 : M10 * -(d⁻¹ * M01) + M11 * (d⁻¹ * M00) = d⁻¹ * d := by dsimp [d]; ring
      rw [h0, h2, inv_mul_cancel₀ hd, map_zero, map_one, zero_mul, one_mul, zero_add]
  have hΦΨ : ∀ j, subst Φ (Ψ j) = X j := by
    intro j
    rw [← MvPowerSeries.coe_substAlgHom (R := ℂ) hsubΦ]
    fin_cases j
    · dsimp only [Ψ, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [AlgHom.map_add, AlgHom.map_mul, AlgHom.map_mul, hsubC, hsubC,
        substAlgHom_X, substAlgHom_X]
      dsimp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show C (d⁻¹ * M11) * (C M00 * X 0 + C M01 * X 1) +
          C (-(d⁻¹ * M01)) * (C M10 * X 0 + C M11 * X 1) =
          (C (d⁻¹ * M11) * C M00 + C (-(d⁻¹ * M01)) * C M10) * X 0 +
          (C (d⁻¹ * M11) * C M01 + C (-(d⁻¹ * M01)) * C M11) * X 1 by ring]
      simp only [← map_mul, ← map_add]
      have h0 : d⁻¹ * M11 * M01 + -(d⁻¹ * M01) * M11 = 0 := by ring
      have h2 : d⁻¹ * M11 * M00 + -(d⁻¹ * M01) * M10 = d⁻¹ * d := by dsimp [d]; ring
      rw [h0, h2, inv_mul_cancel₀ hd, map_zero, map_one, zero_mul, one_mul, add_zero]
    · dsimp only [Ψ, Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      rw [AlgHom.map_add, AlgHom.map_mul, AlgHom.map_mul, hsubC, hsubC,
        substAlgHom_X, substAlgHom_X]
      dsimp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show C (-(d⁻¹ * M10)) * (C M00 * X 0 + C M01 * X 1) +
          C (d⁻¹ * M00) * (C M10 * X 0 + C M11 * X 1) =
          (C (-(d⁻¹ * M10)) * C M00 + C (d⁻¹ * M00) * C M10) * X 0 +
          (C (-(d⁻¹ * M10)) * C M01 + C (d⁻¹ * M00) * C M11) * X 1 by ring]
      simp only [← map_mul, ← map_add]
      have h0 : -(d⁻¹ * M10) * M00 + d⁻¹ * M00 * M10 = 0 := by ring
      have h2 : -(d⁻¹ * M10) * M01 + d⁻¹ * M00 * M11 = d⁻¹ * d := by dsimp [d]; ring
      rw [h0, h2, inv_mul_cancel₀ hd, map_zero, map_one, zero_mul, one_mul, zero_add]
  refine isNonDicriticalGerm_of_equiv Φ Ψ hΦ0 hΨ0 hΨΦ hΦΨ a b ?_
  have hu : IsUnit (C d⁻¹ : MvPowerSeries (Fin 2) ℂ) :=
    (MvPowerSeries.isUnit_iff_constantCoeff).mpr
      (by rw [constantCoeff_C]; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hd))
  refine isNonDicriticalGerm_of_unit_mul hu ?_
  have hpd00 : psDeriv 0 (Φ 0) = C M00 := by simp [Φ, psDeriv_add, psDeriv_C_mul, psDeriv_X]
  have hpd01 : psDeriv 0 (Φ 1) = C M10 := by simp [Φ, psDeriv_add, psDeriv_C_mul, psDeriv_X]
  have hpd10 : psDeriv 1 (Φ 0) = C M01 := by simp [Φ, psDeriv_add, psDeriv_C_mul, psDeriv_X]
  have hpd11 : psDeriv 1 (Φ 1) = C M11 := by simp [Φ, psDeriv_add, psDeriv_C_mul, psDeriv_X]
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
            coeff_mul_eq_zero_of_totalDeg_lt (k := 1) (m := 1)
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
    · rw [hf_tr _ (by simp [totalDeg])]; simp [Φ, map_add, coeff_C_mul, coeff_X_eq, h01_ne]
    · rw [hf_tr _ (by simp [totalDeg])]; simp [Φ, map_add, coeff_C_mul, coeff_X_eq, h01_ne.symm]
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
    · simp [map_sub, coeff_C_mul, ha'_10, coeff_X_eq, h01_ne]
    · simp [map_sub, coeff_C_mul, ha'_01]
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
    · simp [map_add, coeff_C_mul, hb'_10]
    · simp [map_add, coeff_C_mul, hb'_01, coeff_X_eq, h01_ne.symm]

/-- Axis-normal-form divisibility without requiring irreducibility of `g`:
any `g ∈ ℂ[[x, y]]` with `g(0, 0) = 0` dividing `X₁(μ₂ + a₁) ∂_y g + X₀(μ₁ + b₁) ∂_x g`
under non-resonance must be divisible by `X₀` or `X₁`. -/
lemma axis_normal_form_dvd_X0_or_X1 (μ₁ μ₂ : ℂ) (a₁ b₁ : MvPowerSeries (Fin 2) ℂ)
    (ha₁ : constantCoeff a₁ = 0) (hb₁ : constantCoeff b₁ = 0)
    (hres : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → (s : ℂ) * μ₁ ≠ (r : ℂ) * μ₂)
    (g : MvPowerSeries (Fin 2) ℂ) (hg0 : constantCoeff g = 0)
    (hdvd : g ∣ (X 1 * (C μ₂ + a₁) * psDeriv 1 g + X 0 * (C μ₁ + b₁) * psDeriv 0 g)) :
    (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g ∨ (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ g := by
  classical
  by_contra hnot
  push Not at hnot
  have hexU : ∃ r : ℕ, evalU0 g r ≠ 0 := by
    by_contra h; push Not at h; exact hnot.1 ((X0_dvd_iff g).mpr h)
  have hexV : ∃ s : ℕ, evalV0 g s ≠ 0 := by
    by_contra h; push Not at h; exact hnot.2 ((X1_dvd_iff g).mpr h)
  set r := Nat.find hexU
  set s := Nat.find hexV
  have hr_ne : evalU0 g r ≠ 0 := Nat.find_spec hexU
  have hs_ne : evalV0 g s ≠ 0 := Nat.find_spec hexV
  have hr_min : ∀ j < r, evalU0 g j = 0 := fun j hj ↦ by
    by_contra hne; exact Nat.find_min hexU hj hne
  have hs_min : ∀ j < s, evalV0 g j = 0 := fun j hj ↦ by
    by_contra hne; exact Nat.find_min hexV hj hne
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hr_ne
    exact hr_ne (by simpa [evalU0, coeff_zero_eq_constantCoeff] using hg0)
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs_ne
    exact hs_ne (by simpa [evalV0, coeff_zero_eq_constantCoeff] using hg0)
  rcases hdvd with ⟨k, hk⟩
  have h1 : evalU0 (X 1 * (C μ₂ + a₁) * psDeriv 1 g + X 0 * (C μ₁ + b₁) * psDeriv 0 g) r =
      evalU0 (g * k) r := congr_arg (fun f ↦ evalU0 f r) hk
  have hX0_zero : evalU0 (X 0 * ((C μ₁ + b₁) * psDeriv 0 g)) r = 0 :=
    (X0_dvd_iff _).mp ⟨_, rfl⟩ r
  have hr_eq : (r : ℂ) * μ₂ = constantCoeff k := by
    rw [show X 1 * (C μ₂ + a₁) * psDeriv 1 g + X 0 * (C μ₁ + b₁) * psDeriv 0 g =
      X 1 * ((C μ₂ + a₁) * psDeriv 1 g) + X 0 * ((C μ₁ + b₁) * psDeriv 0 g) by ring] at h1
    rw [show evalU0 (X 1 * ((C μ₂ + a₁) * psDeriv 1 g) +
        X 0 * ((C μ₁ + b₁) * psDeriv 0 g)) r =
      evalU0 (X 1 * ((C μ₂ + a₁) * psDeriv 1 g)) r +
      evalU0 (X 0 * ((C μ₁ + b₁) * psDeriv 0 g)) r from rfl] at h1
    rw [hX0_zero, add_zero, evalU0_X1_mul _ r hr_pos] at h1
    have hderiv_min : ∀ j < r - 1, evalU0 (psDeriv 1 g) j = 0 := by
      intro j hj
      simp only [evalU0, coeff_psDeriv, Finsupp.single_eq_same]
      have hadd : Finsupp.single (1 : Fin 2) j + Finsupp.single 1 1 =
          Finsupp.single 1 (j + 1) := by ext i; fin_cases i <;> simp
      rw [hadd]
      change ((j + 1 : ℕ) : ℂ) * evalU0 g (j + 1) = 0
      rw [hr_min (j + 1) (by omega), mul_zero]
    rw [evalU0_mul_min _ _ (r - 1) hderiv_min] at h1
    have hgk : evalU0 (g * k) r = constantCoeff k * evalU0 g r := by
      rw [mul_comm]; exact evalU0_mul_min k g r hr_min
    rw [hgk] at h1
    have hconst : constantCoeff (C μ₂ + a₁) = μ₂ := by simp [ha₁]
    have hderiv_r : evalU0 (psDeriv 1 g) (r - 1) = (r : ℂ) * evalU0 g r := by
      simp only [evalU0, coeff_psDeriv, Finsupp.single_eq_same]
      have hadd : Finsupp.single (1 : Fin 2) (r - 1) + Finsupp.single 1 1 =
          Finsupp.single 1 r := by ext i; fin_cases i <;> simp; omega
      rw [hadd]
      have hn : r - 1 + 1 = r := by omega
      simp [hn]
    rw [hconst, hderiv_r] at h1
    have hmul : ((r : ℂ) * μ₂) * evalU0 g r = constantCoeff k * evalU0 g r := by
      linear_combination h1
    exact mul_right_cancel₀ hr_ne hmul
  have h2 : evalV0 (X 1 * (C μ₂ + a₁) * psDeriv 1 g + X 0 * (C μ₁ + b₁) * psDeriv 0 g) s =
      evalV0 (g * k) s := congr_arg (fun f ↦ evalV0 f s) hk
  have hX1_zero : evalV0 (X 1 * ((C μ₂ + a₁) * psDeriv 1 g)) s = 0 :=
    (X1_dvd_iff _).mp ⟨_, rfl⟩ s
  have hs_eq : (s : ℂ) * μ₁ = constantCoeff k := by
    rw [show X 1 * (C μ₂ + a₁) * psDeriv 1 g + X 0 * (C μ₁ + b₁) * psDeriv 0 g =
      X 1 * ((C μ₂ + a₁) * psDeriv 1 g) + X 0 * ((C μ₁ + b₁) * psDeriv 0 g) by ring] at h2
    rw [show evalV0 (X 1 * ((C μ₂ + a₁) * psDeriv 1 g) +
        X 0 * ((C μ₁ + b₁) * psDeriv 0 g)) s =
      evalV0 (X 1 * ((C μ₂ + a₁) * psDeriv 1 g)) s +
      evalV0 (X 0 * ((C μ₁ + b₁) * psDeriv 0 g)) s from rfl] at h2
    rw [hX1_zero, zero_add, evalV0_X0_mul _ s hs_pos] at h2
    have hderiv_min : ∀ j < s - 1, evalV0 (psDeriv 0 g) j = 0 := by
      intro j hj
      simp only [evalV0, coeff_psDeriv, Finsupp.single_eq_same]
      have hadd : Finsupp.single (0 : Fin 2) j + Finsupp.single 0 1 =
          Finsupp.single 0 (j + 1) := by ext i; fin_cases i <;> simp
      rw [hadd]
      change ((j + 1 : ℕ) : ℂ) * evalV0 g (j + 1) = 0
      rw [hs_min (j + 1) (by omega), mul_zero]
    rw [evalV0_mul_min _ _ (s - 1) hderiv_min] at h2
    have hgk : evalV0 (g * k) s = constantCoeff k * evalV0 g s := by
      rw [mul_comm]; exact evalV0_mul_min k g s hs_min
    rw [hgk] at h2
    have hconst : constantCoeff (C μ₁ + b₁) = μ₁ := by simp [hb₁]
    have hderiv_s : evalV0 (psDeriv 0 g) (s - 1) = (s : ℂ) * evalV0 g s := by
      simp only [evalV0, coeff_psDeriv, Finsupp.single_eq_same]
      have hadd : Finsupp.single (0 : Fin 2) (s - 1) + Finsupp.single 0 1 =
          Finsupp.single 0 s := by ext i; fin_cases i <;> simp; omega
      rw [hadd]
      have hn : s - 1 + 1 = s := by omega
      simp [hn]
    rw [hconst, hderiv_s] at h2
    have hmul : ((s : ℂ) * μ₁) * evalV0 g s = constantCoeff k * evalV0 g s := by
      linear_combination h2
    exact mul_right_cancel₀ hs_ne hmul
  exact hres r s hr_pos hs_pos (hs_eq.trans hr_eq.symm)

/-! ## 2. Primality of `X₀`, `X₁` and Blow-Up Chart Factorization -/

lemma X0_irreducible : Irreducible (X 0 : MvPowerSeries (Fin 2) ℂ) := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
    rw [constantCoeff_X] at h0
    exact zero_ne_one (isUnit_zero_iff.mp h0)
  · intro u v huv
    have hc0 : constantCoeff u * constantCoeff v = 0 := by
      rw [← map_mul, ← huv, constantCoeff_X]
    have hc1 : coeff (Finsupp.single 0 1) (u * v) = 1 := by
      rw [← huv, coeff_X_eq]; simp
    have hsum : coeff (Finsupp.single 0 1) (u * v) =
        constantCoeff u * coeff (Finsupp.single 0 1) v +
        coeff (Finsupp.single 0 1) u * constantCoeff v := by
      rw [coeff_mul]
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have ha : Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 2) 1) =
          {(0, Finsupp.single 0 1), (Finsupp.single 0 1, 0)} := by
        ext ⟨a, b⟩
        simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hab
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hab
          have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hab
          simp at h0 h1
          have ha1 : a 1 = 0 := by omega
          have hb1 : b 1 = 0 := by omega
          have ha0 : a 0 = 0 ∨ a 0 = 1 := by omega
          rcases ha0 with h | h
          · left; constructor <;> ext i <;> fin_cases i <;> simp <;> omega
          · right; constructor <;> ext i <;> fin_cases i <;> simp <;> omega
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      rw [ha, Finset.sum_pair (by simp [hne])]
      simp only [coeff_zero_eq_constantCoeff]
    rw [hsum] at hc1
    rcases mul_eq_zero.mp hc0 with hu0 | hv0
    · right
      rw [hu0, zero_mul, zero_add] at hc1
      have hv_ne : constantCoeff v ≠ 0 := fun h ↦ by rw [h, mul_zero] at hc1; exact zero_ne_one hc1
      exact (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hv_ne)
    · left
      rw [hv0, mul_zero, add_zero] at hc1
      have hu_ne : constantCoeff u ≠ 0 := fun h ↦ by rw [h, zero_mul] at hc1; exact zero_ne_one hc1
      exact (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hu_ne)

lemma X0_prime (u v : MvPowerSeries (Fin 2) ℂ)
    (h : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ u * v) :
    (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ u ∨ (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ v := by
  classical
  by_contra hnot
  push Not at hnot
  have hexU : ∃ r : ℕ, evalU0 u r ≠ 0 := by
    by_contra hc; push Not at hc; exact hnot.1 ((X0_dvd_iff u).mpr hc)
  have hexV : ∃ s : ℕ, evalU0 v s ≠ 0 := by
    by_contra hc; push Not at hc; exact hnot.2 ((X0_dvd_iff v).mpr hc)
  set r := Nat.find hexU
  set s := Nat.find hexV
  have hr_min : ∀ j < r, evalU0 u j = 0 := fun j hj ↦ by
    by_contra hne; exact Nat.find_min hexU hj hne
  have hs_min : ∀ j < s, evalU0 v j = 0 := fun j hj ↦ by
    by_contra hne; exact Nat.find_min hexV hj hne
  have huv : evalU0 (u * v) (r + s) = evalU0 u r * evalU0 v s := by
    simp only [evalU0, coeff_mul]
    rw [Finset.sum_eq_single (Finsupp.single 1 r, Finsupp.single 1 s)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
        one_ne_zero, ↓reduceIte] at h0 h1
      have hx10 : x.1 0 = 0 := by omega
      have hx20 : x.2 0 = 0 := by omega
      have hx1_eq : x.1 = Finsupp.single 1 (x.1 1) := by
        ext i; fin_cases i <;> simp [hx10]
      have hx2_eq : x.2 = Finsupp.single 1 (x.2 1) := by
        ext i; fin_cases i <;> simp [hx20]
      by_cases hlt1 : x.1 1 < r
      · rw [hx1_eq]; change evalU0 u (x.1 1) * _ = 0; rw [hr_min (x.1 1) hlt1, zero_mul]
      · by_cases hlt2 : x.2 1 < s
        · rw [hx2_eq]; change _ * evalU0 v (x.2 1) = 0; rw [hs_min (x.2 1) hlt2, mul_zero]
        · exfalso; apply hne
          exact Prod.ext (hx1_eq ▸ by congr; omega) (hx2_eq ▸ by congr; omega)
    · intro hmem; exfalso; apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext i; fin_cases i <;> simp
  have h0 : evalU0 (u * v) (r + s) = 0 := (X0_dvd_iff (u * v)).mp h (r + s)
  rw [huv] at h0
  exact (mul_ne_zero (Nat.find_spec hexU) (Nat.find_spec hexV)) h0

lemma X0_mul_cancel {f g : MvPowerSeries (Fin 2) ℂ} (h : X 0 * f = X 0 * g) :
    f = g := by
  ext n
  have h1 := congr_arg (coeff (n + Finsupp.single 0 1)) h
  have hcoeff : ∀ p : MvPowerSeries (Fin 2) ℂ,
      coeff (n + Finsupp.single 0 1) (X 0 * p) = coeff n p := by
    intro p
    rw [coeff_mul, Finset.sum_eq_single (Finsupp.single 0 1, n)]
    · rw [coeff_X_eq]; simp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_X_eq]
      split_ifs with hx1
      · exfalso; apply hne
        have hx2 : x.2 = n := by
          ext i
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) hx
          rw [hx1] at this; simp at this ⊢; omega
        exact Prod.ext hx1 hx2
      · simp
    · intro hmem; exfalso; apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal, add_comm]
  rw [hcoeff f, hcoeff g] at h1
  exact h1

lemma X0_pow_mul_cancel {k : ℕ} {f g : MvPowerSeries (Fin 2) ℂ}
    (h : X 0 ^ k * f = X 0 ^ k * g) : f = g := by
  induction k with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at h
    exact ih (X0_mul_cancel h)

lemma X0_pow_dvd_mul_of_not_dvd {k : ℕ} {g u : MvPowerSeries (Fin 2) ℂ}
    (hg : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g))
    (h : X 0 ^ k ∣ g * u) : X 0 ^ k ∣ u := by
  induction k generalizing u with
  | zero => simp
  | succ m ih =>
    have h1 : X 0 ∣ g * u := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero m)) h
    have hu : X 0 ∣ u := (X0_prime g u h1).resolve_left hg
    rcases hu with ⟨u', rfl⟩
    have hm : X 0 ^ m ∣ g * u' := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, X0_mul_cancel ?_⟩
      calc X 0 * (g * u') = g * (X 0 * u') := by ring
        _ = X 0 ^ (m + 1) * q := hq
        _ = X 0 * (X 0 ^ m * q) := by rw [pow_succ']; ring
    rcases ih hm with ⟨w, hw⟩
    exact ⟨w, by rw [hw, pow_succ']; ring⟩

lemma X1_mul_cancel {f g : MvPowerSeries (Fin 2) ℂ} (h : X 1 * f = X 1 * g) :
    f = g := by
  ext n
  have h1 := congr_arg (coeff (n + Finsupp.single 1 1)) h
  have hcoeff : ∀ p : MvPowerSeries (Fin 2) ℂ,
      coeff (n + Finsupp.single 1 1) (X 1 * p) = coeff n p := by
    intro p
    rw [coeff_mul, Finset.sum_eq_single (Finsupp.single 1 1, n)]
    · rw [coeff_X_eq]; simp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_X_eq]
      split_ifs with hx1
      · exfalso; apply hne
        have hx2 : x.2 = n := by
          ext i
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f i) hx
          rw [hx1] at this; simp at this ⊢; omega
        exact Prod.ext hx1 hx2
      · simp
    · intro hmem; exfalso; apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal, add_comm]
  rw [hcoeff f, hcoeff g] at h1
  exact h1

lemma X1_pow_mul_cancel {k : ℕ} {f g : MvPowerSeries (Fin 2) ℂ}
    (h : X 1 ^ k * f = X 1 ^ k * g) : f = g := by
  induction k with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at h
    exact ih (X1_mul_cancel h)

lemma X1_prime (u v : MvPowerSeries (Fin 2) ℂ)
    (h : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ u * v) :
    (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ u ∨ (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ v := by
  classical
  by_contra hnot
  push Not at hnot
  have hexU : ∃ r : ℕ, evalV0 u r ≠ 0 := by
    by_contra hc; push Not at hc; exact hnot.1 ((X1_dvd_iff u).mpr hc)
  have hexV : ∃ s : ℕ, evalV0 v s ≠ 0 := by
    by_contra hc; push Not at hc; exact hnot.2 ((X1_dvd_iff v).mpr hc)
  set r := Nat.find hexU
  set s := Nat.find hexV
  have hr_min : ∀ j < r, evalV0 u j = 0 := fun j hj ↦ by
    by_contra hne; exact Nat.find_min hexU hj hne
  have hs_min : ∀ j < s, evalV0 v j = 0 := fun j hj ↦ by
    by_contra hne; exact Nat.find_min hexV hj hne
  have huv : evalV0 (u * v) (r + s) = evalV0 u r * evalV0 v s := by
    simp only [evalV0, coeff_mul]
    rw [Finset.sum_eq_single (Finsupp.single 0 r, Finsupp.single 0 s)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
        zero_ne_one, ↓reduceIte] at h0 h1
      have hx11 : x.1 1 = 0 := by omega
      have hx21 : x.2 1 = 0 := by omega
      have hx1_eq : x.1 = Finsupp.single 0 (x.1 0) := by
        ext i; fin_cases i <;> simp [hx11]
      have hx2_eq : x.2 = Finsupp.single 0 (x.2 0) := by
        ext i; fin_cases i <;> simp [hx21]
      by_cases hlt1 : x.1 0 < r
      · rw [hx1_eq]; change evalV0 u (x.1 0) * _ = 0; rw [hr_min (x.1 0) hlt1, zero_mul]
      · by_cases hlt2 : x.2 0 < s
        · rw [hx2_eq]; change _ * evalV0 v (x.2 0) = 0; rw [hs_min (x.2 0) hlt2, mul_zero]
        · exfalso; apply hne
          exact Prod.ext (hx1_eq ▸ by congr; omega) (hx2_eq ▸ by congr; omega)
    · intro hmem; exfalso; apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext i; fin_cases i <;> simp
  have h0 : evalV0 (u * v) (r + s) = 0 := (X1_dvd_iff (u * v)).mp h (r + s)
  rw [huv] at h0
  exact (mul_ne_zero (Nat.find_spec hexU) (Nat.find_spec hexV)) h0

lemma X1_pow_dvd_mul_of_not_dvd {k : ℕ} {g u : MvPowerSeries (Fin 2) ℂ}
    (hg : ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ g))
    (h : X 1 ^ k ∣ g * u) : X 1 ^ k ∣ u := by
  induction k generalizing u with
  | zero => simp
  | succ m ih =>
    have h1 : X 1 ∣ g * u := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero m)) h
    have hu : X 1 ∣ u := (X1_prime g u h1).resolve_left hg
    rcases hu with ⟨u', rfl⟩
    have hm : X 1 ^ m ∣ g * u' := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, X1_mul_cancel ?_⟩
      calc X 1 * (g * u') = g * (X 1 * u') := by ring
        _ = X 1 ^ (m + 1) * q := hq
        _ = X 1 * (X 1 ^ m * q) := by rw [pow_succ']; ring
    rcases ih hm with ⟨w, hw⟩
    exact ⟨w, by rw [hw, pow_succ']; ring⟩

lemma exists_totalDeg_coeff_ne_zero (g : MvPowerSeries (Fin 2) ℂ) (hg : g ≠ 0) :
    ∃ n : ℕ, ∃ e : Fin 2 →₀ ℕ, totalDeg e = n ∧ coeff e g ≠ 0 := by
  by_contra h
  push Not at h
  apply hg; ext e
  exact h (totalDeg e) e rfl

lemma coeff_X0_pow_mul' (k : ℕ) (f : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    coeff e (X 0 ^ k * f) =
      if k ≤ e 0 then coeff (e - Finsupp.single 0 k) f else 0 := by
  rw [coeff_mul]
  by_cases hk : k ≤ e 0
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single (Finsupp.single 0 k, e - Finsupp.single 0 k)]
    · rw [X_pow_eq, coeff_monomial]; simp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [X_pow_eq, coeff_monomial]
      split_ifs with hx1
      · exfalso; apply hne
        have hx2 : x.2 = e - Finsupp.single 0 k := by
          ext i; have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m i) hx
          rw [hx1] at this; fin_cases i <;> simp at this ⊢ <;> omega
        exact Prod.ext hx1 hx2
      · simp
    · intro hmem; exfalso; apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext i; fin_cases i <;> simp; omega
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [X_pow_eq, coeff_monomial]
    split_ifs with hx1
    · exfalso
      have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx
      rw [hx1] at this; simp at this; omega
    · simp

lemma coeff_X1_pow_mul' (k : ℕ) (f : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    coeff e (X 1 ^ k * f) =
      if k ≤ e 1 then coeff (e - Finsupp.single 1 k) f else 0 := by
  rw [coeff_mul]
  by_cases hk : k ≤ e 1
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single (Finsupp.single 1 k, e - Finsupp.single 1 k)]
    · rw [X_pow_eq, coeff_monomial]; simp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [X_pow_eq, coeff_monomial]
      split_ifs with hx1
      · exfalso; apply hne
        have hx2 : x.2 = e - Finsupp.single 1 k := by
          ext i; have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m i) hx
          rw [hx1] at this; fin_cases i <;> simp at this ⊢ <;> omega
        exact Prod.ext hx1 hx2
      · simp
    · intro hmem; exfalso; apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext i; fin_cases i <;> simp; omega
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [X_pow_eq, coeff_monomial]
    split_ifs with hx1
    · exfalso
      have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hx
      rw [hx1] at this; simp at this; omega
    · simp

lemma blowX_factor (g : MvPowerSeries (Fin 2) ℂ) (ν : ℕ)
    (hmin : ∀ d : Fin 2 →₀ ℕ, totalDeg d < ν → coeff d g = 0) :
    let gTilde : MvPowerSeries (Fin 2) ℂ := fun e ↦
      if e 1 ≤ e 0 + ν then
        coeff (Finsupp.single 0 (e 0 + ν - e 1) + Finsupp.single 1 (e 1)) g
      else 0
    subst ![X 0, X 0 * X 1] g = X 0 ^ ν * gTilde := by
  classical
  intro gTilde
  let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, X 0 * X 1]
  have hsub : HasSubst Φ :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j
      · exact constantCoeff_X 0
      · simp [Φ, map_mul, constantCoeff_X]
  ext e
  change coeff e (subst Φ g) = coeff e (X 0 ^ ν * gTilde)
  rw [coeff_subst hsub, coeff_X0_pow_mul']
  have hprod : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun s m ↦ (Φ s) ^ m) = X 0 ^ (d 0 + d 1) * X 1 ^ d 1 := by
    intro d
    rw [fin2_finsupp_prod d (fun s m ↦ (Φ s) ^ m) (fun _ ↦ pow_zero _)]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [pow_add]; ring
  by_cases he : e 1 ≤ e 0
  · set d₀ := Finsupp.single (0 : Fin 2) (e 0 - e 1) + Finsupp.single 1 (e 1)
    rw [finsum_eq_single _ d₀]
    · rw [hprod d₀]
      have hd0 : d₀ 0 + d₀ 1 = e 0 := by simp [d₀]; omega
      have hd1 : d₀ 1 = e 1 := by simp [d₀]
      rw [hd0, hd1, coeff_X0_pow_mul_X1_pow, ← fin2_finsupp_eq e]
      simp only [↓reduceIte, smul_eq_mul, mul_one]
      split_ifs with hν
      · set e' : Fin 2 →₀ ℕ := e - Finsupp.single 0 ν
        have he'0 : e' 0 = e 0 - ν := by simp [e']
        have he'1 : e' 1 = e 1 := by simp [e']
        change coeff d₀ g = if e' 1 ≤ e' 0 + ν then _ else 0
        have hle : e' 1 ≤ e' 0 + ν := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        exact congr_arg (fun m ↦ coeff m g) (by
          ext i; fin_cases i <;> simp [d₀, he'0, he'1]; omega)
      · exact hmin d₀ (by change d₀ 0 + d₀ 1 < ν; omega)
    · intro d hd
      rw [hprod d, coeff_X0_pow_mul_X1_pow]
      have hne : e ≠ Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (d 1) := by
        intro hEq; apply hd
        have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
        have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
        simp at h0 h1
        ext i; fin_cases i <;> simp [d₀] <;> omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]
  · have hL : ∑ᶠ d : Fin 2 →₀ ℕ,
        coeff d g • coeff e (d.prod fun s m ↦ (Φ s) ^ m) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      rw [hprod d, coeff_X0_pow_mul_X1_pow]
      have hne : e ≠ Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (d 1) := by
        intro hEq
        have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
        have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
        simp at h0 h1; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]
    rw [hL]
    symm
    split_ifs with hν
    · set e' : Fin 2 →₀ ℕ := e - Finsupp.single 0 ν
      change (if e' 1 ≤ e' 0 + ν then _ else 0) = 0
      rw [ite_eq_right_iff.mpr (fun h ↦ by simp [e'] at h; omega)]
    · rfl

lemma blowV_factor (g : MvPowerSeries (Fin 2) ℂ) (ν : ℕ)
    (hmin : ∀ d : Fin 2 →₀ ℕ, totalDeg d < ν → coeff d g = 0) :
    let gTildeV : MvPowerSeries (Fin 2) ℂ := fun e ↦
      if e 0 ≤ e 1 + ν then
        coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 + ν - e 0)) g
      else 0
    subst ![X 0 * X 1, X 1] g = X 1 ^ ν * gTildeV := by
  classical
  intro gTildeV
  let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0 * X 1, X 1]
  have hsub : HasSubst Φ :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j
      · simp [Φ, map_mul, constantCoeff_X]
      · exact constantCoeff_X 1
  ext e
  change coeff e (subst Φ g) = coeff e (X 1 ^ ν * gTildeV)
  rw [coeff_subst hsub, coeff_X1_pow_mul']
  have hprod : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun s m ↦ (Φ s) ^ m) = X 0 ^ d 0 * X 1 ^ (d 0 + d 1) := by
    intro d
    rw [fin2_finsupp_prod d (fun s m ↦ (Φ s) ^ m) (fun _ ↦ pow_zero _)]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [pow_add]; ring
  by_cases he : e 0 ≤ e 1
  · set d₀ := Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1 - e 0)
    rw [finsum_eq_single _ d₀]
    · rw [hprod d₀]
      have hd0 : d₀ 0 = e 0 := by simp [d₀]
      have hd1 : d₀ 0 + d₀ 1 = e 1 := by simp [d₀]; omega
      rw [hd1, hd0, coeff_X0_pow_mul_X1_pow, ← fin2_finsupp_eq e]
      simp only [↓reduceIte, smul_eq_mul, mul_one]
      split_ifs with hν
      · set e' : Fin 2 →₀ ℕ := e - Finsupp.single 1 ν
        have he'0 : e' 0 = e 0 := by simp [e']
        have he'1 : e' 1 = e 1 - ν := by simp [e']
        change coeff d₀ g = if e' 0 ≤ e' 1 + ν then _ else 0
        have hle : e' 0 ≤ e' 1 + ν := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        exact congr_arg (fun m ↦ coeff m g) (by
          ext i; fin_cases i <;> simp [d₀, he'0, he'1]; omega)
      · exact hmin d₀ (by change d₀ 0 + d₀ 1 < ν; omega)
    · intro d hd
      rw [hprod d, coeff_X0_pow_mul_X1_pow]
      have hne : e ≠ Finsupp.single 0 (d 0) + Finsupp.single 1 (d 0 + d 1) := by
        intro hEq; apply hd
        have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
        have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
        simp at h0 h1
        ext i; fin_cases i <;> simp [d₀] <;> omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]
  · have hL : ∑ᶠ d : Fin 2 →₀ ℕ,
        coeff d g • coeff e (d.prod fun s m ↦ (Φ s) ^ m) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      rw [hprod d, coeff_X0_pow_mul_X1_pow]
      have hne : e ≠ Finsupp.single 0 (d 0) + Finsupp.single 1 (d 0 + d 1) := by
        intro hEq
        have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
        have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
        simp at h0 h1; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]
    rw [hL]
    symm
    split_ifs with hν
    · set e' : Fin 2 →₀ ℕ := e - Finsupp.single 1 ν
      change (if e' 0 ≤ e' 1 + ν then _ else 0) = 0
      rw [ite_eq_right_iff.mpr (fun h ↦ by simp [e'] at h; omega)]
    · rfl

lemma mvPolyToPowerSeries_mul_X (a : MvPolynomial (Fin 2) ℂ) (j : Fin 2) :
    mvPolyToPowerSeries (a * MvPolynomial.X j) = mvPolyToPowerSeries a * X j := by
  classical
  ext e
  change (a * MvPolynomial.X j).coeff e =
    coeff e (mvPolyToPowerSeries a * X j)
  by_cases hej : 1 ≤ e j
  · have hsub' : e - Finsupp.single j 1 + Finsupp.single j 1 = e := by
      ext i; fin_cases i <;> fin_cases j <;> simp at hej ⊢ <;> omega
    conv_lhs => rw [← hsub', MvPolynomial.X, MvPolynomial.coeff_mul_monomial, mul_one]
    rw [coeff_mul, Finset.sum_eq_single (e - Finsupp.single j 1, Finsupp.single j 1)]
    · rw [coeff_X_eq]; simp; rfl
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_X_eq]
      split_ifs with hx2
      · exfalso; apply hne
        have hx1 : x.1 = e - Finsupp.single j 1 := by
          ext i; have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m i) hx
          rw [hx2] at this; fin_cases i <;> fin_cases j <;> simp at this hej ⊢ <;> omega
        exact Prod.ext hx1 hx2
      · simp
    · intro hmem; exfalso; apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact hsub'
  · have he0 : e j = 0 := by omega
    have hL : (a * MvPolynomial.X j).coeff e = 0 := by
      rw [MvPolynomial.X, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hx2
      · exfalso
        have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m j) hx
        rw [← hx2] at this; simp [he0] at this
      · simp
    have hR : coeff e (mvPolyToPowerSeries a * X j) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_X_eq]
      split_ifs with hx2
      · exfalso
        have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m j) hx
        rw [hx2] at this; simp [he0] at this
      · simp
    rw [hL, hR]

noncomputable def mvPolyToPSAlgHom :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ where
  toFun := mvPolyToPowerSeries
  map_one' := by
    ext e; change (1 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e 1
    rw [MvPolynomial.coeff_one, coeff_one]; simp [eq_comm]
  map_mul' p q := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      ext e
      change (p * MvPolynomial.C c).coeff e =
        coeff e (mvPolyToPowerSeries p * mvPolyToPowerSeries (MvPolynomial.C c))
      have hCc : mvPolyToPowerSeries (MvPolynomial.C c) = C c := by
        ext a; change (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff a = coeff a (C c)
        rw [MvPolynomial.coeff_C, coeff_C]; simp [eq_comm]
      rw [hCc, mul_comm (mvPolyToPowerSeries p), coeff_C_mul, mul_comm p, MvPolynomial.coeff_C_mul]
      rfl
    | add a b ha hb =>
      have hadd : ∀ x y, mvPolyToPowerSeries (x + y) =
          mvPolyToPowerSeries x + mvPolyToPowerSeries y := fun x y ↦ by
        ext e
        change (x + y).coeff e = coeff e (mvPolyToPowerSeries x) + coeff e (mvPolyToPowerSeries y)
        rw [AddMonoidAlgebra.coeff_add]; rfl
      rw [mul_add, hadd, ha, hb, hadd, mul_add]
    | mul_X a j ha =>
      rw [← mul_assoc, mvPolyToPowerSeries_mul_X, ha, mvPolyToPowerSeries_mul_X, mul_assoc]
  map_zero' := by
    ext e; change (0 : MvPolynomial (Fin 2) ℂ).coeff e = 0; simp
  map_add' x y := by
    ext e
    change (x + y).coeff e = coeff e (mvPolyToPowerSeries x) + coeff e (mvPolyToPowerSeries y)
    rw [AddMonoidAlgebra.coeff_add]; rfl
  commutes' c := by
    ext e; change (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (C c)
    rw [MvPolynomial.coeff_C, coeff_C]; simp [eq_comm]

lemma subst_mvPolyToPowerSeries (Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ)
    (hΦ : ∀ j, constantCoeff (Φ j) = 0) (P : MvPolynomial (Fin 2) ℂ) :
    subst Φ (mvPolyToPowerSeries P) =
      MvPolynomial.eval₂ (algebraMap ℂ (MvPowerSeries (Fin 2) ℂ)) Φ P := by
  have hsub := hasSubst_of_constantCoeff_zero hΦ
  rw [show mvPolyToPowerSeries P = mvPolyToPSAlgHom P from rfl]
  rw [← MvPowerSeries.coe_substAlgHom (R := ℂ) hsub]
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C]
  | add a b ha hb =>
    rw [map_add, map_add, MvPolynomial.eval₂_add, ha, hb]
  | mul_X a j ha =>
    have hj : mvPolyToPSAlgHom (MvPolynomial.X j) = X j := by
      ext e; change (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X j)
      rw [MvPolynomial.coeff_X, coeff_X_eq]
      split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
    rw [map_mul, map_mul, hj, substAlgHom_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ha]

lemma psDeriv_mvPolyToPowerSeries (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ) :
    psDeriv i (mvPolyToPowerSeries P) = mvPolyToPowerSeries (MvPolynomial.pderiv i P) := by
  ext e
  rw [coeff_psDeriv]
  change ((e i + 1 : ℕ) : ℂ) * P.coeff (e + Finsupp.single i 1) =
    (MvPolynomial.pderiv i P).coeff e
  rw [MvPolynomial.coeff_pderiv]; push_cast; ring

lemma coeff_psDeriv_eq_zero_of_lt {g : MvPowerSeries (Fin 2) ℂ} {ν : ℕ}
    (hg : ∀ d, totalDeg d < ν → coeff d g = 0) (i : Fin 2)
    {d : Fin 2 →₀ ℕ} (hd : totalDeg d + 1 < ν) :
    coeff d (psDeriv i g) = 0 := by
  rw [coeff_psDeriv]
  have hdeg : totalDeg (d + Finsupp.single i 1) < ν := by
    rw [totalDeg_add]
    simp only [totalDeg] at hd
    fin_cases i <;> simp [totalDeg] <;> omega
  rw [hg _ hdeg, mul_zero]

lemma ord_cofactor_ge {P Q g k : MvPowerSeries (Fin 2) ℂ} {m ν : ℕ}
    (hm : 2 ≤ m) (hν : 1 ≤ ν)
    (hP : ∀ d, totalDeg d < m - 1 → coeff d P = 0)
    (hQ : ∀ d, totalDeg d < m - 1 → coeff d Q = 0)
    (hg_min : ∀ d, totalDeg d < ν → coeff d g = 0)
    (hg_ex : ∃ d, totalDeg d = ν ∧ coeff d g ≠ 0)
    (hk : P * psDeriv 0 g + Q * psDeriv 1 g = k * g) :
    ∀ d, totalDeg d < m - 2 → coeff d k = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨dk0, hdk_lt, hdk_ne⟩ := hnot
  have hexK : ∃ n : ℕ, ∃ d : Fin 2 →₀ ℕ, totalDeg d = n ∧ coeff d k ≠ 0 :=
    ⟨totalDeg dk0, dk0, rfl, hdk_ne⟩
  set νk := Nat.find hexK
  have hνk_le : νk ≤ totalDeg dk0 := Nat.find_le ⟨dk0, rfl, hdk_ne⟩
  have hk_min : ∀ d, totalDeg d < νk → coeff d k = 0 := fun d hd ↦ by
    by_contra hne; exact Nat.find_min hexK hd ⟨d, rfl, hne⟩
  obtain ⟨dk', hdk'_deg, hdk'_ne⟩ := Nat.find_spec hexK
  have hdk'_sum : dk' 0 + dk' 1 = νk := hdk'_deg
  have hexAk : ∃ a : ℕ, a ≤ νk ∧
      coeff (Finsupp.single 0 a + Finsupp.single 1 (νk - a)) k ≠ 0 := by
    refine ⟨dk' 0, by omega, ?_⟩
    have heq : Finsupp.single (0 : Fin 2) (dk' 0) + Finsupp.single 1 (νk - dk' 0) = dk' := by
      ext i; fin_cases i <;> simp; omega
    rwa [heq]
  set ak := Nat.find hexAk
  have hak_le : ak ≤ νk := (Nat.find_spec hexAk).1
  have hak_ne : coeff (Finsupp.single 0 ak + Finsupp.single 1 (νk - ak)) k ≠ 0 :=
    (Nat.find_spec hexAk).2
  have hak_min : ∀ a < ak, coeff (Finsupp.single 0 a + Finsupp.single 1 (νk - a)) k = 0 :=
    fun a ha ↦ by by_contra hne; exact Nat.find_min hexAk ha ⟨by omega, hne⟩
  obtain ⟨dg', hdg'_deg, hdg'_ne⟩ := hg_ex
  have hdg'_sum : dg' 0 + dg' 1 = ν := hdg'_deg
  have hexAg : ∃ a : ℕ, a ≤ ν ∧
      coeff (Finsupp.single 0 a + Finsupp.single 1 (ν - a)) g ≠ 0 := by
    refine ⟨dg' 0, by omega, ?_⟩
    have heq : Finsupp.single (0 : Fin 2) (dg' 0) + Finsupp.single 1 (ν - dg' 0) = dg' := by
      ext i; fin_cases i <;> simp; omega
    rwa [heq]
  set ag := Nat.find hexAg
  have hag_le : ag ≤ ν := (Nat.find_spec hexAg).1
  have hag_ne : coeff (Finsupp.single 0 ag + Finsupp.single 1 (ν - ag)) g ≠ 0 :=
    (Nat.find_spec hexAg).2
  have hag_min : ∀ a < ag, coeff (Finsupp.single 0 a + Finsupp.single 1 (ν - a)) g = 0 :=
    fun a ha ↦ by by_contra hne; exact Nat.find_min hexAg ha ⟨by omega, hne⟩
  set dk := Finsupp.single (0 : Fin 2) ak + Finsupp.single 1 (νk - ak)
  set dg := Finsupp.single (0 : Fin 2) ag + Finsupp.single 1 (ν - ag)
  have hLHS : coeff (dk + dg) (P * psDeriv 0 g + Q * psDeriv 1 g) = 0 := by
    have hdeg_lt : totalDeg (dk + dg) < (m - 1) + (ν - 1) := by
      rw [totalDeg_add]
      have h1 : totalDeg dk = νk := by simp [dk, totalDeg]; omega
      have h2 : totalDeg dg = ν := by simp [dg, totalDeg]; omega
      omega
    rw [map_add,
      coeff_mul_eq_zero_of_totalDeg_lt hP
        (fun d hd ↦ coeff_psDeriv_eq_zero_of_lt hg_min 0 (by omega)) hdeg_lt,
      coeff_mul_eq_zero_of_totalDeg_lt hQ
        (fun d hd ↦ coeff_psDeriv_eq_zero_of_lt hg_min 1 (by omega)) hdeg_lt,
      add_zero]
  have hRHS : coeff (dk + dg) (k * g) = coeff dk k * coeff dg g := by
    rw [coeff_mul, Finset.sum_eq_single (dk, dg)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hdk_deg : totalDeg dk = νk := by simp [dk, totalDeg]; omega
      have hdg_deg : totalDeg dg = ν := by simp [dg, totalDeg]; omega
      have hsum : totalDeg x.1 + totalDeg x.2 = νk + ν := by
        rw [← totalDeg_add, hx, totalDeg_add, hdk_deg, hdg_deg]
      by_cases hx1 : totalDeg x.1 < νk
      · rw [hk_min x.1 hx1, zero_mul]
      · by_cases hx2 : totalDeg x.2 < ν
        · rw [hg_min x.2 hx2, mul_zero]
        · have hx1_eq : totalDeg x.1 = νk := by omega
          have hx2_eq : totalDeg x.2 = ν := by omega
          have hx0_sum : x.1 0 + x.2 0 = ak + ag := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
            simp only [dk, dg, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
              one_ne_zero, add_zero] at this
            exact this
          by_cases hxa : x.1 0 < ak
          · have hx1_fmt : x.1 = Finsupp.single 0 (x.1 0) + Finsupp.single 1 (νk - x.1 0) := by
              have h1 : x.1 0 + x.1 1 = νk := hx1_eq
              ext i; fin_cases i <;> simp; omega
            rw [hx1_fmt, hak_min (x.1 0) hxa, zero_mul]
          · by_cases hya : x.2 0 < ag
            · have hx2_fmt : x.2 = Finsupp.single 0 (x.2 0) + Finsupp.single 1 (ν - x.2 0) := by
                have h2 : x.2 0 + x.2 1 = ν := hx2_eq
                ext i; fin_cases i <;> simp; omega
              rw [hx2_fmt, hag_min (x.2 0) hya, mul_zero]
            · exfalso; apply hne
              refine Prod.ext ?_ ?_
              · have h1 : x.1 0 + x.1 1 = νk := hx1_eq
                ext i; fin_cases i <;> simp [dk] <;> omega
              · have h2 : x.2 0 + x.2 1 = ν := hx2_eq
                ext i; fin_cases i <;> simp [dg] <;> omega
    · intro hmem; exfalso; apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
  rw [hk, hRHS] at hLHS
  exact mul_ne_zero hak_ne hag_ne hLHS

lemma prime_pow_dvd_mul_right {R : Type*} [CommRing R] [IsDomain R]
    {p a b : R} (hp : Prime p) (hna : ¬ (p ∣ a)) :
    ∀ k : ℕ, p ^ k ∣ a * b → p ^ k ∣ b := by
  intro k h
  induction k generalizing b with
  | zero => simp
  | succ r ih =>
    have h1 : p ∣ a * b := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero r)) h
    have hb : p ∣ b := (hp.dvd_or_dvd h1).resolve_left hna
    rcases hb with ⟨b', rfl⟩
    have hr : p ^ r ∣ a * b' := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, mul_left_cancel₀ hp.ne_zero ?_⟩
      calc p * (a * b') = a * (p * b') := by ring
        _ = p ^ (r + 1) * q := hq
        _ = p * (p ^ r * q) := by rw [pow_succ']; ring
    rcases ih hr with ⟨w, hw⟩
    exact ⟨w, by rw [hw, pow_succ']; ring⟩

lemma poly_dvd_deriv_imp_root {P : Polynomial ℂ} (hP0 : P ≠ 0)
    (hdeg : 1 ≤ P.natDegree) {m : ℕ} (hm : m ≠ 0)
    (hdvd : P ∣ Polynomial.C (m : ℂ) * (1 - Polynomial.X ^ m) * P.derivative) :
    ∃ ζ : ℂ, P.IsRoot ζ ∧ ζ ^ m = 1 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P (by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega)
  refine ⟨ζ, hζ, ?_⟩
  by_contra hζm
  set k := P.rootMultiplicity ζ
  have hk_pos : 1 ≤ k := (Polynomial.rootMultiplicity_pos hP0).mpr hζ
  have hpow_dvd : (Polynomial.X - Polynomial.C ζ) ^ k ∣ P :=
    Polynomial.pow_rootMultiplicity_dvd P ζ
  have ⟨Q, hQ⟩ := hpow_dvd
  have hQ_ne : Q.eval ζ ≠ 0 := by
    intro hQ0
    have hXQ : Polynomial.X - Polynomial.C ζ ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ0
    rcases hXQ with ⟨Q', hQ'⟩
    have hdvd1 : (Polynomial.X - Polynomial.C ζ) ^ (k + 1) ∣ P :=
      ⟨Q', by rw [hQ, hQ', pow_succ]; ring⟩
    have := (Polynomial.le_rootMultiplicity_iff hP0).mpr hdvd1
    omega
  have hnot_dvd_factor : ¬ ((Polynomial.X - Polynomial.C ζ) ∣
      Polynomial.C (m : ℂ) * (1 - Polynomial.X ^ m)) := by
    intro hd
    have h0 := Polynomial.dvd_iff_isRoot.mp hd
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] at h0
    rcases mul_eq_zero.mp h0 with hm0 | h1
    · exact (Nat.cast_ne_zero.mpr hm) hm0
    · exact hζm (sub_eq_zero.mp h1).symm
  have hprime : Prime (Polynomial.X - Polynomial.C ζ) :=
    (Polynomial.irreducible_X_sub_C ζ).prime
  have hdvd_deriv : (Polynomial.X - Polynomial.C ζ) ^ k ∣ P.derivative :=
    prime_pow_dvd_mul_right hprime hnot_dvd_factor k (dvd_trans hpow_dvd hdvd)
  have hderiv : P.derivative =
      Polynomial.C (k : ℂ) * (Polynomial.X - Polynomial.C ζ) ^ (k - 1) * Q +
      (Polynomial.X - Polynomial.C ζ) ^ k * Q.derivative := by
    rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
  rw [hderiv] at hdvd_deriv
  have hdvd_term : (Polynomial.X - Polynomial.C ζ) ^ k ∣
      Polynomial.C (k : ℂ) * (Polynomial.X - Polynomial.C ζ) ^ (k - 1) * Q := by
    have := dvd_sub hdvd_deriv (dvd_mul_right ((Polynomial.X - Polynomial.C ζ) ^ k) Q.derivative)
    simpa [add_sub_cancel_right] using this
  rcases hdvd_term with ⟨R, hR⟩
  have hpow_k : (Polynomial.X - Polynomial.C ζ) ^ k =
      (Polynomial.X - Polynomial.C ζ) ^ (k - 1) * (Polynomial.X - Polynomial.C ζ) := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hne_pow : (Polynomial.X - Polynomial.C ζ) ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero ζ)
  have hfac : Polynomial.C (k : ℂ) * Q = (Polynomial.X - Polynomial.C ζ) * R := by
    apply mul_left_cancel₀ hne_pow
    calc (Polynomial.X - Polynomial.C ζ) ^ (k - 1) * (Polynomial.C (k : ℂ) * Q)
        = Polynomial.C (k : ℂ) * (Polynomial.X - Polynomial.C ζ) ^ (k - 1) * Q := by ring
      _ = (Polynomial.X - Polynomial.C ζ) ^ k * R := hR
      _ = (Polynomial.X - Polynomial.C ζ) ^ (k - 1) * ((Polynomial.X - Polynomial.C ζ) * R) := by
        rw [hpow_k]; ring
  have hev := congr_arg (Polynomial.eval ζ) hfac
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, sub_self, zero_mul] at hev
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hQ_ne) hev

lemma v_chart_no_root_zero {c : ℂ} (hc : c ≠ 0) {ν m : ℕ} (hν : 1 ≤ ν) (hm : m ≠ 0)
    (hdvd : Polynomial.C c * Polynomial.X ^ ν ∣
      Polynomial.C (m : ℂ) * (1 - Polynomial.X ^ m) *
        (Polynomial.C c * Polynomial.X ^ ν).derivative) : False := by
  have hderiv : (Polynomial.C c * Polynomial.X ^ ν).derivative =
      Polynomial.C c * Polynomial.C (ν : ℂ) * Polynomial.X ^ (ν - 1) := by
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.C_mul]
  rw [hderiv] at hdvd
  rcases hdvd with ⟨K, hK⟩
  have hpow : (Polynomial.X : Polynomial ℂ) ^ ν =
      (Polynomial.X : Polynomial ℂ) ^ (ν - 1) * Polynomial.X := by
    rw [← pow_succ, show ν - 1 + 1 = ν by omega]
  have hne : Polynomial.C c * (Polynomial.X : Polynomial ℂ) ^ (ν - 1) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero _ Polynomial.X_ne_zero)
  have hfac : Polynomial.X * K =
      Polynomial.C (m : ℂ) * (1 - Polynomial.X ^ m) * Polynomial.C (ν : ℂ) := by
    apply mul_left_cancel₀ hne
    have h1 : (Polynomial.C c * (Polynomial.X : Polynomial ℂ) ^ (ν - 1)) * (Polynomial.X * K) =
        Polynomial.C c * Polynomial.X ^ ν * K := by rw [hpow]; ring
    have h2 : Polynomial.C (m : ℂ) * (1 - Polynomial.X ^ m) *
          (Polynomial.C c * Polynomial.C (ν : ℂ) * (Polynomial.X : Polynomial ℂ) ^ (ν - 1)) =
        (Polynomial.C c * (Polynomial.X : Polynomial ℂ) ^ (ν - 1)) *
          (Polynomial.C (m : ℂ) * (1 - Polynomial.X ^ m) * Polynomial.C (ν : ℂ)) := by ring
    rw [h1, ← hK, h2]
  have hev := congr_arg (Polynomial.eval (0 : ℂ)) hfac
  simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, zero_pow hm, sub_zero,
    mul_one] at hev
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr (by omega))) hev.symm

end LogarithmicRigidity
