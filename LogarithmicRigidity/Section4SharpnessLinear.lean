/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import LogarithmicRigidity.FormalSeparatrix
import LogarithmicRigidity.Section6ProjectiveFull

/-!
# Section 4: Sharpness of Theorem 1.2 for `m = 1` (Linear Focus)

Constructs the explicit degree-1 real planar linear focus `𝒳 = (x - y) ∂_x + (x + y) ∂_y`
(`linearFocusVF`) and proves unconditionally (zero custom axioms, zero `sorry`):
1. `linearFocusVF.IsStandardDeg 1`
2. `linearFocusVF.InducesSaturatedFoliation 1 1 linearFocusForm`
3. Every singularity of `linearFocusForm` in `ℂℙ²` (`[0 : 0 : 1]` with `τ = 2`, and
   `[1 : ±i : 0]` with `τ = (7 ∓ i) / 2`) is non-dicritical via `lemma_2_1_nondicritical_germ`.
4. `linearFocusVF` has zero periodic orbits (`d/dt (x² + y²) = 2(x² + y²) > 0`), hence
   `linearFocusVF.algebraicLimitCycleSet = ∅`, `Finite`, and `ncard = 0 = Hnodal 1`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-- The linear focus `𝒳 = (x - y) ∂_x + (x + y) ∂_y` of affine degree `1`. -/
noncomputable def linearFocusVF : PlanarPolyVF where
  P := X 0 - X 1
  Q := X 0 + X 1

/-- The induced saturated degree-1 homogeneous 1-form
`ω = Z (X + Y) dX - Z (X - Y) dY - (X² + Y²) dZ`. -/
noncomputable def linearFocusForm : HomogOneForm 1 where
  A := X 2 * (X 0 + X 1)
  B := -(X 2 * (X 0 - X 1))
  C := -(X 0 ^ 2 + X 1 ^ 2)
  homA := by
    simpa using (isHomogeneous_X ℂ (2 : Fin 3)).mul
      ((isHomogeneous_X ℂ (0 : Fin 3)).add (isHomogeneous_X ℂ (1 : Fin 3)))
  homB := by
    refine IsHomogeneous.neg ?_
    simpa using (isHomogeneous_X ℂ (2 : Fin 3)).mul
      ((isHomogeneous_X ℂ (0 : Fin 3)).sub (isHomogeneous_X ℂ (1 : Fin 3)))
  homC := by
    refine IsHomogeneous.neg ?_
    have h0 : (X 0 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℂ (0 : Fin 3)).pow 2
    have h1 : (X 1 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℂ (1 : Fin 3)).pow 2
    exact h0.add h1
  euler := by ring

lemma linearFocusVF_isStandardDeg : linearFocusVF.IsStandardDeg 1 := by
  unfold PlanarPolyVF.IsStandardDeg linearFocusVF
  have hP_le : (X 0 - X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    le_trans (totalDegree_sub _ _) (max_le (by simp) (by simp))
  have hQ_le : (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    le_trans (totalDegree_add _ _) (max_le (by simp) (by simp))
  have hP_ge : 1 ≤ (X 0 - X 1 : MvPolynomial (Fin 2) ℝ).totalDegree := by
    have hmem : Finsupp.single (0 : Fin 2) 1 ∈ (X 0 - X 1 : MvPolynomial (Fin 2) ℝ).support := by
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_X]
      simp [show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this]
    have h := le_totalDegree hmem
    rw [Finsupp.sum_single_index (by simp)] at h
    exact h
  have hQ_ge : 1 ≤ (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree := by
    have hmem : Finsupp.single (0 : Fin 2) 1 ∈ (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).support := by
      rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_X]
      simp [show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this]
    have h := le_totalDegree hmem
    rw [Finsupp.sum_single_index (by simp)] at h
    exact h
  exact le_antisymm (max_le hP_le hQ_le) (le_max_of_le_left hP_ge)

private lemma eq_C_of_totalDegree_zero' {p : MvPolynomial (Fin 3) ℂ}
    (h : p.totalDegree = 0) : p = C (p.coeff 0) := by
  ext e
  by_cases he : e = 0
  · subst he; simp
  · rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm he)]
    by_contra hne
    have hle : e.sum (fun _ n ↦ n) ≤ 0 := h ▸ le_totalDegree (mem_support_iff.mpr hne)
    apply he
    ext i
    have hi : e i ≤ e.sum (fun _ n ↦ n) := by
      by_cases h0 : e i = 0
      · rw [h0]; exact Nat.zero_le _
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
    exact Nat.eq_zero_of_le_zero (le_trans hi hle)

lemma linearFocusForm_isSaturated : linearFocusForm.IsSaturated := by
  intro H hA hB hC
  have hX2_lin : ∀ (a b : MvPolynomial (Fin 3) ℂ),
      H ∣ X 2 * a → H ∣ X 2 * b → H ∣ X 2 * (a + b) := fun a b ha hb ↦ by
    rw [mul_add]; exact dvd_add ha hb
  have hX2_X0 : H ∣ X 2 * X 0 := by
    rcases hA with ⟨qA, hqA⟩
    rcases hB with ⟨qB, hqB⟩
    refine ⟨C (2 : ℂ)⁻¹ * (qA - qB), ?_⟩
    dsimp only [linearFocusForm] at hqA hqB
    have h2 : (C (2 : ℂ)⁻¹ : MvPolynomial (Fin 3) ℂ) * (2 : MvPolynomial (Fin 3) ℂ) = 1 := by
      rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from rfl, ← map_mul,
        inv_mul_cancel₀ (by norm_num), map_one]
    linear_combination C (2 : ℂ)⁻¹ * hqA - C (2 : ℂ)⁻¹ * hqB - (X 2 * X 0) * h2
  have hX2_X1 : H ∣ X 2 * X 1 := by
    rcases hA with ⟨qA, hqA⟩
    rcases hB with ⟨qB, hqB⟩
    refine ⟨C (2 : ℂ)⁻¹ * (qA + qB), ?_⟩
    dsimp only [linearFocusForm] at hqA hqB
    have h2 : (C (2 : ℂ)⁻¹ : MvPolynomial (Fin 3) ℂ) * (2 : MvPolynomial (Fin 3) ℂ) = 1 := by
      rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from rfl, ← map_mul,
        inv_mul_cancel₀ (by norm_num), map_one]
    linear_combination C (2 : ℂ)⁻¹ * hqA + C (2 : ℂ)⁻¹ * hqB - (X 2 * X 1) * h2
  have hC' : H ∣ X 0 ^ 2 + X 1 ^ 2 := by
    rcases hC with ⟨q, hq⟩
    exact ⟨-q, by dsimp only [linearFocusForm] at hq; linear_combination -hq⟩
  by_contra hnu
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (by
    intro h0; subst h0; rcases hC' with ⟨q, hq⟩
    have h1 := congr_arg (eval ![1, 0, 0]) hq; simp at h1)
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hpX2_0 : p ∣ X 2 * X 0 := dvd_trans hp_dvd hX2_X0
  have hpX2_1 : p ∣ X 2 * X 1 := dvd_trans hp_dvd hX2_X1
  have hpC' : p ∣ X 0 ^ 2 + X 1 ^ 2 := dvd_trans hp_dvd hC'
  rcases hp_prime.dvd_or_dvd hpX2_0 with hp2 | hp0
  · rcases hp2 with ⟨q, hq⟩
    have hq_unit : IsUnit q := by
      have hdeg := congr_arg totalDegree hq
      rw [totalDegree_X, totalDegree_mul_of_isDomain hp_irr.ne_zero
        (by intro h0; rw [h0, mul_zero] at hq; exact X_ne_zero 2 hq)] at hdeg
      have hp_pos : 1 ≤ p.totalDegree := by
        by_contra h0; push Not at h0
        have hpC := eq_C_of_totalDegree_zero' (Nat.lt_one_iff.mp h0)
        rw [hpC] at hp_irr
        exact hp_irr.not_isUnit ((isUnit_iff_ne_zero.mpr (by
          intro hc; exact hp_irr.ne_zero (by rw [hc, map_zero]))).map C)
      have hq0 : q.totalDegree = 0 := by omega
      rw [eq_C_of_totalDegree_zero' hq0]
      exact (isUnit_iff_ne_zero.mpr (by
        intro hc; rw [eq_C_of_totalDegree_zero' hq0, hc, map_zero, mul_zero] at hq
        exact X_ne_zero 2 hq)).map C
    have hX2_dvd_p : (X 2 : MvPolynomial (Fin 3) ℂ) ∣ p :=
      ⟨↑hq_unit.unit⁻¹, by rw [hq, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
    rcases dvd_trans hX2_dvd_p hpC' with ⟨r, hr⟩
    have h1 := congr_arg (eval ![1, 0, 0]) hr; simp at h1
  · rcases hp0 with ⟨q, hq⟩
    have hq_unit : IsUnit q := by
      have hdeg := congr_arg totalDegree hq
      rw [totalDegree_X, totalDegree_mul_of_isDomain hp_irr.ne_zero
        (by intro h0; rw [h0, mul_zero] at hq; exact X_ne_zero 0 hq)] at hdeg
      have hp_pos : 1 ≤ p.totalDegree := by
        by_contra h0; push Not at h0
        have hpC := eq_C_of_totalDegree_zero' (Nat.lt_one_iff.mp h0)
        rw [hpC] at hp_irr
        exact hp_irr.not_isUnit ((isUnit_iff_ne_zero.mpr (by
          intro hc; exact hp_irr.ne_zero (by rw [hc, map_zero]))).map C)
      have hq0 : q.totalDegree = 0 := by omega
      rw [eq_C_of_totalDegree_zero' hq0]
      exact (isUnit_iff_ne_zero.mpr (by
        intro hc; rw [eq_C_of_totalDegree_zero' hq0, hc, map_zero, mul_zero] at hq
        exact X_ne_zero 0 hq)).map C
    have hX0_dvd_p : (X 0 : MvPolynomial (Fin 3) ℂ) ∣ p :=
      ⟨↑hq_unit.unit⁻¹, by rw [hq, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
    rcases dvd_trans hX0_dvd_p hpC' with ⟨r, hr⟩
    have h1 := congr_arg (eval ![0, 1, 0]) hr; simp at h1

lemma linearFocusVF_inducesSaturatedFoliation :
    linearFocusVF.InducesSaturatedFoliation 1 1 linearFocusForm := by
  refine ⟨linearFocusForm_isSaturated, 1, one_ne_zero,
    by simpa using isHomogeneous_one (Fin 3) ℂ, ?_⟩
  have hp_le : (X 0 - X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    le_trans (totalDegree_sub _ _) (max_le (by simp) (by simp))
  have hq_le : (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    le_trans (totalDegree_add _ _) (max_le (by simp) (by simp))
  have hhom_p : homogenizeC 1 (X 0 - X 1 : MvPolynomial (Fin 2) ℝ) = X 0 - X 1 := by
    apply MvPolynomial.funext; intro u
    unfold homogenizeC
    have hsupp : (X 0 - X 1 : MvPolynomial (Fin 2) ℝ).support =
        {Finsupp.single 0 1, Finsupp.single 1 1} := by
      ext e; simp only [mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
        coeff_sub, coeff_X]
      by_cases h0 : Finsupp.single (0 : Fin 2) 1 = e
      · subst h0; simp [show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 by
          intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this]
      · by_cases h1 : Finsupp.single (1 : Fin 2) 1 = e
        · subst h1; simp [h0]
        · simp [h0, h1, Ne.symm h0, Ne.symm h1]
    rw [hsupp, Finset.sum_pair (by
      intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this)]
    simp only [map_add, eval_monomial, coeff_sub, coeff_X, ↓reduceIte,
      show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this,
      show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this,
      sub_zero, zero_sub, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      add_zero, zero_add, Nat.sub_self, Finsupp.single_zero, map_sub, eval_X]
    simp only [Finsupp.prod, Finsupp.support_single _ one_ne_zero,
      Finset.prod_singleton, Finsupp.single_eq_same, pow_one]; push_cast; ring
  have hhom_q : homogenizeC 1 (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) = X 0 + X 1 := by
    apply MvPolynomial.funext; intro u
    unfold homogenizeC
    have hsupp : (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).support =
        {Finsupp.single 0 1, Finsupp.single 1 1} := by
      ext e; simp only [mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
      by_cases h0 : Finsupp.single (0 : Fin 2) 1 = e
      · subst h0; simp [show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 by
          intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this]
      · by_cases h1 : Finsupp.single (1 : Fin 2) 1 = e
        · subst h1; simp [h0]
        · simp [h0, h1, Ne.symm h0, Ne.symm h1]
    rw [hsupp, Finset.sum_pair (by
      intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this)]
    simp only [map_add, eval_monomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_X, ↓reduceIte,
      show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this,
      show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this,
      add_zero, zero_add, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Nat.sub_self, Finsupp.single_zero, eval_X]
    simp only [Finsupp.prod, Finsupp.support_single _ one_ne_zero,
      Finset.prod_singleton, Finsupp.single_eq_same, pow_one]; push_cast; ring
  have hhom_0 : homogenizeC 1 (0 : MvPolynomial (Fin 2) ℝ) = 0 := by
    simp [homogenizeC]
  refine ⟨X 0 - X 1, X 0 + X 1, 0, hp_le, hq_le, Or.inl rfl,
    by simp [linearFocusVF], by simp [linearFocusVF],
    by simp [linearFocusForm, hhom_q, hhom_0],
    by simp [linearFocusForm, hhom_p, hhom_0],
    by simp [linearFocusForm, hhom_p, hhom_q]; ring⟩

/-- Every singularity of `linearFocusForm` in `ℂℙ²` is non-dicritical. -/
theorem linearFocusForm_all_nondicritical (p : Fin 3 → ℂ)
    (hsing : linearFocusForm.IsSingularAt p) :
    linearFocusForm.IsNonDicriticalAt p := by
  rcases hsing with ⟨hp0, hA, hB, hC⟩
  simp only [linearFocusForm, map_add, map_sub, map_mul, map_neg, map_pow, eval_X] at hA hB hC
  by_cases hp2 : p 2 = 0
  · -- At infinity `Z = 0`: `p 0 ^ 2 + p 1 ^ 2 = 0`, so `p 0 ≠ 0` and `p 1 = ±i * p 0`.
    have hp0_ne : p 0 ≠ 0 := by
      intro h0
      have hp1_sq : p 1 ^ 2 = 0 := by rw [h0] at hC; linear_combination -hC
      have hp1 : p 1 = 0 := sq_eq_zero_iff.mp hp1_sq
      exact hp0 (funext fun i ↦ by fin_cases i <;> assumption)
    have hpm : p 1 = Complex.I * p 0 ∨ p 1 = -(Complex.I * p 0) := by
      have hfac : (p 1 - Complex.I * p 0) * (p 1 + Complex.I * p 0) = 0 := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -hC - p 0 ^ 2 * hI2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linear_combination h1
      · right; linear_combination h2
    -- Use chart `M = ![![0, 0, p 0], ![1, 0, p 1], ![0, 1, 0]]`, `det M = p 0 ≠ 0`.
    let M : Matrix (Fin 3) (Fin 3) ℂ := ![![0, 0, p 0], ![1, 0, p 1], ![0, 1, 0]]
    have hMdet : IsUnit M.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
      simpa [M] using hp0_ne
    refine ⟨M, hMdet, fun i ↦ by fin_cases i <;> simp [M, hp2], ?_⟩
    have hchartA : linearFocusForm.chartA M =
        mvPolyToPowerSeries (-(X 1 * (C (p 0) - (X 0 + C (p 1))))) := by
      unfold HomogOneForm.chartA linearFocusForm
      congr 1; apply MvPolynomial.funext; intro u
      simp only [chartLinearSubst, M, map_add, map_sub, map_mul, map_neg, map_pow,
        eval_C, eval_X, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero]
    have hchartB : linearFocusForm.chartB M =
        mvPolyToPowerSeries (-(C (p 0) ^ 2 + (X 0 + C (p 1)) ^ 2)) := by
      unfold HomogOneForm.chartB linearFocusForm
      congr 1; apply MvPolynomial.funext; intro u
      simp only [chartLinearSubst, M, map_add, map_sub, map_mul, map_neg, map_pow,
        eval_C, eval_X, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero]
    rw [hchartA, hchartB]
    have ha_eq : (-(X 1 * (C (p 0) - (X 0 + C (p 1)))) : MvPolynomial (Fin 2) ℂ) =
        C (p 1 - p 0) * X 1 + X 0 * X 1 := by rw [map_sub]; ring
    have hb_eq : (-(C (p 0) ^ 2 + (X 0 + C (p 1)) ^ 2) : MvPolynomial (Fin 2) ℂ) =
        C (-(2 * p 1)) * X 0 - X 0 ^ 2 := by
      have hp01 : (C (p 0) ^ 2 + C (p 1) ^ 2 : MvPolynomial (Fin 2) ℂ) = 0 := by
        rw [← map_pow, ← map_pow, ← map_add]
        have : p 0 ^ 2 + p 1 ^ 2 = 0 := by linear_combination -hC
        rw [this, map_zero]
      have h2 : (C (-(2 * p 1)) : MvPolynomial (Fin 2) ℂ) = -(2 * C (p 1)) := by
        rw [map_neg, map_mul, map_ofNat]
      rw [h2]; linear_combination -hp01
    rw [ha_eq, hb_eq]
    have hax : MvPowerSeries.coeff (Finsupp.single 0 1)
        (mvPolyToPowerSeries (C (p 1 - p 0) * X 1 + X 0 * X 1)) = 0 := by
      change (C (p 1 - p 0) * X 1 + X 0 * X 1 : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 0 1) = 0
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
        show (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℂ) by
          simp [X, monomial_mul_monomial], coeff_monomial]
      have h1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have h2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 0 1 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      simp [h1, h2]
    have hay : MvPowerSeries.coeff (Finsupp.single 1 1)
        (mvPolyToPowerSeries (C (p 1 - p 0) * X 1 + X 0 * X 1)) = p 1 - p 0 := by
      change (C (p 1 - p 0) * X 1 + X 0 * X 1 : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 1 1) = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
        show (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℂ) by
          simp [X, monomial_mul_monomial], coeff_monomial]
      have h2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 1 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [h2]
    have hbx : MvPowerSeries.coeff (Finsupp.single 0 1)
        (mvPolyToPowerSeries (C (-(2 * p 1)) * X 0 - X 0 ^ 2)) = -(2 * p 1) := by
      change (C (-(2 * p 1)) * X 0 - X 0 ^ 2 : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 0 1) = _
      rw [coeff_sub, coeff_C_mul, coeff_X, X, monomial_pow, coeff_monomial]
      have h2 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [h2]
    have hby : MvPowerSeries.coeff (Finsupp.single 1 1)
        (mvPolyToPowerSeries (C (-(2 * p 1)) * X 0 - X 0 ^ 2)) = 0 := by
      change (C (-(2 * p 1)) * X 0 - X 0 ^ 2 : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 1 1) = 0
      rw [coeff_sub, coeff_C_mul, coeff_X, X, monomial_pow, coeff_monomial]
      have h1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have h2 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [h1, h2]
    apply lemma_2_1_nondicritical_germ
    · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      change (C (p 1 - p 0) * X 1 + X 0 * X 1 : MvPolynomial (Fin 2) ℂ).coeff 0 = 0
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]; simp
    · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      change (C (-(2 * p 1)) * X 0 - X 0 ^ 2 : MvPolynomial (Fin 2) ℂ).coeff 0 = 0
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]; simp
    · dsimp only; rw [hax, hay, hbx, hby]
      rcases hpm with hp1 | hp1 <;> rw [hp1]
      · have hne : (2 * Complex.I * (Complex.I - 1)) * p 0 ^ 2 ≠ 0 := by
          refine mul_ne_zero ?_ (pow_ne_zero 2 hp0_ne)
          intro h0
          have hre := congr_arg Complex.re h0
          simp at hre
        convert hne using 1; ring
      · have hne : (-2 * Complex.I * (-Complex.I - 1)) * p 0 ^ 2 ≠ 0 := by
          refine mul_ne_zero ?_ (pow_ne_zero 2 hp0_ne)
          intro h0
          have hre := congr_arg Complex.re h0
          simp at hre
        convert hne using 1; ring
    · dsimp only; rw [hax, hay, hbx, hby]
      intro ⟨_, him⟩
      rcases hpm with hp1 | hp1 <;> rw [hp1] at him
      · have hval : tauRatio (- -(2 * (Complex.I * p 0)) + (Complex.I * p 0 - p 0))
            (- -(2 * (Complex.I * p 0)) * (Complex.I * p 0 - p 0) - -0 * 0) =
            (7 - Complex.I) / 2 := by
          unfold tauRatio
          have hden : - -(2 * (Complex.I * p 0)) * (Complex.I * p 0 - p 0) - -0 * 0 ≠ 0 := by
            intro h0
            have h1 : (2 * Complex.I * (Complex.I - 1)) * p 0 ^ 2 = 0 := by linear_combination h0
            have h2 := (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hp0_ne)
            have hre2 := congr_arg Complex.re h2; simp at hre2
          rw [div_eq_div_iff hden (by norm_num : (2 : ℂ) ≠ 0)]
          ring_nf
          rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
          ring
        rw [hval] at him
        simp at him
        norm_num at him
      · have hval : tauRatio (- -(2 * -(Complex.I * p 0)) + (-(Complex.I * p 0) - p 0))
            (- -(2 * -(Complex.I * p 0)) * (-(Complex.I * p 0) - p 0) - -0 * 0) =
            (7 + Complex.I) / 2 := by
          unfold tauRatio
          have hden : - -(2 * -(Complex.I * p 0)) * (-(Complex.I * p 0) - p 0) - -0 * 0 ≠ 0 := by
            intro h0
            have h1 : (-2 * Complex.I * (-Complex.I - 1)) * p 0 ^ 2 = 0 := by linear_combination h0
            have h2 := (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hp0_ne)
            have hre2 := congr_arg Complex.re h2; simp at hre2
          rw [div_eq_div_iff hden (by norm_num : (2 : ℂ) ≠ 0)]
          ring_nf
          rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
          ring
        rw [hval] at him
        simp at him
        norm_num at him
  · -- Affine origin `Z ≠ 0`: `p 0 = p 1 = 0`.
    have hsum : p 0 + p 1 = 0 := (mul_eq_zero.mp hA).resolve_left hp2
    have hdiff : p 0 - p 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hB)).resolve_left hp2
    have hp0_eq : p 0 = 0 := by linear_combination (hsum + hdiff) / 2
    have hp1_eq : p 1 = 0 := by linear_combination (hsum - hdiff) / 2
    let M : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, p 2]]
    have hMdet : IsUnit M.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
      simpa [M] using hp2
    refine ⟨M, hMdet, fun i ↦ by fin_cases i <;> simp [M, hp0_eq, hp1_eq], ?_⟩
    have hchartA : linearFocusForm.chartA M =
        mvPolyToPowerSeries (C (p 2) * X 0 + C (p 2) * X 1) := by
      unfold HomogOneForm.chartA linearFocusForm
      congr 1; apply MvPolynomial.funext; intro u
      simp only [chartLinearSubst, M, map_add, map_sub, map_mul, map_neg, map_pow,
        eval_C, eval_X, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero]
      ring
    have hchartB : linearFocusForm.chartB M =
        mvPolyToPowerSeries (C (-(p 2)) * X 0 + C (p 2) * X 1) := by
      unfold HomogOneForm.chartB linearFocusForm
      congr 1; apply MvPolynomial.funext; intro u
      simp only [chartLinearSubst, M, map_add, map_sub, map_mul, map_neg, map_pow,
        eval_C, eval_X, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero]
      ring
    rw [hchartA, hchartB]
    have hax : MvPowerSeries.coeff (Finsupp.single 0 1)
        (mvPolyToPowerSeries (C (p 2) * X 0 + C (p 2) * X 1)) = p 2 := by
      change (C (p 2) * X 0 + C (p 2) * X 1 : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 0 1) = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      simp [show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this]
    have hay : MvPowerSeries.coeff (Finsupp.single 1 1)
        (mvPolyToPowerSeries (C (p 2) * X 0 + C (p 2) * X 1)) = p 2 := by
      change (C (p 2) * X 0 + C (p 2) * X 1 : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 1 1) = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      simp [show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this]
    have hbx : MvPowerSeries.coeff (Finsupp.single 0 1)
        (mvPolyToPowerSeries (C (-(p 2)) * X 0 + C (p 2) * X 1)) = -(p 2) := by
      change (C (-(p 2)) * X 0 + C (p 2) * X 1 : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 0 1) = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      simp [show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this]
    have hby : MvPowerSeries.coeff (Finsupp.single 1 1)
        (mvPolyToPowerSeries (C (-(p 2)) * X 0 + C (p 2) * X 1)) = p 2 := by
      change (C (-(p 2)) * X 0 + C (p 2) * X 1 : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 1 1) = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      simp [show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this]
    apply lemma_2_1_nondicritical_germ
    · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      change (C (p 2) * X 0 + C (p 2) * X 1 : MvPolynomial (Fin 2) ℂ).coeff 0 = 0
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]; simp
    · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      change (C (-(p 2)) * X 0 + C (p 2) * X 1 : MvPolynomial (Fin 2) ℂ).coeff 0 = 0
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]; simp
    · dsimp only; rw [hax, hay, hbx, hby]
      have hne : 2 * p 2 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hp2)
      convert hne using 1; ring
    · dsimp only; rw [hax, hay, hbx, hby]
      intro ⟨_, him⟩
      have hval : tauRatio (- -(p 2) + p 2) (- -(p 2) * p 2 - -p 2 * p 2) = 2 := by
        unfold tauRatio
        have hden : - -(p 2) * p 2 - -p 2 * p 2 ≠ 0 := by
          have : 2 * p 2 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hp2)
          convert this using 1; ring
        rw [div_eq_iff hden]; ring
      rw [hval] at him
      norm_num at him

/-- Every periodic orbit of `linearFocusVF` (`x' = x - y, y' = x + y`) is impossible because
`d/dt (x(t)² + y(t)²) = 2(x(t)² + y(t)²) ≥ 0` forces `γ ≡ (0, 0)`. -/
lemma linearFocusVF_no_periodicOrbit (T : ℝ) (γ : ℝ → ℝ × ℝ) :
    ¬ linearFocusVF.IsPeriodicOrbit T γ := by
  rintro ⟨hT, hdx, hdy, hper, hmin⟩
  have hx_deriv : ∀ t, HasDerivAt (fun s ↦ (γ s).1) ((γ t).1 - (γ t).2) t := fun t ↦ by
    have h := hdx t
    simpa [PlanarPolyVF.evalAt, linearFocusVF] using h
  have hy_deriv : ∀ t, HasDerivAt (fun s ↦ (γ s).2) ((γ t).1 + (γ t).2) t := fun t ↦ by
    have h := hdy t
    simpa [PlanarPolyVF.evalAt, linearFocusVF] using h
  let φ : ℝ → ℝ := fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2
  have hφ_deriv : ∀ t, HasDerivAt φ (2 * ((γ t).1 ^ 2 + (γ t).2 ^ 2)) t := fun t ↦ by
    have h1 := (hx_deriv t).pow 2
    have h2 := (hy_deriv t).pow 2
    convert h1.add h2 using 1
    ring
  have hφ_mono : Monotone φ := monotone_of_deriv_nonneg
    (fun t ↦ (hφ_deriv t).differentiableAt)
    (fun t ↦ by rw [(hφ_deriv t).deriv]; positivity)
  have hφ_T : φ T = φ 0 := by
    have h := hper 0; rw [zero_add] at h
    simp only [φ, h]
  have hφ_const : ∀ t ∈ Set.Icc 0 T, φ t = φ 0 := fun t ht ↦
    le_antisymm (hφ_T ▸ hφ_mono ht.2) (hφ_mono ht.1)
  have hφ'_zero : ∀ t ∈ Set.Ioo 0 T, deriv φ t = 0 := by
    intro t ht
    have hev : φ =ᶠ[nhds t] fun _ ↦ φ 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        hφ_const s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    rw [hev.deriv_eq, deriv_const]
  have hγ_zero : ∀ t ∈ Set.Ioo 0 T, γ t = (0, 0) := by
    intro t ht
    have h0 : 2 * ((γ t).1 ^ 2 + (γ t).2 ^ 2) = 0 := by
      rw [← (hφ_deriv t).deriv]; exact hφ'_zero t ht
    have hsq : (γ t).1 ^ 2 + (γ t).2 ^ 2 = 0 := by linarith
    have hx0 : (γ t).1 = 0 := by nlinarith
    have hy0 : (γ t).2 = 0 := by nlinarith
    exact Prod.ext hx0 hy0
  have hcont1 : Continuous (fun s ↦ (γ s).1) := continuous_iff_continuousAt.mpr fun t ↦
    (hx_deriv t).continuousAt
  have hcont2 : Continuous (fun s ↦ (γ s).2) := continuous_iff_continuousAt.mpr fun t ↦
    (hy_deriv t).continuousAt
  have hγ0 : γ 0 = (0, 0) := by
    have hlim : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioo 0 T)) (nhds (γ 0)) :=
      (hcont1.prodMk hcont2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioo 0 T)) (nhds (0, 0)) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hγ_zero t ht).symm)
    have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 T)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact closure_Ioo (ne_of_lt hT) ▸ Set.left_mem_Icc.mpr (le_of_lt hT)
    exact tendsto_nhds_unique hlim hlim0
  have hhalf : T / 2 ∈ Set.Ioo (0 : ℝ) T := ⟨by linarith, by linarith⟩
  exact hmin (T / 2) hhalf (by rw [hγ_zero (T / 2) hhalf, hγ0])

/-- **Theorem 1.2 Sharpness (`m = 1`, Complete Unconditional Proof)**. -/
theorem theorem_1_2_sharpness_m1 :
    ∃ (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m'),
      X.IsStandardDeg 1 ∧ m' ≤ 1 ∧ X.InducesSaturatedFoliation 1 m' ω ∧
      (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
        ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) ∧
      X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard = Hnodal 1 := by
  refine ⟨linearFocusVF, 1, linearFocusForm,
    linearFocusVF_isStandardDeg, le_rfl, linearFocusVF_inducesSaturatedFoliation,
    fun F _ _ hFne hFsq hFinv ↦ ⟨hFne, hFsq, hFinv, fun p _ hsing ↦
      linearFocusForm_all_nondicritical p hsing⟩, ?_, ?_⟩
  · have hemp : linearFocusVF.algebraicLimitCycleSet = ∅ := by
      ext Γ
      simp only [PlanarPolyVF.algebraicLimitCycleSet, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro T γ hlc _
      exact linearFocusVF_no_periodicOrbit T γ hlc.1.1
    rw [hemp]; exact Set.finite_empty
  · have hemp : linearFocusVF.algebraicLimitCycleSet = ∅ := by
      ext Γ
      simp only [PlanarPolyVF.algebraicLimitCycleSet, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro T γ hlc _
      exact linearFocusVF_no_periodicOrbit T γ hlc.1.1
    rw [hemp, Set.ncard_empty]
    rfl

end LogarithmicRigidity
