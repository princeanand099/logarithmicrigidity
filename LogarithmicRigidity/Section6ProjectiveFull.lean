/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Preliminaries
import LogarithmicRigidity.FormalSeparatrix
import LogarithmicRigidity.CounterexampleCert
import LogarithmicRigidity.Section6ElimCert
import LogarithmicRigidity.Section6GeometryCert
import LogarithmicRigidity.Section6Q4Cert
import LogarithmicRigidity.Section6Q6Cert

/-!
# Projective Foliation, Global Non-Dicriticality, and Irreducibility for Section 6

This module proves the complete algebraic-projective portion of **Theorem 1.4(2)**
completely unconditionally on top of Mathlib `v4.35.0` with zero custom axioms:

1. **Homogenization & homogeneous factorization lemmas**:
   `isHomogeneous_homogenizeC`, `homogenizeC_eq_of_isHomogeneous`, and
   `isHomogeneous_factors_of_mul` (any factor of a nonzero homogeneous polynomial in
   `ℂ[X, Y, Z]` is homogeneous).
2. **Projective foliation `counterexampleForm : HomogOneForm 3`**:
   Proves `counterexampleVF.IsForm13Nonzero 3`, `counterexampleForm.IsSaturated`, and
   `counterexampleVF.InducesSaturatedFoliation 3 3 counterexampleForm`.
3. **Global non-dicriticality everywhere in `ℂℙ²`**:
   Proves `∀ p : Fin 3 → ℂ, counterexampleForm.IsSingularAt p →
   counterexampleForm.IsNonDicriticalAt p` by combining `sing_Linf_empty`,
   `prop_6_2_all_affine_singularities_nondicritical`, and `lemma_2_1_nondicritical_germ`.
4. **Irreducibility of the 2-nodal quartic `homogenizeC 4 quarticFMv`**:
   Proves `Irreducible (homogenizeC 4 quarticFMv)` over `ℂ` by elementary homogeneous
   factorization analysis (`(1, 3)` and `(2, 2)` degree splits).
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. General Homogenization and Homogeneous Factorization Lemmas -/

lemma isHomogeneous_homogenizeC (d : ℕ) (f : MvPolynomial (Fin 2) ℝ)
    (hdeg : f.totalDegree ≤ d) :
    (homogenizeC d f).IsHomogeneous d := by
  classical
  unfold homogenizeC
  refine IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  apply isHomogeneous_monomial
  have hle : e 0 + e 1 ≤ d := by
    have hsum : e.sum (fun _ k ↦ k) ≤ f.totalDegree := le_totalDegree he
    have hesum : e.sum (fun _ k ↦ k) = e 0 + e 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  omega

lemma eval_homogenizeC_one (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) (x y : ℂ) :
    eval ![x, y, 1] (homogenizeC d f) = eval₂ (algebraMap ℝ ℂ) ![x, y] f := by
  classical
  unfold homogenizeC
  rw [map_sum, eval₂_eq']
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [eval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, add_zero, zero_add, one_pow, mul_one]
  rfl

lemma eval_eq_zero_of_eval_one_eq_zero {D : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hD : D.IsHomogeneous d) (h1 : ∀ x y : ℂ, eval ![x, y, 1] D = 0) :
    D = 0 := by
  apply MvPolynomial.funext
  intro p
  rw [map_zero]
  by_cases hp2 : p 2 ≠ 0
  · have hscale : p = p 2 • ![p 0 / p 2, p 1 / p 2, 1] := by
      ext i
      fin_cases i <;> simp [hp2, mul_div_cancel₀]
    rw [hscale, hD.eval_smul, h1, mul_zero]
  · push Not at hp2
    -- Fix `p 0, p 1` and view `z ↦ eval ![p 0, p 1, z] D` as a polynomial in `ℂ[z]`.
    let q : Polynomial ℂ :=
      aeval ![Polynomial.C (p 0), Polynomial.C (p 1), Polynomial.X] D
    have hq_eval : ∀ z : ℂ, q.eval z = eval ![p 0, p 1, z] D := by
      intro z
      dsimp only [q]
      rw [Polynomial.eval_eq_eval₂, ← MvPolynomial.eval₂_comp_left]
      · congr 1
        funext i
        fin_cases i <;> simp
    have hq_zero : q = 0 := by
      by_contra hne
      have hfin : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
      have hinf : (Set.univ \ ({0} ∪ (q.roots.toFinset : Set ℂ))).Infinite :=
        Set.infinite_univ.diff ((Set.finite_singleton 0).union hfin)
      obtain ⟨z, hz⟩ := hinf.nonempty
      have hz0 : z ≠ 0 := fun h ↦ hz.2 (Or.inl h)
      have hz_root : q.eval z = 0 := by
        rw [hq_eval]
        have hscale : ![p 0, p 1, z] = z • ![p 0 / z, p 1 / z, 1] := by
          ext i; fin_cases i <;> simp [hz0, mul_div_cancel₀]
        rw [hscale, hD.eval_smul, h1, mul_zero]
      exact hz.2 (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz_root)))
    have h0 := congr_arg (Polynomial.eval (0 : ℂ)) hq_zero
    rw [Polynomial.eval_zero, hq_eval] at h0
    have hp_eq : p = ![p 0, p 1, 0] := by
      ext i; fin_cases i <;> simp [hp2]
    rw [hp_eq]
    exact h0

lemma homogenizeC_eq_of_isHomogeneous (d : ℕ) (f : MvPolynomial (Fin 2) ℝ)
    (hdeg : f.totalDegree ≤ d) (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous d)
    (heval : ∀ x y : ℂ, eval ![x, y, 1] F = eval₂ (algebraMap ℝ ℂ) ![x, y] f) :
    homogenizeC d f = F := by
  have hD : (homogenizeC d f - F).IsHomogeneous d :=
    (isHomogeneous_homogenizeC d f hdeg).sub hF
  have hzero := eval_eq_zero_of_eval_one_eq_zero hD fun x y ↦ by
    rw [map_sub, eval_homogenizeC_one, heval, sub_self]
  exact sub_eq_zero.mp hzero

/-- Every factor of a nonzero homogeneous polynomial in `ℂ[X, Y, Z]` is homogeneous. -/
lemma isHomogeneous_factors_of_mul {G H : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hGH : (G * H).IsHomogeneous d) (hne : G * H ≠ 0) :
    ∃ d₁ d₂ : ℕ, d₁ + d₂ = d ∧ G.IsHomogeneous d₁ ∧ H.IsHomogeneous d₂ := by
  classical
  have hG0 : G ≠ 0 := left_ne_zero_of_mul hne
  have hH0 : H ≠ 0 := right_ne_zero_of_mul hne
  let degsG : Finset ℕ := G.support.image (fun e ↦ e.sum (fun _ k ↦ k))
  let degsH : Finset ℕ := H.support.image (fun e ↦ e.sum (fun _ k ↦ k))
  have hGne : degsG.Nonempty := (MvPolynomial.support_nonempty.mpr hG0).image _
  have hHne : degsH.Nonempty := (MvPolynomial.support_nonempty.mpr hH0).image _
  let aMin := degsG.min' hGne
  let aMax := degsG.max' hGne
  let bMin := degsH.min' hHne
  let bMax := degsH.max' hHne
  have ha_le : aMin ≤ aMax := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hb_le : bMin ≤ bMax := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hG_comp_ne : ∀ k ∈ degsG, homogeneousComponent k G ≠ 0 := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
    intro h0
    have hcoeff := congr_arg (MvPolynomial.coeff e) h0
    rw [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at hcoeff
    exact MvPolynomial.mem_support_iff.mp he hcoeff
  have hH_comp_ne : ∀ k ∈ degsH, homogeneousComponent k H ≠ 0 := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
    intro h0
    have hcoeff := congr_arg (MvPolynomial.coeff e) h0
    rw [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at hcoeff
    exact MvPolynomial.mem_support_iff.mp he hcoeff
  have hG_comp_zero_lt : ∀ k < aMin, homogeneousComponent k G = 0 := by
    intro k hk
    ext e
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with he
    · by_contra hne'
      have hmem : k ∈ degsG :=
        Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne', he⟩
      exact absurd (Finset.min'_le _ _ hmem) (not_le_of_gt hk)
    · rfl
  have hH_comp_zero_lt : ∀ k < bMin, homogeneousComponent k H = 0 := by
    intro k hk
    ext e
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with he
    · by_contra hne'
      have hmem : k ∈ degsH :=
        Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne', he⟩
      exact absurd (Finset.min'_le _ _ hmem) (not_le_of_gt hk)
    · rfl
  have hG_comp_zero_gt : ∀ k > aMax, homogeneousComponent k G = 0 := by
    intro k hk
    ext e
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with he
    · by_contra hne'
      have hmem : k ∈ degsG :=
        Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne', he⟩
      exact absurd (Finset.le_max' _ _ hmem) (not_le_of_gt hk)
    · rfl
  have hH_comp_zero_gt : ∀ k > bMax, homogeneousComponent k H = 0 := by
    intro k hk
    ext e
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with he
    · by_contra hne'
      have hmem : k ∈ degsH :=
        Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne', he⟩
      exact absurd (Finset.le_max' _ _ hmem) (not_le_of_gt hk)
    · rfl
  have hmin_eq : homogeneousComponent (aMin + bMin) (G * H) =
      homogeneousComponent aMin G * homogeneousComponent bMin H := by
    rw [homogeneousComponent_mul]
    rw [Finset.sum_eq_single (aMin, bMin)]
    · intro x hx hne'
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 < aMin
      · rw [hG_comp_zero_lt _ h1, zero_mul]
      · have h2 : x.2 < bMin := by
          by_contra hge
          apply hne'
          ext <;> omega
        rw [hH_comp_zero_lt _ h2, mul_zero]
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_antidiagonal]
  have hmax_eq : homogeneousComponent (aMax + bMax) (G * H) =
      homogeneousComponent aMax G * homogeneousComponent bMax H := by
    rw [homogeneousComponent_mul]
    rw [Finset.sum_eq_single (aMax, bMax)]
    · intro x hx hne'
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 > aMax
      · rw [hG_comp_zero_gt _ h1, zero_mul]
      · have h2 : x.2 > bMax := by
          by_contra hle
          apply hne'
          ext <;> omega
        rw [hH_comp_zero_gt _ h2, mul_zero]
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_antidiagonal]
  have hmin_ne : homogeneousComponent (aMin + bMin) (G * H) ≠ 0 := by
    rw [hmin_eq]
    exact mul_ne_zero (hG_comp_ne aMin (Finset.min'_mem _ _))
      (hH_comp_ne bMin (Finset.min'_mem _ _))
  have hmax_ne : homogeneousComponent (aMax + bMax) (G * H) ≠ 0 := by
    rw [hmax_eq]
    exact mul_ne_zero (hG_comp_ne aMax (Finset.max'_mem _ _))
      (hH_comp_ne bMax (Finset.max'_mem _ _))
  have hmin_d : aMin + bMin = d := by
    by_contra hne'
    exact hmin_ne (by rw [homogeneousComponent_eq_zero' _ _ _ hGH hne'])
  have hmax_d : aMax + bMax = d := by
    by_contra hne'
    exact hmax_ne (by rw [homogeneousComponent_eq_zero' _ _ _ hGH hne'])
  have ha_eq : aMin = aMax := by omega
  have hb_eq : bMin = bMax := by omega
  refine ⟨aMin, bMin, hmin_d, ?_, ?_⟩
  · intro e he
    have hmem : e.sum (fun _ k ↦ k) ∈ degsG :=
      Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr he, rfl⟩
    have h1 := Finset.min'_le _ _ hmem
    have h2 := Finset.le_max' _ _ hmem
    omega
  · intro e he
    have hmem : e.sum (fun _ k ↦ k) ∈ degsH :=
      Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr he, rfl⟩
    have h1 := Finset.min'_le _ _ hmem
    have h2 := Finset.le_max' _ _ hmem
    omega

/-! ## 2. Projective Foliation `counterexampleForm : HomogOneForm 3` -/

/-- Degree-3 polynomial `p` in the (1.3) decomposition `P = p + x r` of (6.2). -/
noncomputable def counterexampleP3 : MvPolynomial (Fin 2) ℝ :=
  8 * X 0 ^ 3 + 172 * X 0 ^ 2 * X 1 - 39 * X 0 ^ 2 + 12 * X 0 * X 1 ^ 2 -
    48 * X 0 * X 1 - 4 * X 0 - 312 * X 1 ^ 3 - 312 * X 1

/-- Degree-3 polynomial `q` in the (1.3) decomposition `Q = q + y r` of (6.2). -/
noncomputable def counterexampleQ3 : MvPolynomial (Fin 2) ℝ :=
  320 * X 0 ^ 3 + 16 * X 0 ^ 2 * X 1 + 21 * X 0 ^ 2 - 144 * X 0 * X 1 ^ 2 +
    78 * X 0 * X 1 - 612 * X 0 + 8 * X 1 ^ 3 + 48 * X 1 ^ 2 + 8 * X 1

/-- Homogeneous degree-3 polynomial `r = 48 y³` in the (1.3) decomposition of (6.2). -/
noncomputable def counterexampleR3 : MvPolynomial (Fin 2) ℝ :=
  48 * X 1 ^ 3

lemma counterexampleP3_totalDegree : counterexampleP3.totalDegree ≤ 3 := by
  unfold counterexampleP3
  have h1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := totalDegree_X_le 0
  have h2 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := totalDegree_X_le 1
  repeat'
    first
    | exact le_trans (totalDegree_add _ _) (max_le (by assumption) (by assumption))
    | exact le_trans (totalDegree_sub _ _) (max_le (by assumption) (by assumption))
    | refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    | refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
    | refine le_trans (totalDegree_mul _ _) ?_
    | exact le_trans (totalDegree_C_mul _ _) (by simp [totalDegree_pow])
  all_goals
    simp only [totalDegree_C, totalDegree_ofNat, zero_add, add_zero]
    try (refine le_trans (totalDegree_pow _ _) ?_; simp [totalDegree_X])
    try (refine le_trans (totalDegree_mul _ _) ?_;
      have := totalDegree_pow (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2;
      have := totalDegree_pow (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2;
      simp [totalDegree_X] at *; omega)
    try simp [totalDegree_X]

lemma counterexampleQ3_totalDegree : counterexampleQ3.totalDegree ≤ 3 := by
  unfold counterexampleQ3
  repeat'
    first
    | refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    | refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
    | refine le_trans (totalDegree_mul _ _) ?_
  all_goals
    simp only [totalDegree_C, totalDegree_ofNat, zero_add, add_zero]
    try (refine le_trans (totalDegree_pow _ _) ?_; simp [totalDegree_X])
    try (refine le_trans (totalDegree_mul _ _) ?_;
      have := totalDegree_pow (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2;
      have := totalDegree_pow (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2;
      simp [totalDegree_X] at *; omega)
    try simp [totalDegree_X]

lemma counterexampleR3_isHomogeneous : counterexampleR3.IsHomogeneous 3 := by
  unfold counterexampleR3
  have h48 : (48 : MvPolynomial (Fin 2) ℝ) = C 48 := rfl
  rw [h48]
  exact (isHomogeneous_C _ _).mul ((isHomogeneous_X ℝ (1 : Fin 2)).pow 3)

lemma counterexampleR3_ne_zero : counterexampleR3 ≠ 0 := by
  intro h
  have h1 := congr_arg (eval ![0, (1 : ℝ)]) h
  simp [counterexampleR3] at h1

lemma counterexampleVF_isForm13Nonzero : counterexampleVF.IsForm13Nonzero 3 := by
  refine ⟨counterexampleP3, counterexampleQ3, counterexampleR3,
    counterexampleR3_ne_zero, counterexampleR3_isHomogeneous, ?_, ?_, ?_⟩
  · have hp := counterexampleP3_totalDegree
    have hq := counterexampleQ3_totalDegree
    omega
  · simp only [counterexampleVF, vecP, counterexampleP3, counterexampleR3]; ring
  · simp only [counterexampleVF, vecQ, counterexampleQ3, counterexampleR3]; ring

/-- Explicit homogenized `p_h, q_h, r_h ∈ ℂ[X, Y, Z]` of degree 3. -/
noncomputable def counterexamplePh : MvPolynomial (Fin 3) ℂ :=
  8 * X 0 ^ 3 + 172 * X 0 ^ 2 * X 1 - 39 * X 0 ^ 2 * X 2 + 12 * X 0 * X 1 ^ 2 -
    48 * X 0 * X 1 * X 2 - 4 * X 0 * X 2 ^ 2 - 312 * X 1 ^ 3 - 312 * X 1 * X 2 ^ 2

noncomputable def counterexampleQh : MvPolynomial (Fin 3) ℂ :=
  320 * X 0 ^ 3 + 16 * X 0 ^ 2 * X 1 + 21 * X 0 ^ 2 * X 2 - 144 * X 0 * X 1 ^ 2 +
    78 * X 0 * X 1 * X 2 - 612 * X 0 * X 2 ^ 2 + 8 * X 1 ^ 3 + 48 * X 1 ^ 2 * X 2 +
    8 * X 1 * X 2 ^ 2

noncomputable def counterexampleRh : MvPolynomial (Fin 3) ℂ :=
  48 * X 1 ^ 3

private lemma isHomogeneous_C_mul_X_pow (c : ℂ) (i : Fin 3) (n : ℕ) :
    (C c * (X i : MvPolynomial (Fin 3) ℂ) ^ n).IsHomogeneous n := by
  simpa using (isHomogeneous_C _ c).mul ((isHomogeneous_X ℂ i).pow n)

private lemma isHomogeneous_ofNat_mul {p : MvPolynomial (Fin 3) ℂ} {n : ℕ} (k : ℕ)
    (hp : p.IsHomogeneous n) : ((k : MvPolynomial (Fin 3) ℂ) * p).IsHomogeneous n := by
  have hk : (k : MvPolynomial (Fin 3) ℂ) = C (k : ℂ) := by simp
  rw [hk]
  simpa using (isHomogeneous_C _ (k : ℂ)).mul hp

lemma counterexamplePh_hom : counterexamplePh.IsHomogeneous 3 := by
  unfold counterexamplePh
  have hX0 := isHomogeneous_X ℂ (0 : Fin 3)
  have hX1 := isHomogeneous_X ℂ (1 : Fin 3)
  have hX2 := isHomogeneous_X ℂ (2 : Fin 3)
  refine (((((((isHomogeneous_ofNat_mul 8 (hX0.pow 3)).add
    (isHomogeneous_ofNat_mul 172 (hX0.pow 2) |>.mul hX1)).sub
    (isHomogeneous_ofNat_mul 39 (hX0.pow 2) |>.mul hX2)).add
    (isHomogeneous_ofNat_mul 12 hX0 |>.mul (hX1.pow 2))).sub
    ((isHomogeneous_ofNat_mul 48 hX0 |>.mul hX1).mul hX2)).sub
    (isHomogeneous_ofNat_mul 4 hX0 |>.mul (hX2.pow 2))).sub
    (isHomogeneous_ofNat_mul 312 (hX1.pow 3))).sub
    (isHomogeneous_ofNat_mul 312 hX1 |>.mul (hX2.pow 2))

lemma counterexampleQh_hom : counterexampleQh.IsHomogeneous 3 := by
  unfold counterexampleQh
  have hX0 := isHomogeneous_X ℂ (0 : Fin 3)
  have hX1 := isHomogeneous_X ℂ (1 : Fin 3)
  have hX2 := isHomogeneous_X ℂ (2 : Fin 3)
  refine ((((((((isHomogeneous_ofNat_mul 320 (hX0.pow 3)).add
    (isHomogeneous_ofNat_mul 16 (hX0.pow 2) |>.mul hX1)).add
    (isHomogeneous_ofNat_mul 21 (hX0.pow 2) |>.mul hX2)).sub
    (isHomogeneous_ofNat_mul 144 hX0 |>.mul (hX1.pow 2))).add
    ((isHomogeneous_ofNat_mul 78 hX0 |>.mul hX1).mul hX2)).sub
    (isHomogeneous_ofNat_mul 612 hX0 |>.mul (hX2.pow 2))).add
    (isHomogeneous_ofNat_mul 8 (hX1.pow 3))).add
    (isHomogeneous_ofNat_mul 48 (hX1.pow 2) |>.mul hX2)).add
    (isHomogeneous_ofNat_mul 8 hX1 |>.mul (hX2.pow 2))

lemma counterexampleRh_hom : counterexampleRh.IsHomogeneous 3 := by
  unfold counterexampleRh
  exact isHomogeneous_ofNat_mul 48 ((isHomogeneous_X ℂ (1 : Fin 3)).pow 3)

lemma homogenizeC_counterexampleP3 :
    homogenizeC 3 counterexampleP3 = counterexamplePh := by
  refine homogenizeC_eq_of_isHomogeneous 3 counterexampleP3 counterexampleP3_totalDegree
    counterexamplePh counterexamplePh_hom fun x y ↦ ?_
  simp only [counterexamplePh, counterexampleP3, map_add, map_sub, map_mul, map_pow,
    map_ofNat, eval_X, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

lemma homogenizeC_counterexampleQ3 :
    homogenizeC 3 counterexampleQ3 = counterexampleQh := by
  refine homogenizeC_eq_of_isHomogeneous 3 counterexampleQ3 counterexampleQ3_totalDegree
    counterexampleQh counterexampleQh_hom fun x y ↦ ?_
  simp only [counterexampleQh, counterexampleQ3, map_add, map_sub, map_mul, map_pow,
    map_ofNat, eval_X, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

lemma homogenizeC_counterexampleR3 :
    homogenizeC 3 counterexampleR3 = counterexampleRh := by
  refine homogenizeC_eq_of_isHomogeneous 3 counterexampleR3
    (counterexampleR3_isHomogeneous.totalDegree_le)
    counterexampleRh counterexampleRh_hom fun x y ↦ ?_
  simp only [counterexampleRh, counterexampleR3, map_mul, map_pow, map_ofNat, eval_X, eval₂_X,
    Matrix.cons_val_one, Matrix.head_cons]

/-- The degree-3 projective foliation `ω = A dX + B dY + C dZ` of the counterexample (6.2). -/
noncomputable def counterexampleForm : HomogOneForm 3 where
  A := X 2 * counterexampleQh + X 1 * counterexampleRh
  B := -(X 2 * counterexamplePh + X 0 * counterexampleRh)
  C := X 1 * counterexamplePh - X 0 * counterexampleQh
  homA := by
    have h1 := (isHomogeneous_X ℂ (2 : Fin 3)).mul counterexampleQh_hom
    have h2 := (isHomogeneous_X ℂ (1 : Fin 3)).mul counterexampleRh_hom
    simpa [Nat.add_comm] using h1.add h2
  homB := by
    have h1 := (isHomogeneous_X ℂ (2 : Fin 3)).mul counterexamplePh_hom
    have h2 := (isHomogeneous_X ℂ (0 : Fin 3)).mul counterexampleRh_hom
    simpa [Nat.add_comm] using (h1.add h2).neg
  homC := by
    have h1 := (isHomogeneous_X ℂ (1 : Fin 3)).mul counterexamplePh_hom
    have h2 := (isHomogeneous_X ℂ (0 : Fin 3)).mul counterexampleQh_hom
    simpa [Nat.add_comm] using h1.sub h2
  euler := by ring

lemma counterexampleForm_eval_one (x y : ℂ) :
    eval ![x, y, 1] counterexampleForm.A = vecQ x y ∧
    eval ![x, y, 1] counterexampleForm.B = -vecP x y ∧
    eval ![x, y, 1] counterexampleForm.C = y * vecP x y - x * vecQ x y := by
  simp only [counterexampleForm, counterexamplePh, counterexampleQh, counterexampleRh,
    vecP, vecQ, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact ⟨by ring, by ring, by ring⟩

lemma counterexampleForm_eval_Linf (X0 Y0 : ℂ) :
    eval ![X0, Y0, 0] counterexampleForm.A = (counterexampleLinfForm X0 Y0).A ∧
    eval ![X0, Y0, 0] counterexampleForm.B = (counterexampleLinfForm X0 Y0).B ∧
    eval ![X0, Y0, 0] counterexampleForm.C = (counterexampleLinfForm X0 Y0).C := by
  simp only [counterexampleForm, counterexamplePh, counterexampleQh, counterexampleRh,
    counterexampleLinfForm, InducedOneForm.A, InducedOneForm.B, InducedOneForm.C,
    map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact ⟨by ring, by ring, by ring⟩

lemma counterexampleForm_isSaturated : counterexampleForm.IsSaturated := by
  intro H hHA hHB _hHC
  by_contra hnu
  have hAne : counterexampleForm.A ≠ 0 := by
    intro h0
    have h1 := congr_arg (eval ![(0 : ℂ), 1, 0]) h0
    rw [(counterexampleForm_eval_Linf 0 1).1, map_zero] at h1
    exact counterexample_saturation_cert.2 h1
  rcases hHA with ⟨K, hAK⟩
  have hAK_ne : H * K ≠ 0 := hAK ▸ hAne
  obtain ⟨d, _, _, hHhom, _⟩ :=
    isHomogeneous_factors_of_mul (hAK ▸ counterexampleForm.homA) hAK_ne
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq] at hHhom
    have hHC : H = C (H.coeff 0) := by
      ext e
      rw [coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · simp only [he, ↓reduceIte]
        by_contra hne'
        have hsum := hHhom hne'
        have hpos : 0 < e.sum (fun _ k ↦ k) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
          by_contra hle
          apply he
          ext i; fin_cases i <;> simp <;> omega
        omega
    have hc0 : H.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hHC
      exact left_ne_zero_of_mul hAK_ne hHC
    exact hnu (by rw [hHC]; exact (isUnit_C).mpr (isUnit_iff_ne_zero.mpr hc0))
  -- Restrict `H` to the affine chart `Z = 1`.
  let h : MvPolynomial (Fin 2) ℂ :=
    aeval ![X (0 : Fin 2), X (1 : Fin 2), (1 : MvPolynomial (Fin 2) ℂ)] H
  have hh_eval : ∀ x y : ℂ, eval ![x, y] h = eval ![x, y, 1] H := by
    intro x y
    dsimp only [h]
    rw [← MvPolynomial.eval₂_comp_left]
    · congr 1; funext i; fin_cases i <;> simp
  have h_root_sing : ∀ x y : ℂ, eval ![x, y] h = 0 → vecP x y = 0 ∧ vecQ x y = 0 := by
    intro x y hxy
    rw [hh_eval] at hxy
    have hA0 : eval ![x, y, 1] counterexampleForm.A = 0 := by
      rw [hAK, map_mul, hxy, zero_mul]
    rcases hHB with ⟨L, hBL⟩
    have hB0 : eval ![x, y, 1] counterexampleForm.B = 0 := by
      rw [hBL, map_mul, hxy, zero_mul]
    rw [(counterexampleForm_eval_one x y).1] at hA0
    rw [(counterexampleForm_eval_one x y).2.1, neg_eq_zero] at hB0
    exact ⟨hB0, hA0⟩
  -- Split on whether `h` depends on `X 1` (i.e. `y`).
  by_cases hy : ∀ e ∈ h.support, e 1 = 0
  · -- `h` is a univariate polynomial in `x = X 0`.
    let px : Polynomial ℂ := aeval ![Polynomial.X, (0 : Polynomial ℂ)] h
    have hpx_eval : ∀ x : ℂ, px.eval x = eval ![x, 0] h := by
      intro x
      dsimp only [px]
      rw [Polynomial.eval_eq_eval₂, ← MvPolynomial.eval₂_comp_left]
      · congr 1; funext i; fin_cases i <;> simp
    have hh_indep : ∀ x y : ℂ, eval ![x, y] h = px.eval x := by
      intro x y
      rw [hpx_eval, eval_eq', eval_eq']
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp [hy e he]
    by_cases hdeg : px.natDegree = 0
    · -- `px` is constant `c`, so `H = C c * Z^d`, contradicting `Z ∤ A`.
      have hpxC : px = Polynomial.C (px.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hHZ : H = C (px.coeff 0) * X 2 ^ d := by
        have hdiff : (H - C (px.coeff 0) * X 2 ^ d).IsHomogeneous d :=
          hHhom.sub (isHomogeneous_C_mul_X_pow _ 2 d)
        have h0 := eval_eq_zero_of_eval_one_eq_zero hdiff fun x y ↦ by
          rw [map_sub, ← hh_eval, hh_indep, hpxC, Polynomial.eval_C]
          simp
        exact sub_eq_zero.mp h0
      have hA0 : eval ![(0 : ℂ), 1, 0] counterexampleForm.A = 0 := by
        rw [hAK, hHZ, map_mul, map_mul, map_pow, eval_X]
        simp [zero_pow (show d ≠ 0 by omega)]
      rw [(counterexampleForm_eval_Linf 0 1).1] at hA0
      exact counterexample_saturation_cert.2 hA0
    · -- `px` has degree `≥ 1`, so it has a root `x₀ ∈ ℂ`, giving a vertical line of singularities.
      obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root px (by
        intro h0
        have hnat := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        exact hdeg hnat)
      have hall : ∀ y : ℂ, vecP x₀ y = 0 ∧ vecQ x₀ y = 0 := fun y ↦
        h_root_sing x₀ y (by rw [hh_indep]; exact hx₀)
      exact counterexample_saturation_cert.1 x₀ hall
  · -- `h` has positive degree `k ≥ 1` in `y = X 1`.
    push Not at hy
    obtain ⟨e₀, he₀, he₀1⟩ := hy
    let k : ℕ := (h.support.image (fun e ↦ e 1)).max' ⟨e₀ 1, Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩⟩
    have hk_pos : 1 ≤ k := by
      have hle : e₀ 1 ≤ k := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩)
      omega
    -- Leading coefficient `leadX ∈ ℂ[x]` of `y^k` in `h`.
    let leadX : Polynomial ℂ :=
      ∑ e ∈ h.support.filter (fun e ↦ e 1 = k), Polynomial.C (h.coeff e) * Polynomial.X ^ (e 0)
    have hlead_ne : leadX ≠ 0 := by
      have hk_mem : k ∈ h.support.image (fun e ↦ e 1) := Finset.max'_mem _ _
      rcases Finset.mem_image.mp hk_mem with ⟨em, hem, hem1⟩
      intro h0
      have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (em 0)) h0
      rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hc
      rw [Finset.sum_eq_single em] at hc
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
        exact MvPolynomial.mem_support_iff.mp hem hc
      · intro e he hne'
        rw [Finset.mem_filter] at he
        have he0_ne : e 0 ≠ em 0 := by
          intro hEq
          apply hne'
          ext i; fin_cases i
          · exact hEq
          · exact he.2.trans hem1.symm
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, he0_ne.symm]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_filter.mpr ⟨hem, hem1⟩
    -- Elimination polynomial `E(x) = x * q4(x) * q6(x) ∈ ℂ[x]`.
    let elimP : Polynomial ℂ :=
      Polynomial.X * q4Poly (Polynomial.X : Polynomial ℂ) * q6Poly (Polynomial.X : Polynomial ℂ)
    have helim_ne : elimP ≠ 0 := by
      intro h0
      have h1 := congr_arg (Polynomial.eval (1 : ℂ)) h0
      simp only [elimP, q4Poly, q6Poly, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
        Polynomial.eval_zero] at h1
      norm_num at h1
    have hbad_fin : ((leadX.roots.toFinset : Set ℂ) ∪ (elimP.roots.toFinset : Set ℂ)).Finite :=
      (Finset.finite_toSet _).union (Finset.finite_toSet _)
    obtain ⟨x₀, hx₀⟩ := (Set.infinite_univ.diff hbad_fin).nonempty
    have hlead_x₀ : leadX.eval x₀ ≠ 0 := fun h0 ↦
      hx₀.2 (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlead_ne).mpr h0)))
    have helim_x₀ : elimP.eval x₀ ≠ 0 := fun h0 ↦
      hx₀.2 (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots helim_ne).mpr h0)))
    -- Slice `py(y) = h(x₀, y) ∈ ℂ[y]` has `coeff k = leadX.eval x₀ ≠ 0`, hence degree ≥ 1.
    let py : Polynomial ℂ := aeval ![Polynomial.C x₀, Polynomial.X] h
    have hpy_eval : ∀ y : ℂ, py.eval y = eval ![x₀, y] h := by
      intro y
      dsimp only [py]
      rw [Polynomial.eval_eq_eval₂, ← MvPolynomial.eval₂_comp_left]
      · congr 1; funext i; fin_cases i <;> simp
    have hpy_coeff_k : py.coeff k = leadX.eval x₀ := by
      dsimp only [py, leadX]
      rw [aeval_def, eval₂_eq', Polynomial.finset_sum_coeff, Polynomial.eval_finset_sum]
      rw [← Finset.sum_filter_add_sum_filter_not h.support (fun e ↦ e 1 = k)]
      have hzero : ∑ e ∈ h.support.filter (fun e ↦ ¬ e 1 = k),
          (Polynomial.C (h.coeff e) *
            e.prod (fun i n ↦ (![Polynomial.C x₀, Polynomial.X] i) ^ n)).coeff k = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        rw [Finset.mem_filter] at he
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [he.2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_filter] at he
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, he.2,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hpy_deg : py.degree ≠ 0 := by
      intro h0
      have hnat := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      have hck : py.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hpy_coeff_k] at hck
      exact hlead_x₀ hck
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root py hpy_deg
    have hPQ := h_root_sing x₀ y₀ (by rw [← hpy_eval]; exact hy₀)
    have helim := sing_PQ_elim x₀ y₀ hPQ.1 hPQ.2
    apply helim_x₀
    simp only [elimP, q4Poly, q6Poly, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    rcases helim with h0 | h4 | h6
    · rw [h0]; ring
    · have h4' : 2304 * x₀ ^ 4 - 44160 * x₀ ^ 3 + 352880 * x₀ ^ 2 - 1354536 * x₀ +
        2169793 = 0 := h4
      rw [h4']; ring
    · have h6' : 6144000 * x₀ ^ 6 + 2645104 * x₀ ^ 5 - 36117968 * x₀ ^ 4 -
        10114508 * x₀ ^ 3 + 70562515 * x₀ ^ 2 + 9639428 * x₀ - 45929728 = 0 := h6
      rw [h6']; ring

theorem counterexampleVF_inducesSaturatedFoliation :
    counterexampleVF.InducesSaturatedFoliation 3 3 counterexampleForm := by
  refine ⟨counterexampleForm_isSaturated, 1, one_ne_zero, by simpa using isHomogeneous_C _ (1 : ℂ),
    counterexampleP3, counterexampleQ3, counterexampleR3,
    counterexampleP3_totalDegree, counterexampleQ3_totalDegree,
    Or.inr counterexampleR3_isHomogeneous, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [counterexampleVF, vecP, counterexampleP3, counterexampleR3]; ring
  · simp only [counterexampleVF, vecQ, counterexampleQ3, counterexampleR3]; ring
  · rw [one_mul, homogenizeC_counterexampleQ3, homogenizeC_counterexampleR3]; rfl
  · rw [one_mul, homogenizeC_counterexampleP3, homogenizeC_counterexampleR3]; rfl
  · rw [one_mul, homogenizeC_counterexampleP3, homogenizeC_counterexampleQ3]; rfl

/-! ## 3. Global Non-Dicriticality of `counterexampleForm` Everywhere in `ℂℙ²` -/

private lemma coeff_mvPolyToPowerSeries (p : MvPolynomial (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (mvPolyToPowerSeries p) = p.coeff e :=
  rfl

private lemma mvPolyToPowerSeries_C_mul (c : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPowerSeries (C c * p) = MvPowerSeries.C c * mvPolyToPowerSeries p := by
  ext e
  rw [coeff_mvPolyToPowerSeries, MvPowerSeries.coeff_C_mul, coeff_mvPolyToPowerSeries,
    MvPolynomial.coeff_C_mul]

private lemma linear_coeffs_vecQ_shift (x₀ y₀ : ℂ) :
    let qShift : MvPolynomial (Fin 2) ℂ := vecQ (X 0 + C x₀) (X 1 + C y₀)
    MvPowerSeries.constantCoeff (mvPolyToPowerSeries qShift) = vecQ x₀ y₀ ∧
    MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries qShift) =
      960 * x₀ ^ 2 + 32 * x₀ * y₀ + 42 * x₀ - 144 * y₀ ^ 2 + 78 * y₀ - 612 ∧
    MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries qShift) =
      16 * x₀ ^ 2 - 288 * x₀ * y₀ + 78 * x₀ + 192 * y₀ ^ 3 + 24 * y₀ ^ 2 + 96 * y₀ + 8 := by
  intro qShift
  have h0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries qShift) = eval ![0, 0] qShift := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_mvPolyToPowerSeries,
      MvPolynomial.coeff_zero_eq_eval_zero]
    congr 1; funext i; fin_cases i <;> rfl
  have h1 : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries qShift) =
      eval ![0, 0] (pderiv 0 qShift) := by
    rw [coeff_mvPolyToPowerSeries, ← MvPolynomial.coeff_zero_eq_eval_zero]
    have hp := MvPolynomial.coeff_pderiv (0 : Fin 2) qShift 0
    simp at hp
    rw [hp]
    congr 1; funext i; fin_cases i <;> rfl
  have h2 : MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries qShift) =
      eval ![0, 0] (pderiv 1 qShift) := by
    rw [coeff_mvPolyToPowerSeries, ← MvPolynomial.coeff_zero_eq_eval_zero]
    have hp := MvPolynomial.coeff_pderiv (1 : Fin 2) qShift 0
    simp at hp
    rw [hp]
    congr 1; funext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    simp only [qShift, vecQ, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_add]
  · rw [h1]
    simp only [qShift, vecQ, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      pderiv_ofNat, Pi.single_apply, ↓reduceIte, one_ne_zero, zero_ne_one,
      eval_X, eval_C, map_mul, map_pow, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  · rw [h2]
    simp only [qShift, vecQ, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      pderiv_ofNat, Pi.single_apply, ↓reduceIte, one_ne_zero, zero_ne_one,
      eval_X, eval_C, map_mul, map_pow, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring

private lemma linear_coeffs_neg_vecP_shift (x₀ y₀ : ℂ) :
    let pShift : MvPolynomial (Fin 2) ℂ := -vecP (X 0 + C x₀) (X 1 + C y₀)
    MvPowerSeries.constantCoeff (mvPolyToPowerSeries pShift) = -vecP x₀ y₀ ∧
    MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries pShift) =
      -(24 * x₀ ^ 2 + 344 * x₀ * y₀ - 78 * x₀ + 48 * y₀ ^ 3 + 12 * y₀ ^ 2 - 48 * y₀ - 4) ∧
    MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries pShift) =
      -(172 * x₀ ^ 2 + 144 * x₀ * y₀ ^ 2 + 24 * x₀ * y₀ - 48 * x₀ - 936 * y₀ ^ 2 - 312) := by
  intro pShift
  have h0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries pShift) = eval ![0, 0] pShift := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_mvPolyToPowerSeries,
      MvPolynomial.coeff_zero_eq_eval_zero]
    congr 1; funext i; fin_cases i <;> rfl
  have h1 : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries pShift) =
      eval ![0, 0] (pderiv 0 pShift) := by
    rw [coeff_mvPolyToPowerSeries, ← MvPolynomial.coeff_zero_eq_eval_zero]
    have hp := MvPolynomial.coeff_pderiv (0 : Fin 2) pShift 0
    simp at hp
    rw [hp]
    congr 1; funext i; fin_cases i <;> rfl
  have h2 : MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries pShift) =
      eval ![0, 0] (pderiv 1 pShift) := by
    rw [coeff_mvPolyToPowerSeries, ← MvPolynomial.coeff_zero_eq_eval_zero]
    have hp := MvPolynomial.coeff_pderiv (1 : Fin 2) pShift 0
    simp at hp
    rw [hp]
    congr 1; funext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    simp only [pShift, vecP, map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat,
      eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_add]
  · rw [h1]
    simp only [pShift, vecP, map_neg, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      pderiv_ofNat, Pi.single_apply, ↓reduceIte, one_ne_zero, zero_ne_one,
      eval_X, eval_C, map_mul, map_pow, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  · rw [h2]
    simp only [pShift, vecP, map_neg, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      pderiv_ofNat, Pi.single_apply, ↓reduceIte, one_ne_zero, zero_ne_one,
      eval_X, eval_C, map_mul, map_pow, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring

/-- **Proposition 6.2 (Global Non-Dicriticality)**: Every singularity of `counterexampleForm`
anywhere in `ℂℙ²` is non-dicritical. -/
theorem counterexampleForm_all_nondicritical (p : Fin 3 → ℂ)
    (hsing : counterexampleForm.IsSingularAt p) :
    counterexampleForm.IsNonDicriticalAt p := by
  rcases hsing with ⟨hp_ne, hA0, hB0, hC0⟩
  by_cases hp2 : p 2 = 0
  · exfalso
    have hXY : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hp_ne
      ext i; fin_cases i <;> [exact h.1; exact h.2; exact hp2]
    have hp_eq : p = ![p 0, p 1, 0] := by ext i; fin_cases i <;> simp [hp2]
    rw [hp_eq] at hA0 hB0 hC0
    have hL := counterexampleForm_eval_Linf (p 0) (p 1)
    exact sing_Linf_empty (p 0) (p 1) hXY ⟨hL.1 ▸ hA0, hL.2.1 ▸ hB0, hL.2.2 ▸ hC0⟩
  · set x₀ := p 0 / p 2
    set y₀ := p 1 / p 2
    have hscale : p = p 2 • ![x₀, y₀, 1] := by
      ext i; fin_cases i <;> simp [x₀, y₀, hp2, mul_div_cancel₀]
    have hQ0 : vecQ x₀ y₀ = 0 := by
      rw [hscale, counterexampleForm.homA.eval_smul] at hA0
      have hpow : p 2 ^ 4 ≠ 0 := pow_ne_zero 4 hp2
      have h1 := (mul_eq_zero.mp hA0).resolve_left hpow
      rwa [(counterexampleForm_eval_one x₀ y₀).1] at h1
    have hP0 : vecP x₀ y₀ = 0 := by
      rw [hscale, counterexampleForm.homB.eval_smul] at hB0
      have hpow : p 2 ^ 4 ≠ 0 := pow_ne_zero 4 hp2
      have h1 := (mul_eq_zero.mp hB0).resolve_left hpow
      rw [(counterexampleForm_eval_one x₀ y₀).2.1, neg_eq_zero] at h1
      exact h1
    let M : Matrix (Fin 3) (Fin 3) ℂ :=
      ![![p 2, 0, p 0], ![0, p 2, p 1], ![0, 0, p 2]]
    have hMdet : M.det = p 2 ^ 3 := by
      rw [Matrix.det_fin_three]
      simp [M]
      ring
    refine ⟨M, ?_, ?_, ?_⟩
    · rw [hMdet]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hp2)
    · intro i; fin_cases i <;> simp [M]
    · have hchartA : counterexampleForm.chartA M =
          MvPowerSeries.C (p 2 ^ 5) *
            mvPolyToPowerSeries (vecQ (X 0 + C x₀) (X 1 + C y₀)) := by
        rw [← mvPolyToPowerSeries_C_mul]
        congr 1
        apply MvPolynomial.funext
        intro u
        simp only [HomogOneForm.chartA, chartLinearSubst, M, counterexampleForm,
          counterexamplePh, counterexampleQh, counterexampleRh, vecQ,
          map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, eval_X, eval_C, aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          zero_mul, add_zero, zero_add]
        have hx : p 0 = p 2 * x₀ := (mul_div_cancel₀ (p 0) hp2).symm
        have hy : p 1 = p 2 * y₀ := (mul_div_cancel₀ (p 1) hp2).symm
        rw [hx, hy]
        ring
      have hchartB : counterexampleForm.chartB M =
          MvPowerSeries.C (p 2 ^ 5) *
            mvPolyToPowerSeries (-vecP (X 0 + C x₀) (X 1 + C y₀)) := by
        rw [← mvPolyToPowerSeries_C_mul]
        congr 1
        apply MvPolynomial.funext
        intro u
        simp only [HomogOneForm.chartB, chartLinearSubst, M, counterexampleForm,
          counterexamplePh, counterexampleQh, counterexampleRh, vecP,
          map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, eval_X, eval_C, aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          zero_mul, add_zero, zero_add]
        have hx : p 0 = p 2 * x₀ := (mul_div_cancel₀ (p 0) hp2).symm
        have hy : p 1 = p 2 * y₀ := (mul_div_cancel₀ (p 1) hp2).symm
        rw [hx, hy]
        ring
      rw [hchartA, hchartB]
      have hu : IsUnit (MvPowerSeries.C (p 2 ^ 5) : MvPowerSeries (Fin 2) ℂ) :=
        (MvPowerSeries.isUnit_iff_constantCoeff).mpr
          (by rw [MvPowerSeries.constantCoeff_C]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero 5 hp2))
      refine isNonDicriticalGerm_of_unit_mul hu ?_
      have hnd := prop_6_2_all_affine_singularities_nondicritical x₀ y₀ hP0 hQ0
      have hqL := linear_coeffs_vecQ_shift x₀ y₀
      have hpL := linear_coeffs_neg_vecP_shift x₀ y₀
      refine lemma_2_1_nondicritical_germ _ _ (by rw [hqL.1, hQ0]) (by rw [hpL.1, hP0, neg_zero])
        ?_ ?_
      · dsimp only
        rw [hpL.2.1, hpL.2.2, hqL.2.1, hqL.2.2]
        have hdet_eq : -(-(24 * x₀ ^ 2 + 344 * x₀ * y₀ - 78 * x₀ + 48 * y₀ ^ 3 +
            12 * y₀ ^ 2 - 48 * y₀ - 4)) *
            (16 * x₀ ^ 2 - 288 * x₀ * y₀ + 78 * x₀ + 192 * y₀ ^ 3 + 24 * y₀ ^ 2 + 96 * y₀ + 8) -
          -(-(172 * x₀ ^ 2 + 144 * x₀ * y₀ ^ 2 + 24 * x₀ * y₀ - 48 * x₀ - 936 * y₀ ^ 2 - 312)) *
            (960 * x₀ ^ 2 + 32 * x₀ * y₀ + 42 * x₀ - 144 * y₀ ^ 2 + 78 * y₀ - 612) =
          jacDet x₀ y₀ := by simp only [jacDet]; ring
        rw [hdet_eq]
        exact hnd.1
      · dsimp only
        rw [hpL.2.1, hpL.2.2, hqL.2.1, hqL.2.2]
        have htr_eq : -(-(24 * x₀ ^ 2 + 344 * x₀ * y₀ - 78 * x₀ + 48 * y₀ ^ 3 +
            12 * y₀ ^ 2 - 48 * y₀ - 4)) +
          (16 * x₀ ^ 2 - 288 * x₀ * y₀ + 78 * x₀ + 192 * y₀ ^ 3 + 24 * y₀ ^ 2 + 96 * y₀ + 8) =
          jacTr x₀ y₀ := by simp only [jacTr]; ring
        have hdet_eq : -(-(24 * x₀ ^ 2 + 344 * x₀ * y₀ - 78 * x₀ + 48 * y₀ ^ 3 +
            12 * y₀ ^ 2 - 48 * y₀ - 4)) *
            (16 * x₀ ^ 2 - 288 * x₀ * y₀ + 78 * x₀ + 192 * y₀ ^ 3 + 24 * y₀ ^ 2 + 96 * y₀ + 8) -
          -(-(172 * x₀ ^ 2 + 144 * x₀ * y₀ ^ 2 + 24 * x₀ * y₀ - 48 * x₀ - 936 * y₀ ^ 2 - 312)) *
            (960 * x₀ ^ 2 + 32 * x₀ * y₀ + 42 * x₀ - 144 * y₀ ^ 2 + 78 * y₀ - 612) =
          jacDet x₀ y₀ := by simp only [jacDet]; ring
        rw [htr_eq, hdet_eq]
        exact hnd.2

/-! ## 4. Irreducibility of the 2-Nodal Quartic `homogenizeC 4 quarticFMv` -/

/-- Explicit homogeneous degree-4 form of the 2-nodal quartic (6.1). -/
noncomputable def quarticHom : MvPolynomial (Fin 3) ℂ :=
  2 * X 0 ^ 4 + X 0 ^ 3 * X 2 - 2 * X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 1 * X 2 -
    8 * X 0 ^ 2 * X 2 ^ 2 + 2 * X 1 ^ 4 + 4 * X 1 ^ 2 * X 2 ^ 2 + 2 * X 2 ^ 4

lemma quarticHom_isHomogeneous : quarticHom.IsHomogeneous 4 := by
  unfold quarticHom
  have hX0 := isHomogeneous_X ℂ (0 : Fin 3)
  have hX1 := isHomogeneous_X ℂ (1 : Fin 3)
  have hX2 := isHomogeneous_X ℂ (2 : Fin 3)
  refine (((((((isHomogeneous_ofNat_mul 2 (hX0.pow 4)).add
    (hX0.pow 3 |>.mul hX2)).sub
    (isHomogeneous_ofNat_mul 2 (hX0.pow 2) |>.mul (hX1.pow 2))).add
    ((hX0.pow 2 |>.mul hX1).mul hX2)).sub
    (isHomogeneous_ofNat_mul 8 (hX0.pow 2) |>.mul (hX2.pow 2))).add
    (isHomogeneous_ofNat_mul 2 (hX1.pow 4))).add
    (isHomogeneous_ofNat_mul 4 (hX1.pow 2) |>.mul (hX2.pow 2))).add
    (isHomogeneous_ofNat_mul 2 (hX2.pow 4))

lemma quarticFMv_totalDegree : quarticFMv.totalDegree ≤ 4 := by
  unfold quarticFMv quarticF
  repeat'
    first
    | refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    | refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
    | refine le_trans (totalDegree_mul _ _) ?_
  all_goals
    simp only [totalDegree_C, totalDegree_ofNat, zero_add, add_zero]
    try (refine le_trans (totalDegree_pow _ _) ?_; simp [totalDegree_X])
    try (refine le_trans (totalDegree_mul _ _) ?_;
      have := totalDegree_pow (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2;
      have := totalDegree_pow (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2;
      simp [totalDegree_X] at *; omega)
    try simp [totalDegree_X]

lemma homogenizeC_quarticFMv : homogenizeC 4 quarticFMv = quarticHom := by
  refine homogenizeC_eq_of_isHomogeneous 4 quarticFMv quarticFMv_totalDegree
    quarticHom quarticHom_isHomogeneous fun x y ↦ ?_
  simp only [quarticHom, quarticFMv, quarticF, map_add, map_sub, map_mul, map_pow, map_ofNat,
    eval_X, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

private lemma hom_deg1_form (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous 1) :
    ∃ a b c : ℂ, G = C a * X 0 + C b * X 1 + C c * X 2 := by
  refine ⟨G.coeff (Finsupp.single 0 1), G.coeff (Finsupp.single 1 1),
    G.coeff (Finsupp.single 2 1), ?_⟩
  ext e
  by_cases hsum : e.sum (fun _ k ↦ k) = 1
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hsum
    have hcases : e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 ∨ e = Finsupp.single 2 1 := by
      have h012 : (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0) ∨ (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 0) ∨
          (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1) := by omega
      rcases h012 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · left; ext i; fin_cases i <;> simp [h0, h1, h2]
      · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
      · right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
    rcases hcases with rfl | rfl | rfl <;>
      simp [coeff_C_mul, coeff_X']
  · have hGe : G.coeff e = 0 := by
      by_contra hne; exact hsum (hG hne)
    rw [hGe]
    have hne0 : e ≠ Finsupp.single 0 1 := fun h ↦ hsum (by subst h; simp)
    have hne1 : e ≠ Finsupp.single 1 1 := fun h ↦ hsum (by subst h; simp)
    have hne2 : e ≠ Finsupp.single 2 1 := fun h ↦ hsum (by subst h; simp)
    simp [coeff_C_mul, coeff_X', hne0.symm, hne1.symm, hne2.symm]

private lemma hom_deg2_form (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous 2) :
    ∃ a b c d e f : ℂ,
      G = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 0 * X 2 +
          C d * X 1 ^ 2 + C e * X 1 * X 2 + C f * X 2 ^ 2 := by
  refine ⟨G.coeff (Finsupp.single 0 2),
    G.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
    G.coeff (Finsupp.single 0 1 + Finsupp.single 2 1),
    G.coeff (Finsupp.single 1 2),
    G.coeff (Finsupp.single 1 1 + Finsupp.single 2 1),
    G.coeff (Finsupp.single 2 2), ?_⟩
  ext m
  by_cases hsum : m.sum (fun _ k ↦ k) = 2
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hsum
    have hcases :
        m = Finsupp.single 0 2 ∨
        m = Finsupp.single 0 1 + Finsupp.single 1 1 ∨
        m = Finsupp.single 0 1 + Finsupp.single 2 1 ∨
        m = Finsupp.single 1 2 ∨
        m = Finsupp.single 1 1 + Finsupp.single 2 1 ∨
        m = Finsupp.single 2 2 := by
      have h0 : m 0 ≤ 2 := by omega
      have h1 : m 1 ≤ 2 := by omega
      have h2 : m 2 ≤ 2 := by omega
      interval_cases h0' : m 0 <;> interval_cases h1' : m 1 <;> interval_cases h2' : m 2 <;>
        try omega
      · right; right; right; right; right; ext i; fin_cases i <;> simp [h0', h1', h2']
      · right; right; right; right; left; ext i; fin_cases i <;> simp [h0', h1', h2']
      · right; right; right; left; ext i; fin_cases i <;> simp [h0', h1', h2']
      · right; right; left; ext i; fin_cases i <;> simp [h0', h1', h2']
      · right; left; ext i; fin_cases i <;> simp [h0', h1', h2']
      · left; ext i; fin_cases i <;> simp [h0', h1', h2']
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [coeff_C_mul, X_pow_eq_monomial, mul_assoc, monomial_mul, coeff_monomial]
  · have hGm : G.coeff m = 0 := by
      by_contra hne; exact hsum (hG hne)
    rw [hGm]
    have hne : ∀ (a : Fin 3 →₀ ℕ), a.sum (fun _ k ↦ k) = 2 → a ≠ m := fun a ha hEq ↦
      hsum (hEq ▸ ha)
    simp [coeff_C_mul, X_pow_eq_monomial, mul_assoc, monomial_mul, coeff_monomial,
      hne (Finsupp.single 0 2) (by simp),
      hne (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp [Finsupp.sum_fintype, Fin.sum_univ_three]),
      hne (Finsupp.single 0 1 + Finsupp.single 2 1) (by simp [Finsupp.sum_fintype, Fin.sum_univ_three]),
      hne (Finsupp.single 1 2) (by simp),
      hne (Finsupp.single 1 1 + Finsupp.single 2 1) (by simp [Finsupp.sum_fintype, Fin.sum_univ_three]),
      hne (Finsupp.single 2 2) (by simp)]

private lemma no_deg1_factor_quarticHom (G H : MvPolynomial (Fin 3) ℂ)
    (hG : G.IsHomogeneous 1) (hEq : quarticHom = G * H) : False := by
  obtain ⟨a, b, c, rfl⟩ := hom_deg1_form G hG
  by_cases hb : b = 0
  · subst hb
    by_cases hc : c = 0
    · subst hc
      have h0 := congr_arg (eval ![(0 : ℂ), 0, 1]) hEq
      simp [quarticHom] at h0
    · -- `G = a X + c Z` (`c ≠ 0`), so `G(0, y, 1) = c ≠ 0`, forcing `y ↦ f(0, y) = 2(y²+1)²`
      -- wait: `G(x, y, 1) = a x + c`. If `a = 0`, `G = c Z`, so `Z ∣ quarticHom`,
      -- contradicting `quarticHom(1, 0, 0) = 2`.
      by_cases ha : a = 0
      · subst ha
        have h0 := congr_arg (eval ![(1 : ℂ), 0, 0]) hEq
        simp [quarticHom] at h0
      · -- `G(-c/a, y, 1) = 0` for all `y`, so `quarticF (-c/a) y = 0` for all `y`.
        have h0 := congr_arg (eval ![-c / a, 0, 1]) hEq
        have h1 := congr_arg (eval ![-c / a, 1, 1]) hEq
        have h2 := congr_arg (eval ![-c / a, 2, 1]) hEq
        have hG0 : a * (-c / a) + 0 * (0 : ℂ) + c * 1 = 0 := by field_simp [ha]; ring
        have hG1 : a * (-c / a) + 0 * (1 : ℂ) + c * 1 = 0 := by field_simp [ha]; ring
        have hG2 : a * (-c / a) + 0 * (2 : ℂ) + c * 1 = 0 := by field_simp [ha]; ring
        simp only [quarticHom, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 h2
        rw [hG0, zero_mul] at h0
        rw [hG1, zero_mul] at h1
        rw [hG2, zero_mul] at h2
        -- Subtracting eliminates `x^4, x^3, x^2` terms:
        -- `h1 - h0` gives `-x^2 + 6 = 0`; `h2 - h0` gives `-6 x^2 + 48 = 0`, contradiction!
        have hcomb : (4 : ℂ) * (h1 - h0) - (h2 - h0) = 0 := by rw [h0, h1, h2]; ring
        ring_nf at hcomb
        -- Wait: compute exact linear combination:
        -- f(x,0) = 2x^4+x^3-8x^2+2, f(x,1) = 2x^4+x^3-9x^2+8, f(x,2) = 2x^4+x^3-14x^2+50
        -- 6*(f(x,1)-f(x,0)) - (f(x,2)-f(x,0)) = 6*(-x^2+6) - (-6x^2+48) = -12 ≠ 0!
        have hcontra : (6 : ℂ) * ((2 * (-c / a) ^ 4 + (-c / a) ^ 3 * 1 -
            2 * (-c / a) ^ 2 * 1 ^ 2 + (-c / a) ^ 2 * 1 * 1 - 8 * (-c / a) ^ 2 * 1 ^ 2 +
            2 * 1 ^ 4 + 4 * 1 ^ 2 * 1 ^ 2 + 2 * 1 ^ 4) -
            (2 * (-c / a) ^ 4 + (-c / a) ^ 3 * 1 - 2 * (-c / a) ^ 2 * 0 ^ 2 +
            (-c / a) ^ 2 * 0 * 1 - 8 * (-c / a) ^ 2 * 1 ^ 2 + 2 * 0 ^ 4 +
            4 * 0 ^ 2 * 1 ^ 2 + 2 * 1 ^ 4)) -
          ((2 * (-c / a) ^ 4 + (-c / a) ^ 3 * 1 - 2 * (-c / a) ^ 2 * 2 ^ 2 +
            (-c / a) ^ 2 * 2 * 1 - 8 * (-c / a) ^ 2 * 1 ^ 2 + 2 * 2 ^ 4 +
            4 * 2 ^ 2 * 1 ^ 2 + 2 * 1 ^ 4) -
            (2 * (-c / a) ^ 4 + (-c / a) ^ 3 * 1 - 2 * (-c / a) ^ 2 * 0 ^ 2 +
            (-c / a) ^ 2 * 0 * 1 - 8 * (-c / a) ^ 2 * 1 ^ 2 + 2 * 0 ^ 4 +
            4 * 0 ^ 2 * 1 ^ 2 + 2 * 1 ^ 4)) = -12 := by ring
        rw [h0, h1, h2] at hcontra
        norm_num at hcontra
  · -- `b ≠ 0`: setting `x = 0, y = -c/b, z = 1` gives `2((-c/b)² + 1)² = 0`, so `-c/b = ±i`.
    set α := -a / b
    set β := -c / b
    have hline : ∀ x : ℂ, quarticF x (α * x + β) = 0 := by
      intro x
      have hx := congr_arg (eval ![x, α * x + β, 1]) hEq
      have hG0 : a * x + b * (α * x + β) + c * 1 = 0 := by
        simp only [α, β]; field_simp [hb]; ring
      simp only [quarticHom, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hx
      rw [hG0, zero_mul] at hx
      simpa only [quarticF, mul_one, one_pow] using hx
    have hβ : β ^ 2 + 1 = 0 := by
      have h0 := hline 0
      simp only [quarticF, mul_zero, zero_add, zero_pow (by norm_num : 4 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, sub_zero, add_zero] at h0
      have hfac : 2 * (β ^ 2 + 1) ^ 2 = 0 := by linear_combination h0
      exact pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (by norm_num))
    -- Expand `quarticF x (α * x + β)` as a degree-4 polynomial in `x` (vanishing identically).
    let p : Polynomial ℂ := quarticF Polynomial.X (Polynomial.C α * Polynomial.X + Polynomial.C β)
    have hp0 : p = 0 := by
      apply Polynomial.funext
      intro x
      rw [Polynomial.eval_zero]
      simpa only [p, quarticF, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat] using
        hline x
    have hc2 : -8 * α ^ 2 - 6 + β = 0 := by
      have h := congr_arg (fun q : Polynomial ℂ ↦ q.coeff 2) hp0
      simp only [p, quarticF, Polynomial.coeff_zero] at h
      -- Extract coeff 2 via `eval`? Simpler: evaluate `hline` at `x = 1, -1, 2, -2`!
      have h1 := hline 1
      have hm1 := hline (-1)
      have h2 := hline 2
      have hm2 := hline (-2)
      simp only [quarticF] at h1 hm1 h2 hm2
      linear_combination (4 * (h1 + hm1) - (h2 + hm2)) / 24 - 2 * (β ^ 2 + 1) * hβ
    have hc4 : 2 * α ^ 4 - 2 * α ^ 2 + 2 = 0 := by
      have h1 := hline 1
      have hm1 := hline (-1)
      have h2 := hline 2
      have hm2 := hline (-2)
      simp only [quarticF] at h1 hm1 h2 hm2
      linear_combination ((h2 + hm2) - 4 * (h1 + hm1)) / 24 + 2 * (β ^ 2 + 1) * hβ
    -- From `hc2`: `8 α² = β - 6`, so `64 α⁴ = β² - 12 β + 36 = 35 - 12 β`.
    -- Plugging into `32 * hc4 = 64 α⁴ - 64 α² + 64 = 0` gives `147 - 20 β = 0`, contradicting `β² = -1`!
    have hlin : 147 - 20 * β = 0 := by
      linear_combination 32 * hc4 + (8 * α ^ 2 + β + 2) * hc2 + hβ
    have hcontra : (147 : ℂ) ^ 2 + 20 ^ 2 = 0 := by
      linear_combination (147 + 20 * β) * hlin + 400 * hβ
    norm_num at hcontra

private lemma no_deg2_factor_quarticHom (G H : MvPolynomial (Fin 3) ℂ)
    (hG : G.IsHomogeneous 2) (hH : H.IsHomogeneous 2) (hEq : quarticHom = G * H) : False := by
  obtain ⟨a₁, b₁, d₁, e₁, f₁, g₁, rfl⟩ := hom_deg2_form G hG
  obtain ⟨a₂, b₂, d₂, e₂, f₂, g₂, rfl⟩ := hom_deg2_form H hH
  -- Restrict to `X = 0, Z = 1`: `2(y² + 1)² = (e₁ y² + f₁ y + g₁)(e₂ y² + f₂ y + g₂)`.
  have hY : ∀ y : ℂ, 2 * (y ^ 2 + 1) ^ 2 =
      (e₁ * y ^ 2 + f₁ * y + g₁) * (e₂ * y ^ 2 + f₂ * y + g₂) := by
    intro y
    have h := congr_arg (eval ![(0 : ℂ), y, 1]) hEq
    simp only [quarticHom, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    linear_combination h
  have he12 : e₁ * e₂ = 2 := by
    have h0 := hY 0; have h1 := hY 1; have hm1 := hY (-1)
    have h2 := hY 2; have hm2 := hY (-2)
    linear_combination ((h2 + hm2) - 4 * (h1 + hm1) + 6 * h0) / 24
  have he1 : e₁ ≠ 0 := left_ne_zero_of_mul (by rw [he12]; norm_num)
  have he2 : e₂ ≠ 0 := right_ne_zero_of_mul (by rw [he12]; norm_num)
  -- Normalize: divide `G` by `e₁` and multiply `H` by `e₁` (so leading `y²` coeffs are `1` and `2`).
  let A₁ := a₁ / e₁; let B₁ := b₁ / e₁; let D₁ := d₁ / e₁
  let F₁ := f₁ / e₁; let G₁ := g₁ / e₁
  let A₂ := a₂ * e₁; let B₂ := b₂ * e₁; let D₂ := d₂ * e₁
  let F₂ := f₂ * e₁; let G₂ := g₂ * e₁
  have hnorm : ∀ x y : ℂ, quarticF x y =
      (y ^ 2 + F₁ * y + G₁ + x * (A₁ * x + B₁ * y + D₁)) *
      (2 * y ^ 2 + F₂ * y + G₂ + x * (A₂ * x + B₂ * y + D₂)) := by
    intro x y
    have h := congr_arg (eval ![x, y, 1]) hEq
    simp only [quarticHom, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    have hfac : (y ^ 2 + F₁ * y + G₁ + x * (A₁ * x + B₁ * y + D₁)) *
        (2 * y ^ 2 + F₂ * y + G₂ + x * (A₂ * x + B₂ * y + D₂)) =
        (a₁ * x ^ 2 + b₁ * x * y + d₁ * x * 1 + e₁ * y ^ 2 + f₁ * y * 1 + g₁ * 1 ^ 2) *
        (a₂ * x ^ 2 + b₂ * x * y + d₂ * x * 1 + e₂ * y ^ 2 + f₂ * y * 1 + g₂ * 1 ^ 2) := by
      simp only [A₁, B₁, D₁, F₁, G₁, A₂, B₂, D₂, F₂, G₂]
      field_simp [he1]
      linear_combination (a₁ * x ^ 2 + b₁ * x * y + d₁ * x + e₁ * y ^ 2 + f₁ * y + g₁) *
        y ^ 2 * (he12.symm)
    rw [hfac, ← h]
    simp only [quarticF]; ring
  -- Evaluate `hnorm 0 y`: `2 (y² + 1)² = (y² + F₁ y + G₁)(2 y² + F₂ y + G₂)`.
  have hY0 : ∀ y : ℂ, 2 * (y ^ 2 + 1) ^ 2 = (y ^ 2 + F₁ * y + G₁) * (2 * y ^ 2 + F₂ * y + G₂) := by
    intro y; have h := hnorm 0 y; simp only [quarticF] at h; linear_combination h
  -- Evaluate at `y = ±i` to force `(F₁, G₁)` and `(F₂, G₂)` into Case A or Case B!
  have hI := hY0 Complex.I
  have hmI := hY0 (-Complex.I)
  have hI0 : (Complex.I ^ 2 + F₁ * Complex.I + G₁) * (2 * Complex.I ^ 2 + F₂ * Complex.I + G₂) = 0 := by
    rw [← hI]; simp [Complex.I_sq]
  have hmI0 : ((-Complex.I) ^ 2 + F₁ * (-Complex.I) + G₁) *
      (2 * (-Complex.I) ^ 2 + F₂ * (-Complex.I) + G₂) = 0 := by
    rw [← hmI]; simp [Complex.I_sq]
  -- Extract coefficient equations of `y^3, y^2, y^1, y^0` in `hY0`:
  have hy0 : G₁ * G₂ = 2 := by simpa using (hY0 0).symm
  have hy3 : 2 * F₁ + F₂ = 0 := by
    have h1 := hY0 1; have hm1 := hY0 (-1); have h2 := hY0 2; have hm2 := hY0 (-2)
    linear_combination ((hm2 - h2) - 2 * (hm1 - h1)) / 12
  have hy2 : 2 * G₁ + F₁ * F₂ + G₂ = 4 := by
    have h0 := hY0 0; have h1 := hY0 1; have hm1 := hY0 (-1); have h2 := hY0 2; have hm2 := hY0 (-2)
    linear_combination (4 * (h1 + hm1) - (h2 + hm2) - 6 * h0) / 12
  have hy1 : F₁ * G₂ + F₂ * G₁ = 0 := by
    have h1 := hY0 1; have hm1 := hY0 (-1); have h2 := hY0 2; have hm2 := hY0 (-2)
    linear_combination (8 * (hm1 - h1) - (hm2 - h2)) / 12
  -- From `hy3`: `F₂ = -2 F₁`. Plug into `hy1`: `F₁ * (G₂ - 2 G₁) = 0`.
  have hFsplit : F₁ * (G₂ - 2 * G₁) = 0 := by linear_combination hy1 - G₁ * hy3
  rcases mul_eq_zero.mp hFsplit with hF1 | hGrel
  · -- Case A: `F₁ = 0`, `F₂ = 0`, `G₁ = 1`, `G₂ = 2`.
    have hF2 : F₂ = 0 := by linear_combination hy3 - 2 * hF1
    have hGsum : 2 * G₁ + G₂ = 4 := by linear_combination hy2 - F₂ * hF1
    have hG1 : G₁ = 1 := by
      have hsq : (G₁ - 1) ^ 2 = 0 := by linear_combination (hy0 - G₁ * hGsum) / 2
      exact sub_eq_zero.mp (pow_eq_zero hsq)
    have hG2 : G₂ = 2 := by linear_combination hGsum - 2 * hG1
    -- Now `G = (y² + 1) + x (A₁ x + B₁ y + D₁)`, `H = 2(y² + 1) + x (A₂ x + B₂ y + D₂)`.
    have hP : ∀ x y : ℂ, quarticF x y =
        (y ^ 2 + 1 + x * (A₁ * x + B₁ * y + D₁)) *
        (2 * (y ^ 2 + 1) + x * (A₂ * x + B₂ * y + D₂)) := by
      intro x y; simpa [hF1, hF2, hG1, hG2] using hnorm x y
    -- Extract the 5 coefficient equations from `hP`!
    -- `x^1 y^0`: `2 D₁ + D₂ = 0`, `x^1 y^1`: `2 B₁ + B₂ = 0`,
    -- `x^2 y^1`: `B₁ D₂ + B₂ D₁ = 1`, `x^3 y^1`: `A₁ B₂ + A₂ B₁ = 0`, `x^3 y^0`: `A₁ D₂ + A₂ D₁ = 1`.
    have hD : 2 * D₁ + D₂ = 0 := by
      have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
      simp only [quarticF] at h1 hm1 h2 hm2
      linear_combination (8 * (hm1 - h1) - (hm2 - h2)) / 12
    have hB : 2 * B₁ + B₂ = 0 := by
      have h11 := hP 1 1; have hm11 := hP (-1) 1; have h21 := hP 2 1; have hm21 := hP (-2) 1
      have h1m := hP 1 (-1); have hm1m := hP (-1) (-1); have h2m := hP 2 (-1); have hm2m := hP (-2) (-1)
      simp only [quarticF] at h11 hm11 h21 hm21 h1m hm1m h2m hm2m
      linear_combination (8 * ((hm11 - h11) - (hm1m - h1m)) - ((hm21 - h21) - (hm2m - h2m))) / 48
    have hBD : B₁ * D₂ + B₂ * D₁ = 1 := by
      have h11 := hP 1 1; have hm11 := hP (-1) 1; have h21 := hP 2 1; have hm21 := hP (-2) 1
      have h1m := hP 1 (-1); have hm1m := hP (-1) (-1); have h2m := hP 2 (-1); have hm2m := hP (-2) (-1)
      simp only [quarticF] at h11 hm11 h21 hm21 h1m hm1m h2m hm2m
      linear_combination (4 * ((h11 + hm11) - (h1m + hm1m)) - ((h21 + hm21) - (h2m + hm2m))) / (-24)
    have hAB : A₁ * B₂ + A₂ * B₁ = 0 := by
      have h11 := hP 1 1; have hm11 := hP (-1) 1; have h21 := hP 2 1; have hm21 := hP (-2) 1
      have h1m := hP 1 (-1); have hm1m := hP (-1) (-1); have h2m := hP 2 (-1); have hm2m := hP (-2) (-1)
      simp only [quarticF] at h11 hm11 h21 hm21 h1m hm1m h2m hm2m
      linear_combination (((hm21 - h21) - (hm2m - h2m)) - 2 * ((hm11 - h11) - (hm1m - h1m))) / 24
    have hAD : A₁ * D₂ + A₂ * D₁ = 1 := by
      have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
      simp only [quarticF] at h1 hm1 h2 hm2
      linear_combination ((hm2 - h2) - 2 * (hm1 - h1)) / 12
    have hB1_ne : B₁ ≠ 0 := by
      intro h0
      have h1 : (0 : ℂ) = 1 := by linear_combination -hBD + (D₂ - 2 * D₁) * h0 + D₁ * hB
      exact zero_ne_one h1
    have hA_rel : A₂ - 2 * A₁ = 0 := by
      have hmul : B₁ * (A₂ - 2 * A₁) = 0 := by linear_combination hAB - A₁ * hB
      exact (mul_eq_zero.mp hmul).resolve_left hB1_ne
    have hcontra : (0 : ℂ) = 1 := by linear_combination -hAD + A₁ * hD + D₁ * hA_rel
    exact zero_ne_one hcontra
  · -- Case B: `G₂ = 2 G₁`, so `2 G₁² = 2` (`G₁ = ±1`).
    -- If `G₁ = 1`, `G₂ = 2`, then `hy2` gives `F₁ F₂ = 0`, so `F₁ = 0` (already impossible above).
    -- If `G₁ = -1`, `G₂ = -2`, then `hy2` gives `-2 F₁² = 8`, so `F₁ = ±2i`, `F₂ = ∓4i`.
    have hG1sq : G₁ ^ 2 = 1 := by linear_combination (hy0 - G₁ * hGrel) / 2
    have hGcases : G₁ = 1 ∨ G₁ = -1 := by
      have hfac : (G₁ - 1) * (G₁ + 1) = 0 := by linear_combination hG1sq
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hGcases with hG1 | hG1
    · have hG2 : G₂ = 2 := by linear_combination hGrel + 2 * hG1
      have hF1sq : F₁ ^ 2 = 0 := by linear_combination (F₁ * hy3 - hy2 + 2 * hG1 + hG2) / 2
      have hF1 : F₁ = 0 := pow_eq_zero hF1sq
      have hF2 : F₂ = 0 := by linear_combination hy3 - 2 * hF1
      -- Identical to Case A!
      have hP : ∀ x y : ℂ, quarticF x y =
          (y ^ 2 + 1 + x * (A₁ * x + B₁ * y + D₁)) *
          (2 * (y ^ 2 + 1) + x * (A₂ * x + B₂ * y + D₂)) := by
        intro x y; simpa [hF1, hF2, hG1, hG2] using hnorm x y
      have hD : 2 * D₁ + D₂ = 0 := by
        have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
        simp only [quarticF] at h1 hm1 h2 hm2
        linear_combination (8 * (hm1 - h1) - (hm2 - h2)) / 12
      have hB : 2 * B₁ + B₂ = 0 := by
        have h11 := hP 1 1; have hm11 := hP (-1) 1; have h21 := hP 2 1; have hm21 := hP (-2) 1
        have h1m := hP 1 (-1); have hm1m := hP (-1) (-1); have h2m := hP 2 (-1); have hm2m := hP (-2) (-1)
        simp only [quarticF] at h11 hm11 h21 hm21 h1m hm1m h2m hm2m
        linear_combination (8 * ((hm11 - h11) - (hm1m - h1m)) - ((hm21 - h21) - (hm2m - h2m))) / 48
      have hBD : B₁ * D₂ + B₂ * D₁ = 1 := by
        have h11 := hP 1 1; have hm11 := hP (-1) 1; have h21 := hP 2 1; have hm21 := hP (-2) 1
        have h1m := hP 1 (-1); have hm1m := hP (-1) (-1); have h2m := hP 2 (-1); have hm2m := hP (-2) (-1)
        simp only [quarticF] at h11 hm11 h21 hm21 h1m hm1m h2m hm2m
        linear_combination (4 * ((h11 + hm11) - (h1m + hm1m)) - ((h21 + hm21) - (h2m + hm2m))) / (-24)
      have hAB : A₁ * B₂ + A₂ * B₁ = 0 := by
        have h11 := hP 1 1; have hm11 := hP (-1) 1; have h21 := hP 2 1; have hm21 := hP (-2) 1
        have h1m := hP 1 (-1); have hm1m := hP (-1) (-1); have h2m := hP 2 (-1); have hm2m := hP (-2) (-1)
        simp only [quarticF] at h11 hm11 h21 hm21 h1m hm1m h2m hm2m
        linear_combination (((hm21 - h21) - (hm2m - h2m)) - 2 * ((hm11 - h11) - (hm1m - h1m))) / 24
      have hAD : A₁ * D₂ + A₂ * D₁ = 1 := by
        have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
        simp only [quarticF] at h1 hm1 h2 hm2
        linear_combination ((hm2 - h2) - 2 * (hm1 - h1)) / 12
      have hB1_ne : B₁ ≠ 0 := by
        intro h0
        have h1 : (0 : ℂ) = 1 := by linear_combination -hBD + (D₂ - 2 * D₁) * h0 + D₁ * hB
        exact zero_ne_one h1
      have hA_rel : A₂ - 2 * A₁ = 0 := by
        have hmul : B₁ * (A₂ - 2 * A₁) = 0 := by linear_combination hAB - A₁ * hB
        exact (mul_eq_zero.mp hmul).resolve_left hB1_ne
      have hcontra : (0 : ℂ) = 1 := by linear_combination -hAD + A₁ * hD + D₁ * hA_rel
      exact zero_ne_one hcontra
    · -- `G₁ = -1`, `G₂ = -2`, `F₁² = -4`, `F₂ = -2 F₁`.
      have hG2 : G₂ = -2 := by linear_combination hGrel + 2 * hG1
      have hF1sq : F₁ ^ 2 = -4 := by linear_combination (F₁ * hy3 - hy2 + 2 * hG1 + hG2) / 2
      have hF1_ne : F₁ ≠ 0 := by
        intro h0; rw [h0] at hF1sq; norm_num at hF1sq
      have hF2 : F₂ = -2 * F₁ := by linear_combination hy3
      have hP : ∀ x y : ℂ, quarticF x y =
          (y ^ 2 + F₁ * y - 1 + x * (A₁ * x + B₁ * y + D₁)) *
          (2 * y ^ 2 - 2 * F₁ * y - 2 + x * (A₂ * x + B₂ * y + D₂)) := by
        intro x y
        have h := hnorm x y
        rw [hG1, hG2, hF2] at h
        linear_combination h
      -- Extract `x^1 y^0`, `x^1 y^1`, `x^1 y^3`, and `x^3 y^0` coefficients:
      have hD : 2 * D₁ + D₂ = 0 := by
        have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
        simp only [quarticF] at h1 hm1 h2 hm2
        linear_combination (8 * (h1 - hm1) - (h2 - hm2)) / 12
      have hAD : A₁ * D₂ + A₂ * D₁ = 1 := by
        have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
        simp only [quarticF] at h1 hm1 h2 hm2
        linear_combination ((hm2 - h2) - 2 * (hm1 - h1)) / 12
      -- Look at `c₁(y) := coeff of x^1 in RHS = (y^2 + F₁ y - 1)(B₂ y + D₂) + (2 y^2 - 2 F₁ y - 2)(B₁ y + D₁)`.
      -- Since `quarticF` has NO `x^1` term, `c₁(y) = 0` for all `y`!
      have hc1 : ∀ y : ℂ, (y ^ 2 + F₁ * y - 1) * (B₂ * y + D₂) +
          (2 * y ^ 2 - 2 * F₁ * y - 2) * (B₁ * y + D₁) = 0 := by
        intro y
        have h1 := hP 1 y; have hm1 := hP (-1) y; have h2 := hP 2 y; have hm2 := hP (-2) y
        simp only [quarticF] at h1 hm1 h2 hm2
        linear_combination (8 * (hm1 - h1) - (hm2 - h2)) / 12
      have hB : 2 * B₁ + B₂ = 0 := by
        have h1 := hc1 1; have hm1 := hc1 (-1); have h2 := hc1 2; have hm2 := hc1 (-2)
        linear_combination ((h2 - hm2) - 2 * (h1 - hm1)) / 12
      have hFD : F₁ * (D₂ - 2 * D₁) = 0 := by
        have h1 := hc1 1; have hm1 := hc1 (-1); have h2 := hc1 2; have hm2 := hc1 (-2)
        linear_combination (8 * (h1 - hm1) - (h2 - hm2)) / 12 + hB
      have hDrel : D₂ - 2 * D₁ = 0 := (mul_eq_zero.mp hFD).resolve_left hF1_ne
      have hD1 : D₁ = 0 := by linear_combination (hD - hDrel) / 4
      have hD2 : D₂ = 0 := by linear_combination hD - 2 * hD1
      have hcontra : (0 : ℂ) = 1 := by linear_combination -hAD + A₁ * hD2 + A₂ * hD1
      exact zero_ne_one hcontra

/-- **Lemma 6.1 (Irreducibility)**: The homogenized 2-nodal quartic (6.1) is irreducible in
`ℂ[X, Y, Z]`. -/
theorem quarticFMv_homog_irreducible : Irreducible (homogenizeC 4 quarticFMv) := by
  rw [homogenizeC_quarticFMv]
  have hFne : quarticHom ≠ 0 := by
    intro h0
    have h1 := congr_arg (eval ![(0 : ℂ), 0, 1]) h0
    simp [quarticHom] at h1
  refine ⟨?_, ?_⟩
  · -- Not a unit (degree 4 > 0).
    intro hu
    rcases hu with ⟨u, hu⟩
    have hmul : quarticHom * (u⁻¹ : (MvPolynomial (Fin 3) ℂ)ˣ).val = 1 := by
      rw [← hu]; exact u.mul_inv
    obtain ⟨d₁, d₂, hsum, hG, _⟩ :=
      isHomogeneous_factors_of_mul (by rw [hmul]; exact isHomogeneous_one ℂ (Fin 3))
        (by rw [hmul]; exact one_ne_zero)
    have h4 : d₁ = 4 := by
      have hcoeff : quarticHom.coeff (Finsupp.single 2 4) ≠ 0 := by
        have h1 := congr_arg (eval ![(0 : ℂ), 0, 1]) (rfl : quarticHom = quarticHom)
        intro h0
        have heval : eval ![(0 : ℂ), 0, 1] quarticHom = 2 := by simp [quarticHom]
        have heval0 : eval ![(0 : ℂ), 0, 1] quarticHom = 0 := by
          rw [eval_eq']
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hsum4 := quarticHom_isHomogeneous (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hsum4
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          by_cases h01 : e 0 = 0 ∧ e 1 = 0
          · have he_eq : e = Finsupp.single 2 4 := by
              ext i; fin_cases i <;> simp [h01.1, h01.2]; omega
            rw [he_eq, h0, zero_mul]
          · push Not at h01
            by_cases h0' : e 0 ≠ 0
            · simp [zero_pow h0']
            · push Not at h0'
              simp [zero_pow (h01 h0')]
        rw [heval] at heval0
        norm_num at heval0
      have hd1 := hG hcoeff
      have h4' : (Finsupp.single (2 : Fin 3) 4).sum (fun _ k ↦ k) = 4 := by simp
      omega
    omega
  · intro G H hEq
    by_contra hnot
    push Not at hnot
    obtain ⟨d₁, d₂, hsum, hG, hH⟩ :=
      isHomogeneous_factors_of_mul (hEq ▸ quarticHom_isHomogeneous) (hEq ▸ hFne)
    have hd1 : 1 ≤ d₁ := by
      by_contra h0
      have hd0 : d₁ = 0 := by omega
      rw [hd0] at hG
      have hGC : G = C (G.coeff 0) := by
        ext e; rw [coeff_C]
        by_cases he : e = 0
        · subst he; simp
        · simp only [he, ↓reduceIte]
          by_contra hne'
          have hs := hG hne'
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hs
          apply he; ext i; fin_cases i <;> simp <;> omega
      have hc0 : G.coeff 0 ≠ 0 := fun h0 ↦
        left_ne_zero_of_mul (hEq ▸ hFne) (by rw [hGC, h0, map_zero])
      exact hnot.1 (by rw [hGC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hd2 : 1 ≤ d₂ := by
      by_contra h0
      have hd0 : d₂ = 0 := by omega
      rw [hd0] at hH
      have hHC : H = C (H.coeff 0) := by
        ext e; rw [coeff_C]
        by_cases he : e = 0
        · subst he; simp
        · simp only [he, ↓reduceIte]
          by_contra hne'
          have hs := hH hne'
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hs
          apply he; ext i; fin_cases i <;> simp <;> omega
      have hc0 : H.coeff 0 ≠ 0 := fun h0 ↦
        right_ne_zero_of_mul (hEq ▸ hFne) (by rw [hHC, h0, map_zero])
      exact hnot.2 (by rw [hHC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hcases : d₁ = 1 ∨ d₁ = 2 ∨ d₂ = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact no_deg1_factor_quarticHom G H hG hEq
    · exact no_deg2_factor_quarticHom G H hG (by rwa [show d₂ = 2 by omega] at hH) hEq
    · exact no_deg1_factor_quarticHom H G hH (by rw [hEq, mul_comm])

end LogarithmicRigidity
