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
   counterexampleForm.IsNonDicriticalAt p` by combining `L_∞` emptiness,
   `prop_6_2_all_affine_singularities_nondicritical`, and `lemma_2_1_nondicritical_germ`.
4. **Irreducibility of the 2-nodal quartic `homogenizeC 4 quarticFMv`**:
   Proves `Irreducible (homogenizeC 4 quarticFMv)` over `ℂ` by elementary homogeneous
   factorization analysis (`(1, 3)` and `(2, 2)` degree splits).
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. General Homogenization and Homogeneous Factorization Lemmas -/

private lemma finsupp_weight_one_eq_sum {σ : Type*} [Fintype σ] (e : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) e = ∑ i, e i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

private lemma finsupp_degree_eq_sum {σ : Type*} [Fintype σ] (e : σ →₀ ℕ) :
    Finsupp.degree e = ∑ i, e i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi

private lemma eval₂_ofNat_eq (v : Fin 2 → ℂ) (n : ℕ) [n.AtLeastTwo] :
    eval₂ (algebraMap ℝ ℂ) v (no_index (OfNat.ofNat n) : MvPolynomial (Fin 2) ℝ) =
      (OfNat.ofNat n : ℂ) := by
  change (eval₂Hom (algebraMap ℝ ℂ) v) (OfNat.ofNat n) = _
  exact map_ofNat _ _

private lemma isHomogeneous_eval_smul {D : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hD : D.IsHomogeneous d) (t : ℂ) (p : Fin 3 → ℂ) :
    eval (t • p) D = t ^ d * eval p D := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : e 0 + e 1 + e 2 = d := by
    have h1 := hD (MvPolynomial.mem_support_iff.mp he)
    rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at h1
    exact h1
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← hdeg]
  ring

private lemma eval_aeval_poly {σ : Type*} (v : σ → Polynomial ℂ) (D : MvPolynomial σ ℂ) (z : ℂ) :
    Polynomial.eval z (aeval v D) = eval (fun i ↦ Polynomial.eval z (v i)) D := by
  change (Polynomial.evalRingHom z) (eval₂ (algebraMap ℂ (Polynomial ℂ)) v D) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.evalRingHom z).comp (algebraMap ℂ (Polynomial ℂ)) = RingHom.id ℂ := by
    ext c; simp
  rw [hcomp]
  rfl

private lemma eval_aeval_mv {σ τ : Type*} (v : σ → MvPolynomial τ ℂ) (D : MvPolynomial σ ℂ)
    (w : τ → ℂ) :
    eval w (aeval v D) = eval (fun i ↦ eval w (v i)) D := by
  change (eval w) (eval₂ (algebraMap ℂ (MvPolynomial τ ℂ)) v D) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (eval w).comp (algebraMap ℂ (MvPolynomial τ ℂ)) = RingHom.id ℂ := by
    ext c; simp
  rw [hcomp]
  rfl

private lemma isUnit_C_of_ne_zero {c : ℂ} (hc : c ≠ 0) :
    IsUnit (C c : MvPolynomial (Fin 3) ℂ) :=
  ⟨⟨C c, C c⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc, map_one],
    by rw [← map_mul, inv_mul_cancel₀ hc, map_one]⟩, rfl⟩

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
  rw [finsupp_degree_eq_sum, Fin.sum_univ_three]
  simp [Finsupp.add_apply]
  omega

lemma eval_homogenizeC_one (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) (x y : ℂ) :
    eval ![x, y, 1] (homogenizeC d f) = eval₂ (algebraMap ℝ ℂ) ![x, y] f := by
  classical
  unfold homogenizeC
  rw [map_sum, eval₂_eq']
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_two]
  simp [Finsupp.add_apply]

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
    rw [hscale, isHomogeneous_eval_smul hD, h1, mul_zero]
  · push Not at hp2
    let q : Polynomial ℂ :=
      aeval ![Polynomial.C (p 0), Polynomial.C (p 1), Polynomial.X] D
    have hq_eval : ∀ z : ℂ, q.eval z = eval ![p 0, p 1, z] D := by
      intro z
      dsimp only [q]
      rw [eval_aeval_poly]
      congr 2; funext i; fin_cases i <;> simp
    have hq_zero : q = 0 := by
      by_contra hne
      have hfin : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
      have hinf : (Set.univ \ ({0} ∪ (q.roots.toFinset : Set ℂ))).Infinite :=
        Set.infinite_univ.sdiff ((Set.finite_singleton 0).union hfin)
      obtain ⟨z, hz⟩ := hinf.nonempty
      have hz0 : z ≠ 0 := fun h ↦ hz.2 (Or.inl h)
      have hz_root : q.eval z = 0 := by
        rw [hq_eval]
        have hscale : ![p 0, p 1, z] = z • ![p 0 / z, p 1 / z, 1] := by
          ext i; fin_cases i <;> simp [hz0, mul_div_cancel₀]
        rw [hscale, isHomogeneous_eval_smul hD, h1, mul_zero]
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

private lemma coeff_homogeneousComponent_mul_of_min {G H : MvPolynomial (Fin 3) ℂ}
    {aMin bMin : ℕ}
    (hG : ∀ e : Fin 3 →₀ ℕ, G.coeff e ≠ 0 → aMin ≤ ∑ i, e i)
    (hH : ∀ e : Fin 3 →₀ ℕ, H.coeff e ≠ 0 → bMin ≤ ∑ i, e i) :
    homogeneousComponent (aMin + bMin) (G * H) =
      homogeneousComponent aMin G * homogeneousComponent bMin H := by
  classical
  ext e
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases he : Finsupp.degree e = aMin + bMin
  · simp only [he, ↓reduceIte]
    rw [finsupp_degree_eq_sum] at he
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent,
      finsupp_degree_eq_sum, finsupp_degree_eq_sum]
    have hsum : (∑ i, uv.1 i) + (∑ i, uv.2 i) = aMin + bMin := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i, uv.1 i + uv.2 i = e i := fun i ↦ by
        rw [← Finsupp.add_apply, huv]
      simp_rw [this]
      exact he
    by_cases hG0 : G.coeff uv.1 = 0
    · simp [hG0]
    · by_cases hH0 : H.coeff uv.2 = 0
      · simp [hH0]
      · have ha := hG uv.1 hG0
        have hb := hH uv.2 hH0
        have ha_eq : ∑ i, uv.1 i = aMin := by omega
        have hb_eq : ∑ i, uv.2 i = bMin := by omega
        simp [ha_eq, hb_eq]
  · simp only [he, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply he
      rw [finsupp_degree_eq_sum] at h1 h2 ⊢
      have : ∀ i, e i = uv.1 i + uv.2 i := fun i ↦ by rw [← huv, Finsupp.add_apply]
      simp_rw [this, Finset.sum_add_distrib, h1, h2]
    · simp
    · simp
    · simp

private lemma coeff_homogeneousComponent_mul_of_max {G H : MvPolynomial (Fin 3) ℂ}
    {aMax bMax : ℕ}
    (hG : ∀ e : Fin 3 →₀ ℕ, G.coeff e ≠ 0 → ∑ i, e i ≤ aMax)
    (hH : ∀ e : Fin 3 →₀ ℕ, H.coeff e ≠ 0 → ∑ i, e i ≤ bMax) :
    homogeneousComponent (aMax + bMax) (G * H) =
      homogeneousComponent aMax G * homogeneousComponent bMax H := by
  classical
  ext e
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases he : Finsupp.degree e = aMax + bMax
  · simp only [he, ↓reduceIte]
    rw [finsupp_degree_eq_sum] at he
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent,
      finsupp_degree_eq_sum, finsupp_degree_eq_sum]
    have hsum : (∑ i, uv.1 i) + (∑ i, uv.2 i) = aMax + bMax := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i, uv.1 i + uv.2 i = e i := fun i ↦ by
        rw [← Finsupp.add_apply, huv]
      simp_rw [this]
      exact he
    by_cases hG0 : G.coeff uv.1 = 0
    · simp [hG0]
    · by_cases hH0 : H.coeff uv.2 = 0
      · simp [hH0]
      · have ha := hG uv.1 hG0
        have hb := hH uv.2 hH0
        have ha_eq : ∑ i, uv.1 i = aMax := by omega
        have hb_eq : ∑ i, uv.2 i = bMax := by omega
        simp [ha_eq, hb_eq]
  · simp only [he, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply he
      rw [finsupp_degree_eq_sum] at h1 h2 ⊢
      have : ∀ i, e i = uv.1 i + uv.2 i := fun i ↦ by rw [← huv, Finsupp.add_apply]
      simp_rw [this, Finset.sum_add_distrib, h1, h2]
    · simp
    · simp
    · simp

/-- Every factor of a nonzero homogeneous polynomial in `ℂ[X, Y, Z]` is homogeneous. -/
lemma isHomogeneous_factors_of_mul {G H : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hGH : (G * H).IsHomogeneous d) (hne : G * H ≠ 0) :
    ∃ d₁ d₂ : ℕ, d₁ + d₂ = d ∧ G.IsHomogeneous d₁ ∧ H.IsHomogeneous d₂ := by
  classical
  have hG0 : G ≠ 0 := left_ne_zero_of_mul hne
  have hH0 : H ≠ 0 := right_ne_zero_of_mul hne
  let degsG : Finset ℕ := G.support.image (fun e ↦ ∑ i, e i)
  let degsH : Finset ℕ := H.support.image (fun e ↦ ∑ i, e i)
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
    have hcoeff := congr_arg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff e) h0
    rw [coeff_homogeneousComponent, finsupp_degree_eq_sum] at hcoeff
    simp only [↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact MvPolynomial.mem_support_iff.mp he hcoeff
  have hH_comp_ne : ∀ k ∈ degsH, homogeneousComponent k H ≠ 0 := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
    intro h0
    have hcoeff := congr_arg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff e) h0
    rw [coeff_homogeneousComponent, finsupp_degree_eq_sum] at hcoeff
    simp only [↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact MvPolynomial.mem_support_iff.mp he hcoeff
  have hG_min : ∀ e : Fin 3 →₀ ℕ, G.coeff e ≠ 0 → aMin ≤ ∑ i, e i := fun e he ↦
    Finset.min'_le degsG (∑ i, e i)
      (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr he, rfl⟩)
  have hH_min : ∀ e : Fin 3 →₀ ℕ, H.coeff e ≠ 0 → bMin ≤ ∑ i, e i := fun e he ↦
    Finset.min'_le degsH (∑ i, e i)
      (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr he, rfl⟩)
  have hG_max : ∀ e : Fin 3 →₀ ℕ, G.coeff e ≠ 0 → ∑ i, e i ≤ aMax := fun e he ↦
    Finset.le_max' degsG (∑ i, e i)
      (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr he, rfl⟩)
  have hH_max : ∀ e : Fin 3 →₀ ℕ, H.coeff e ≠ 0 → ∑ i, e i ≤ bMax := fun e he ↦
    Finset.le_max' degsH (∑ i, e i)
      (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr he, rfl⟩)
  have hmin_ne : homogeneousComponent (aMin + bMin) (G * H) ≠ 0 := by
    rw [coeff_homogeneousComponent_mul_of_min hG_min hH_min]
    exact mul_ne_zero (hG_comp_ne aMin (Finset.min'_mem _ _))
      (hH_comp_ne bMin (Finset.min'_mem _ _))
  have hmax_ne : homogeneousComponent (aMax + bMax) (G * H) ≠ 0 := by
    rw [coeff_homogeneousComponent_mul_of_max hG_max hH_max]
    exact mul_ne_zero (hG_comp_ne aMax (Finset.max'_mem _ _))
      (hH_comp_ne bMax (Finset.max'_mem _ _))
  have hcomp_zero : ∀ k, k ≠ d → homogeneousComponent k (G * H) = 0 := by
    intro k hk
    ext e
    rw [coeff_homogeneousComponent]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with he
    · by_contra hne'
      have hd' := hGH hne'
      rw [finsupp_weight_one_eq_sum] at hd'
      rw [finsupp_degree_eq_sum] at he
      exact hk (he.symm.trans hd')
    · rfl
  have hmin_d : aMin + bMin = d := by
    by_contra hne'; exact hmin_ne (hcomp_zero _ hne')
  have hmax_d : aMax + bMax = d := by
    by_contra hne'; exact hmax_ne (hcomp_zero _ hne')
  have ha_eq : aMin = aMax := by omega
  have hb_eq : bMin = bMax := by omega
  refine ⟨aMin, bMin, hmin_d, ?_, ?_⟩
  · intro e he
    rw [finsupp_weight_one_eq_sum]
    have h1 := hG_min e he
    have h2 := hG_max e he
    omega
  · intro e he
    rw [finsupp_weight_one_eq_sum]
    have h1 := hH_min e he
    have h2 := hH_max e he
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

private lemma totalDegree_ofNat_mul_le (k : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    ((k : MvPolynomial (Fin 2) ℝ) * p).totalDegree ≤ p.totalDegree := by
  have hk : (k : MvPolynomial (Fin 2) ℝ) = C (k : ℝ) := by simp
  rw [hk]
  refine le_trans (totalDegree_mul _ _) ?_
  simp only [totalDegree_C, zero_add, le_refl]

private lemma totalDegree_X_pow_le (i : Fin 2) (n : ℕ) :
    ((X i : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree ≤ n := by
  refine le_trans (totalDegree_pow _ _) ?_
  simp [totalDegree_X]

private lemma td_add_le {p q : MvPolynomial (Fin 2) ℝ} {n : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) : (p + q).totalDegree ≤ n :=
  le_trans (totalDegree_add _ _) (max_le hp hq)

private lemma td_sub_le {p q : MvPolynomial (Fin 2) ℝ} {n : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) : (p - q).totalDegree ≤ n :=
  le_trans (totalDegree_sub _ _) (max_le hp hq)

private lemma td_mul_le {p q : MvPolynomial (Fin 2) ℝ} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  le_trans (totalDegree_mul _ _) (add_le_add hp hq)

lemma counterexampleP3_totalDegree : counterexampleP3.totalDegree ≤ 3 := by
  unfold counterexampleP3
  have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  refine td_sub_le (td_sub_le (td_sub_le (td_sub_le (td_add_le (td_sub_le (td_add_le ?_ ?_) ?_) ?_)
    ?_) ?_) ?_) ?_
  · exact le_trans (totalDegree_ofNat_mul_le 8 _) (totalDegree_X_pow_le 0 3)
  · exact td_mul_le (le_trans (totalDegree_ofNat_mul_le 172 _) (totalDegree_X_pow_le 0 2)) hX1
  · exact le_trans (totalDegree_ofNat_mul_le 39 _)
      (le_trans (totalDegree_X_pow_le 0 2) (by decide))
  · exact td_mul_le (le_trans (totalDegree_ofNat_mul_le 12 _) hX0) (totalDegree_X_pow_le 1 2)
  · exact le_trans (td_mul_le (le_trans (totalDegree_ofNat_mul_le 48 _) hX0) hX1) (by decide)
  · exact le_trans (totalDegree_ofNat_mul_le 4 _) (le_trans hX0 (by decide))
  · exact le_trans (totalDegree_ofNat_mul_le 312 _) (totalDegree_X_pow_le 1 3)
  · exact le_trans (totalDegree_ofNat_mul_le 312 _) (le_trans hX1 (by decide))

lemma counterexampleQ3_totalDegree : counterexampleQ3.totalDegree ≤ 3 := by
  unfold counterexampleQ3
  have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  refine td_add_le (td_add_le (td_add_le (td_sub_le (td_add_le (td_sub_le (td_add_le
    (td_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact le_trans (totalDegree_ofNat_mul_le 320 _) (totalDegree_X_pow_le 0 3)
  · exact td_mul_le (le_trans (totalDegree_ofNat_mul_le 16 _) (totalDegree_X_pow_le 0 2)) hX1
  · exact le_trans (totalDegree_ofNat_mul_le 21 _)
      (le_trans (totalDegree_X_pow_le 0 2) (by decide))
  · exact td_mul_le (le_trans (totalDegree_ofNat_mul_le 144 _) hX0) (totalDegree_X_pow_le 1 2)
  · exact le_trans (td_mul_le (le_trans (totalDegree_ofNat_mul_le 78 _) hX0) hX1) (by decide)
  · exact le_trans (totalDegree_ofNat_mul_le 612 _) (le_trans hX0 (by decide))
  · exact le_trans (totalDegree_ofNat_mul_le 8 _) (totalDegree_X_pow_le 1 3)
  · exact le_trans (totalDegree_ofNat_mul_le 48 _)
      (le_trans (totalDegree_X_pow_le 1 2) (by decide))
  · exact le_trans (totalDegree_ofNat_mul_le 8 _) (le_trans hX1 (by decide))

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
  simp only [counterexamplePh, counterexampleP3, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
    eval₂_X, eval₂_ofNat_eq, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma homogenizeC_counterexampleQ3 :
    homogenizeC 3 counterexampleQ3 = counterexampleQh := by
  refine homogenizeC_eq_of_isHomogeneous 3 counterexampleQ3 counterexampleQ3_totalDegree
    counterexampleQh counterexampleQh_hom fun x y ↦ ?_
  simp only [counterexampleQh, counterexampleQ3, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
    eval₂_X, eval₂_ofNat_eq, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma homogenizeC_counterexampleR3 :
    homogenizeC 3 counterexampleR3 = counterexampleRh := by
  refine homogenizeC_eq_of_isHomogeneous 3 counterexampleR3
    (counterexampleR3_isHomogeneous.totalDegree_le)
    counterexampleRh counterexampleRh_hom fun x y ↦ ?_
  simp only [counterexampleRh, counterexampleR3, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat_eq,
    map_mul, map_pow, map_ofNat, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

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
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨by ring, by ring, by ring⟩

lemma counterexampleForm_eval_Linf (X0 Y0 : ℂ) :
    eval ![X0, Y0, 0] counterexampleForm.A = 48 * Y0 ^ 4 ∧
    eval ![X0, Y0, 0] counterexampleForm.B = -(48 * X0 * Y0 ^ 3) ∧
    eval ![X0, Y0, 0] counterexampleForm.C =
      Y0 * (8 * X0 ^ 3 + 172 * X0 ^ 2 * Y0 + 12 * X0 * Y0 ^ 2 - 312 * Y0 ^ 3) -
      X0 * (320 * X0 ^ 3 + 16 * X0 ^ 2 * Y0 - 144 * X0 * Y0 ^ 2 + 8 * Y0 ^ 3) := by
  simp only [counterexampleForm, counterexamplePh, counterexampleQh, counterexampleRh,
    map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨by ring, by ring, by ring⟩

lemma counterexampleForm_isSaturated : counterexampleForm.IsSaturated := by
  intro H hHA hHB _hHC
  by_contra hnu
  have hAne : counterexampleForm.A ≠ 0 := by
    intro h0
    have h1 := congr_arg (eval ![(0 : ℂ), 1, 0]) h0
    rw [(counterexampleForm_eval_Linf 0 1).1, map_zero] at h1
    norm_num at h1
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
      · simp only [Ne.symm he, ↓reduceIte]
        by_contra hne'
        have hsum := hHhom hne'
        rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at hsum
        apply he
        ext i; fin_cases i <;> simp <;> omega
    have hc0 : H.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hHC
      exact left_ne_zero_of_mul hAK_ne hHC
    exact hnu (by rw [hHC]; exact isUnit_C_of_ne_zero hc0)
  let h : MvPolynomial (Fin 2) ℂ :=
    aeval ![X (0 : Fin 2), X (1 : Fin 2), (1 : MvPolynomial (Fin 2) ℂ)] H
  have hh_eval : ∀ x y : ℂ, eval ![x, y] h = eval ![x, y, 1] H := by
    intro x y
    dsimp only [h]
    rw [eval_aeval_mv]
    congr 2; funext i; fin_cases i <;> simp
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
  by_cases hy : ∀ e ∈ h.support, e 1 = 0
  · let px : Polynomial ℂ := aeval ![Polynomial.X, (0 : Polynomial ℂ)] h
    have hpx_eval : ∀ x : ℂ, px.eval x = eval ![x, 0] h := by
      intro x
      dsimp only [px]
      rw [eval_aeval_poly]
      congr 2; funext i; fin_cases i <;> simp
    have hh_indep : ∀ x y : ℂ, eval ![x, y] h = px.eval x := by
      intro x y
      rw [hpx_eval, eval_eq', eval_eq']
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      simp [hy e he]
    by_cases hdeg : px.natDegree = 0
    · have hpxC : px = Polynomial.C (px.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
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
      norm_num at hA0
    · obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root px (by
        intro h0
        have hnat := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        exact hdeg hnat)
      have hall : ∀ y : ℂ, vecP x₀ y = 0 ∧ vecQ x₀ y = 0 := fun y ↦
        h_root_sing x₀ y (by rw [hh_indep]; exact hx₀)
      exact counterexample_saturation_cert.1 x₀ hall
  · push Not at hy
    obtain ⟨e₀, he₀, he₀1⟩ := hy
    let k : ℕ := (h.support.image (fun e ↦ e 1)).max' ⟨e₀ 1, Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩⟩
    have hk_pos : 1 ≤ k := by
      have hle : e₀ 1 ≤ k :=
        Finset.le_max' (h.support.image (fun e ↦ e 1)) (e₀ 1)
          (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩)
      omega
    let leadX : Polynomial ℂ :=
      ∑ e ∈ h.support.filter (fun e ↦ e 1 = k), Polynomial.C (h.coeff e) * Polynomial.X ^ (e 0)
    have hlead_ne : leadX ≠ 0 := by
      have hk_mem : k ∈ h.support.image (fun e ↦ e 1) := Finset.max'_mem _ _
      rcases Finset.mem_image.mp hk_mem with ⟨em, hem, hem1⟩
      intro h0
      have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (em 0)) h0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
      rw [Finset.sum_eq_single em] at hc
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
        simp only [↓reduceIte, mul_one] at hc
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
    obtain ⟨x₀, hx₀⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    have hlead_x₀ : leadX.eval x₀ ≠ 0 := fun h0 ↦
      hx₀.2 (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlead_ne).mpr h0)))
    have helim_x₀ : elimP.eval x₀ ≠ 0 := fun h0 ↦
      hx₀.2 (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots helim_ne).mpr h0)))
    let py : Polynomial ℂ := aeval ![Polynomial.C x₀, Polynomial.X] h
    have hpy_eval : ∀ y : ℂ, py.eval y = eval ![x₀, y] h := by
      intro y
      dsimp only [py]
      rw [eval_aeval_poly]
      congr 2; funext i; fin_cases i <;> simp
    have hpy_coeff_k : py.coeff k = leadX.eval x₀ := by
      dsimp only [py, leadX]
      rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Polynomial.eval_finsetSum]
      rw [← Finset.sum_filter_add_sum_filter_not h.support (fun e ↦ e 1 = k)]
      have hzero : ∑ e ∈ h.support.filter (fun e ↦ ¬ e 1 = k),
          ((algebraMap ℂ (Polynomial ℂ)) (h.coeff e) *
            ∏ i : Fin 2, (![Polynomial.C x₀, Polynomial.X] i) ^ e i).coeff k = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        rw [Finset.mem_filter] at he
        rw [Fin.prod_univ_two]
        change (Polynomial.C (h.coeff e) *
          (Polynomial.C x₀ ^ e 0 * Polynomial.X ^ e 1)).coeff k = 0
        rw [← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm he.2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_filter] at he
      rw [Fin.prod_univ_two]
      change (Polynomial.C (h.coeff e) *
        (Polynomial.C x₀ ^ e 0 * Polynomial.X ^ e 1)).coeff k = _
      rw [← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [he.2.symm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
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

private lemma eval_zero_eq_coeff_zero (p : MvPolynomial (Fin 2) ℂ) :
    eval ![0, 0] p = p.coeff 0 := by
  classical
  rw [eval_eq']
  by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ p.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro e _ hne
      have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
        by_contra h; push Not at h; apply hne; ext i; fin_cases i <;> simp [h.1, h.2]
      rw [Fin.prod_univ_two]
      rcases hex with h | h <;> simp [zero_pow h]
    · intro h; exact absurd h0 h
  · rw [MvPolynomial.notMem_support_iff.mp h0]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hne : e ≠ 0 := fun h ↦ h0 (h ▸ he)
    have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
      by_contra h; push Not at h; apply hne; ext i; fin_cases i <;> simp [h.1, h.2]
    rw [Fin.prod_univ_two]
    rcases hex with h | h <;> simp [zero_pow h]

private lemma pderiv_ofNat_zero (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat n) : MvPolynomial (Fin 2) ℂ) = 0 := by
  have h : (OfNat.ofNat n : MvPolynomial (Fin 2) ℂ) = C (OfNat.ofNat n : ℂ) := rfl
  rw [h, pderiv_C]

private lemma isNonDicriticalGerm_mul_unit {u a b : MvPowerSeries (Fin 2) ℂ}
    (hu : IsUnit u) (h : IsNonDicriticalGerm a b) :
    IsNonDicriticalGerm (u * a) (u * b) := by
  rcases hu with ⟨u', rfl⟩
  have hinv : IsUnit (↑u'⁻¹ : MvPowerSeries (Fin 2) ℂ) := u'⁻¹.isUnit
  have ha : (↑u'⁻¹ : MvPowerSeries (Fin 2) ℂ) * (↑u' * a) = a := by
    rw [← mul_assoc]; simp
  have hb : (↑u'⁻¹ : MvPowerSeries (Fin 2) ℂ) * (↑u' * b) = b := by
    rw [← mul_assoc]; simp
  exact isNonDicriticalGerm_of_unit_mul hinv (by rwa [ha, hb])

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
      eval_zero_eq_coeff_zero]
  have h1 : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries qShift) =
      eval ![0, 0] (pderiv 0 qShift) := by
    rw [coeff_mvPolyToPowerSeries, eval_zero_eq_coeff_zero, MvPolynomial.coeff_pderiv]
    simp
  have h2 : MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries qShift) =
      eval ![0, 0] (pderiv 1 qShift) := by
    rw [coeff_mvPolyToPowerSeries, eval_zero_eq_coeff_zero, MvPolynomial.coeff_pderiv]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    simp only [qShift, vecQ, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  · rw [h1]
    simp only [qShift, vecQ, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      pderiv_ofNat_zero, Pi.single_apply, ↓reduceIte, one_ne_zero,
      eval_X, eval_C, map_mul, map_pow, map_ofNat, map_zero, map_one, map_natCast,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [h2]
    simp only [qShift, vecQ, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      pderiv_ofNat_zero, Pi.single_apply, ↓reduceIte, zero_ne_one,
      eval_X, eval_C, map_mul, map_pow, map_ofNat, map_zero, map_one, map_natCast,
      Matrix.cons_val_zero, Matrix.cons_val_one]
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
      eval_zero_eq_coeff_zero]
  have h1 : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries pShift) =
      eval ![0, 0] (pderiv 0 pShift) := by
    rw [coeff_mvPolyToPowerSeries, eval_zero_eq_coeff_zero, MvPolynomial.coeff_pderiv]
    simp
  have h2 : MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries pShift) =
      eval ![0, 0] (pderiv 1 pShift) := by
    rw [coeff_mvPolyToPowerSeries, eval_zero_eq_coeff_zero, MvPolynomial.coeff_pderiv]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    simp only [pShift, vecP, map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat,
      eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  · rw [h1]
    simp only [pShift, vecP, map_neg, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      pderiv_ofNat_zero, Pi.single_apply, ↓reduceIte, one_ne_zero,
      eval_X, eval_C, map_mul, map_pow, map_ofNat, map_zero, map_one, map_natCast,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [h2]
    simp only [pShift, vecP, map_neg, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      pderiv_ofNat_zero, Pi.single_apply, ↓reduceIte, zero_ne_one,
      eval_X, eval_C, map_mul, map_pow, map_ofNat, map_zero, map_one, map_natCast,
      Matrix.cons_val_zero, Matrix.cons_val_one]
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
    rw [hL.1] at hA0
    rw [hL.2.2] at hC0
    have hp1 : p 1 = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hA0).resolve_left (by norm_num))
    rw [hp1] at hC0
    have hp0_4 : -(320 : ℂ) * p 0 ^ 4 = 0 := by linear_combination hC0
    have hp0 : p 0 = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hp0_4).resolve_left (by norm_num))
    exact hXY.elim (fun h ↦ h hp0) (fun h ↦ h hp1)
  · set x₀ := p 0 / p 2
    set y₀ := p 1 / p 2
    have hscale : p = p 2 • ![x₀, y₀, 1] := by
      ext i; fin_cases i <;> simp [x₀, y₀, hp2, mul_div_cancel₀]
    have hQ0 : vecQ x₀ y₀ = 0 := by
      rw [hscale, isHomogeneous_eval_smul counterexampleForm.homA] at hA0
      have hpow : p 2 ^ 4 ≠ 0 := pow_ne_zero 4 hp2
      have h1 := (mul_eq_zero.mp hA0).resolve_left hpow
      rwa [(counterexampleForm_eval_one x₀ y₀).1] at h1
    have hP0 : vecP x₀ y₀ = 0 := by
      rw [hscale, isHomogeneous_eval_smul counterexampleForm.homB] at hB0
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
    · have hsubst : ∀ u : Fin 2 → ℂ,
          (fun i ↦ eval u (chartLinearSubst M i)) = p 2 • ![u 0 + x₀, u 1 + y₀, 1] := by
        intro u; funext i
        fin_cases i
        · simp [chartLinearSubst, M, x₀, mul_add, mul_div_cancel₀ _ hp2]
        · simp [chartLinearSubst, M, y₀, mul_add, mul_div_cancel₀ _ hp2]
        · simp [chartLinearSubst, M]
      have hchartA : counterexampleForm.chartA M =
          MvPowerSeries.C (p 2 ^ 5) *
            mvPolyToPowerSeries (vecQ (X 0 + C x₀) (X 1 + C y₀)) := by
        rw [← mvPolyToPowerSeries_C_mul]
        unfold HomogOneForm.chartA
        congr 1
        apply MvPolynomial.funext
        intro u
        simp only [map_add, map_mul, eval_C, eval_aeval_mv, hsubst,
          isHomogeneous_eval_smul counterexampleForm.homA,
          (counterexampleForm_eval_one (u 0 + x₀) (u 1 + y₀)).1]
        have hM00 : M 0 0 = p 2 := rfl
        have hM10 : M 1 0 = 0 := rfl
        have hM20 : M 2 0 = 0 := rfl
        rw [hM00, hM10, hM20]
        simp only [zero_mul, add_zero]
        have hevQ : eval u (vecQ (X 0 + C x₀) (X 1 + C y₀)) = vecQ (u 0 + x₀) (u 1 + y₀) := by
          simp [vecQ]
        rw [hevQ]
        ring
      have hchartB : counterexampleForm.chartB M =
          MvPowerSeries.C (p 2 ^ 5) *
            mvPolyToPowerSeries (-vecP (X 0 + C x₀) (X 1 + C y₀)) := by
        rw [← mvPolyToPowerSeries_C_mul]
        unfold HomogOneForm.chartB
        congr 1
        apply MvPolynomial.funext
        intro u
        simp only [map_add, map_mul, eval_C, eval_aeval_mv, hsubst,
          isHomogeneous_eval_smul counterexampleForm.homB,
          (counterexampleForm_eval_one (u 0 + x₀) (u 1 + y₀)).2.1]
        have hM01 : M 0 1 = 0 := rfl
        have hM11 : M 1 1 = p 2 := rfl
        have hM21 : M 2 1 = 0 := rfl
        rw [hM01, hM11, hM21]
        simp only [zero_mul, zero_add, add_zero]
        have hevP : eval u (-vecP (X 0 + C x₀) (X 1 + C y₀)) = -vecP (u 0 + x₀) (u 1 + y₀) := by
          simp [vecP]
        rw [hevP]
        ring
      rw [hchartA, hchartB]
      have hu : IsUnit (MvPowerSeries.C (p 2 ^ 5) : MvPowerSeries (Fin 2) ℂ) :=
        (MvPowerSeries.isUnit_iff_constantCoeff).mpr
          (by rw [MvPowerSeries.constantCoeff_C]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero 5 hp2))
      refine isNonDicriticalGerm_mul_unit hu ?_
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
  have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
  refine td_add_le (td_add_le (td_add_le (td_sub_le (td_add_le (td_sub_le (td_add_le ?_ ?_) ?_) ?_)
    ?_) ?_) ?_) ?_
  · exact le_trans (totalDegree_ofNat_mul_le 2 _) (totalDegree_X_pow_le 0 4)
  · exact le_trans (totalDegree_X_pow_le 0 3) (by decide)
  · exact td_mul_le (le_trans (totalDegree_ofNat_mul_le 2 _) (totalDegree_X_pow_le 0 2))
      (totalDegree_X_pow_le 1 2)
  · exact le_trans (td_mul_le (totalDegree_X_pow_le 0 2) hX1) (by decide)
  · exact le_trans (totalDegree_ofNat_mul_le 8 _)
      (le_trans (totalDegree_X_pow_le 0 2) (by decide))
  · exact le_trans (totalDegree_ofNat_mul_le 2 _) (totalDegree_X_pow_le 1 4)
  · exact le_trans (totalDegree_ofNat_mul_le 4 _)
      (le_trans (totalDegree_X_pow_le 1 2) (by decide))
  · change (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4; simp

lemma homogenizeC_quarticFMv : homogenizeC 4 quarticFMv = quarticHom := by
  refine homogenizeC_eq_of_isHomogeneous 4 quarticFMv quarticFMv_totalDegree
    quarticHom quarticHom_isHomogeneous fun x y ↦ ?_
  simp only [quarticHom, quarticFMv, quarticF, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
    eval₂_X, eval₂_ofNat_eq, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma hom_deg1_form (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous 1) :
    ∃ a b c : ℂ, G = C a * X 0 + C b * X 1 + C c * X 2 := by
  refine ⟨G.coeff (Finsupp.single 0 1), G.coeff (Finsupp.single 1 1),
    G.coeff (Finsupp.single 2 1), ?_⟩
  apply MvPolynomial.funext
  intro p
  rw [eval_eq']
  have hsub : G.support ⊆ {Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1} := by
    intro e he
    have hsum := hG (MvPolynomial.mem_support_iff.mp he)
    rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at hsum
    have h012 : (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0) ∨ (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 0) ∨
        (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1) := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h012 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
  rw [Finset.sum_subset hsub (fun e _ he ↦ by simp [MvPolynomial.notMem_support_iff.mp he])]
  have hne01 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  have hne02 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 0; simp at this
  have hne12 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 2 1 := by
    intro h; have := Finsupp.ext_iff.mp h 1; simp at this
  rw [Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton]
  simp [Finsupp.single_apply]
  ring

private lemma hom_deg2_form (G : MvPolynomial (Fin 3) ℂ) (hG : G.IsHomogeneous 2) :
    ∃ a b c d e f : ℂ,
      G = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 0 * X 2 +
          C d * X 1 ^ 2 + C e * X 1 * X 2 + C f * X 2 ^ 2 := by
  let e00 : Fin 3 →₀ ℕ := Finsupp.single 0 2
  let e01 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let e02 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let e11 : Fin 3 →₀ ℕ := Finsupp.single 1 2
  let e12 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  let e22 : Fin 3 →₀ ℕ := Finsupp.single 2 2
  refine ⟨G.coeff e00, G.coeff e01, G.coeff e02, G.coeff e11, G.coeff e12, G.coeff e22, ?_⟩
  apply MvPolynomial.funext
  intro p
  rw [eval_eq']
  have hsub : G.support ⊆ {e00, e01, e02, e11, e12, e22} := by
    intro m hm
    have hsum := hG (MvPolynomial.mem_support_iff.mp hm)
    rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at hsum
    have h0 : m 0 ≤ 2 := by omega
    have h1 : m 1 ≤ 2 := by omega
    have h2 : m 2 ≤ 2 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases h0' : m 0 <;> interval_cases h1' : m 1 <;> interval_cases h2' : m 2 <;>
      try omega
    · right; right; right; right; right; ext i; fin_cases i <;> simp [e22, h0', h1', h2']
    · right; right; right; right; left; ext i; fin_cases i <;> simp [e12, h0', h1', h2']
    · right; right; right; left; ext i; fin_cases i <;> simp [e11, h0', h1', h2']
    · right; right; left; ext i; fin_cases i <;> simp [e02, h0', h1', h2']
    · right; left; ext i; fin_cases i <;> simp [e01, h0', h1', h2']
    · left; ext i; fin_cases i <;> simp [e00, h0', h1', h2']
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
  have hdistinct : ∀ (u v : Fin 3 →₀ ℕ), (∃ i, u i ≠ v i) → u ≠ v :=
    fun _ _ ⟨i, hi⟩ h ↦ hi (congr_arg (fun f : Fin 3 →₀ ℕ ↦ f i) h)
  rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hdistinct _ _ ⟨0, by simp [e00, e01]⟩, hdistinct _ _ ⟨0, by simp [e00, e02]⟩,
          hdistinct _ _ ⟨0, by simp [e00, e11]⟩, hdistinct _ _ ⟨0, by simp [e00, e12]⟩,
          hdistinct _ _ ⟨0, by simp [e00, e22]⟩⟩),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hdistinct _ _ ⟨1, by simp [e01, e02]⟩, hdistinct _ _ ⟨0, by simp [e01, e11]⟩,
          hdistinct _ _ ⟨0, by simp [e01, e12]⟩, hdistinct _ _ ⟨0, by simp [e01, e22]⟩⟩),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hdistinct _ _ ⟨0, by simp [e02, e11]⟩, hdistinct _ _ ⟨0, by simp [e02, e12]⟩,
          hdistinct _ _ ⟨0, by simp [e02, e22]⟩⟩),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hdistinct _ _ ⟨1, by simp [e11, e12]⟩, hdistinct _ _ ⟨1, by simp [e11, e22]⟩⟩),
      Finset.sum_insert (by
        simp only [Finset.mem_singleton]
        exact hdistinct _ _ ⟨1, by simp [e12, e22]⟩),
      Finset.sum_singleton]
  simp [Fin.prod_univ_three, e00, e01, e02, e11, e12, e22, Finsupp.add_apply, Finsupp.single_apply]
  ring

private lemma no_deg1_factor_quarticHom (G H : MvPolynomial (Fin 3) ℂ)
    (hG : G.IsHomogeneous 1) (hEq : quarticHom = G * H) : False := by
  obtain ⟨a, b, c, rfl⟩ := hom_deg1_form G hG
  by_cases hb : b = 0
  · subst hb
    by_cases hc : c = 0
    · subst hc
      have h0 := congr_arg (eval ![(0 : ℂ), 0, 1]) hEq
      simp [quarticHom] at h0
    · by_cases ha : a = 0
      · subst ha
        have h0 := congr_arg (eval ![(1 : ℂ), 0, 0]) hEq
        simp [quarticHom] at h0
      · have h0 := congr_arg (eval ![-c / a, 0, 1]) hEq
        have h1 := congr_arg (eval ![-c / a, 1, 1]) hEq
        have h2 := congr_arg (eval ![-c / a, 2, 1]) hEq
        have hG0 : a * (-c / a) + 0 * (0 : ℂ) + c * 1 = 0 := by field_simp [ha]; ring
        have hG1 : a * (-c / a) + 0 * (1 : ℂ) + c * 1 = 0 := by field_simp [ha]; ring
        have hG2 : a * (-c / a) + 0 * (2 : ℂ) + c * 1 = 0 := by field_simp [ha]; ring
        simp only [quarticHom, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        rw [hG0, zero_mul] at h0
        rw [hG1, zero_mul] at h1
        rw [hG2, zero_mul] at h2
        have hcontra : (-12 : ℂ) = 0 := by linear_combination 6 * (h1 - h0) - (h2 - h0)
        norm_num at hcontra
  · set α := -a / b
    set β := -c / b
    have hline : ∀ x : ℂ, quarticF x (α * x + β) = 0 := by
      intro x
      have hx := congr_arg (eval ![x, α * x + β, 1]) hEq
      have hG0 : a * x + b * (α * x + β) + c * 1 = 0 := by
        simp only [α, β]; field_simp [hb]; ring
      simp only [quarticHom, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hx
      rw [hG0, zero_mul] at hx
      simpa only [quarticF, mul_one, one_pow] using hx
    clear_value α β
    have hβ : β ^ 2 + 1 = 0 := by
      have h0 := hline 0
      simp only [quarticF] at h0
      have hfac : 2 * (β ^ 2 + 1) ^ 2 = 0 := by linear_combination h0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (by norm_num))
    have hc2 : -8 * α ^ 2 - 6 + β = 0 := by
      have h1 := hline 1
      have hm1 := hline (-1)
      have h2 := hline 2
      have hm2 := hline (-2)
      simp only [quarticF] at h1 hm1 h2 hm2
      linear_combination (16 * (h1 + hm1) - (h2 + hm2)) / 24 -
        ((5 / 2 : ℂ) * (β ^ 2 + 1) + 2 * (6 * α ^ 2 - 1)) * hβ
    have hc4 : 2 * α ^ 4 - 2 * α ^ 2 + 2 = 0 := by
      have h1 := hline 1
      have hm1 := hline (-1)
      have h2 := hline 2
      have hm2 := hline (-2)
      simp only [quarticF] at h1 hm1 h2 hm2
      linear_combination ((h2 + hm2) - 4 * (h1 + hm1)) / 24 + ((1 / 2 : ℂ) * (β ^ 2 + 1)) * hβ
    have hlin : 147 - 20 * β = 0 := by
      linear_combination 32 * hc4 + (8 * α ^ 2 + β - 14) * hc2 - hβ
    have hcontra : (147 : ℂ) ^ 2 + 20 ^ 2 = 0 := by
      linear_combination (147 + 20 * β) * hlin + 400 * hβ
    norm_num at hcontra

private lemma no_deg2_caseA (A₁ B₁ D₁ A₂ B₂ D₂ : ℂ)
    (hP : ∀ x y : ℂ, quarticF x y =
      (y ^ 2 + 1 + x * (A₁ * x + B₁ * y + D₁)) *
      (2 * (y ^ 2 + 1) + x * (A₂ * x + B₂ * y + D₂))) : False := by
  have hD : 2 * D₁ + D₂ = 0 := by
    have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
    simp only [quarticF] at h1 hm1 h2 hm2
    linear_combination (8 * (hm1 - h1) - (hm2 - h2)) / 12
  have hB : 2 * B₁ + B₂ = 0 := by
    have h11 := hP 1 1; have hm11 := hP (-1) 1; have h21 := hP 2 1; have hm21 := hP (-2) 1
    have h1m := hP 1 (-1); have hm1m := hP (-1) (-1)
    have h2m := hP 2 (-1); have hm2m := hP (-2) (-1)
    simp only [quarticF] at h11 hm11 h21 hm21 h1m hm1m h2m hm2m
    linear_combination (8 * ((hm11 - h11) - (hm1m - h1m)) - ((hm21 - h21) - (hm2m - h2m))) / 48
  have hBD : B₁ * D₂ + B₂ * D₁ = 1 := by
    have h11 := hP 1 1; have hm11 := hP (-1) 1; have h21 := hP 2 1; have hm21 := hP (-2) 1
    have h1m := hP 1 (-1); have hm1m := hP (-1) (-1)
    have h2m := hP 2 (-1); have hm2m := hP (-2) (-1)
    simp only [quarticF] at h11 hm11 h21 hm21 h1m hm1m h2m hm2m
    linear_combination
      (16 * ((h11 + hm11) - (h1m + hm1m)) - ((h21 + hm21) - (h2m + hm2m))) / (-48)
  have hAB : A₁ * B₂ + A₂ * B₁ = 0 := by
    have h11 := hP 1 1; have hm11 := hP (-1) 1; have h21 := hP 2 1; have hm21 := hP (-2) 1
    have h1m := hP 1 (-1); have hm1m := hP (-1) (-1)
    have h2m := hP 2 (-1); have hm2m := hP (-2) (-1)
    simp only [quarticF] at h11 hm11 h21 hm21 h1m hm1m h2m hm2m
    linear_combination (((hm21 - h21) - (hm2m - h2m)) - 2 * ((hm11 - h11) - (hm1m - h1m))) / 24
  have hAD : A₁ * D₂ + A₂ * D₁ = 1 := by
    have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
    simp only [quarticF] at h1 hm1 h2 hm2
    linear_combination ((hm2 - h2) - 2 * (hm1 - h1)) / 12
  have hB1_ne : B₁ ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = 0 := by linear_combination -hBD + (D₂ - 2 * D₁) * h0 + D₁ * hB
    exact one_ne_zero h1
  have hA_rel : A₂ - 2 * A₁ = 0 := by
    have hmul : B₁ * (A₂ - 2 * A₁) = 0 := by linear_combination hAB - A₁ * hB
    exact (mul_eq_zero.mp hmul).resolve_left hB1_ne
  have hcontra : (1 : ℂ) = 0 := by linear_combination -hAD + A₁ * hD + D₁ * hA_rel
  exact one_ne_zero hcontra

private lemma no_deg2_factor_quarticHom (G H : MvPolynomial (Fin 3) ℂ)
    (hG : G.IsHomogeneous 2) (hH : H.IsHomogeneous 2) (hEq : quarticHom = G * H) : False := by
  obtain ⟨a₁, b₁, d₁, e₁, f₁, g₁, rfl⟩ := hom_deg2_form G hG
  obtain ⟨a₂, b₂, d₂, e₂, f₂, g₂, rfl⟩ := hom_deg2_form H hH
  have hY : ∀ y : ℂ, 2 * (y ^ 2 + 1) ^ 2 =
      (e₁ * y ^ 2 + f₁ * y + g₁) * (e₂ * y ^ 2 + f₂ * y + g₂) := by
    intro y
    have h := congr_arg (eval ![(0 : ℂ), y, 1]) hEq
    simp only [quarticHom, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    linear_combination h
  have he12 : e₁ * e₂ = 2 := by
    have h0 := hY 0; have h1 := hY 1; have hm1 := hY (-1)
    have h2 := hY 2; have hm2 := hY (-2)
    linear_combination -(((h2 + hm2) - 4 * (h1 + hm1) + 6 * h0) / 24)
  have he1 : e₁ ≠ 0 := left_ne_zero_of_mul (by rw [he12]; norm_num)
  set A₁ := a₁ / e₁; set B₁ := b₁ / e₁; set D₁ := d₁ / e₁
  set F₁ := f₁ / e₁; set G₁ := g₁ / e₁
  set A₂ := a₂ * e₁; set B₂ := b₂ * e₁; set D₂ := d₂ * e₁
  set F₂ := f₂ * e₁; set G₂ := g₂ * e₁
  have hnorm : ∀ x y : ℂ, quarticF x y =
      (y ^ 2 + F₁ * y + G₁ + x * (A₁ * x + B₁ * y + D₁)) *
      (2 * y ^ 2 + F₂ * y + G₂ + x * (A₂ * x + B₂ * y + D₂)) := by
    intro x y
    have h := congr_arg (eval ![x, y, 1]) hEq
    simp only [quarticHom, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    have hfac : (y ^ 2 + F₁ * y + G₁ + x * (A₁ * x + B₁ * y + D₁)) *
        (2 * y ^ 2 + F₂ * y + G₂ + x * (A₂ * x + B₂ * y + D₂)) =
        (a₁ * x ^ 2 + b₁ * x * y + d₁ * x * 1 + e₁ * y ^ 2 + f₁ * y * 1 + g₁ * 1 ^ 2) *
        (a₂ * x ^ 2 + b₂ * x * y + d₂ * x * 1 + e₂ * y ^ 2 + f₂ * y * 1 + g₂ * 1 ^ 2) := by
      simp only [A₁, B₁, D₁, F₁, G₁, A₂, B₂, D₂, F₂, G₂]
      field_simp [he1]
      linear_combination (a₁ * x ^ 2 + b₁ * x * y + d₁ * x + e₁ * y ^ 2 + f₁ * y + g₁) *
        y ^ 2 * he12.symm
    rw [hfac, ← h]
    simp only [quarticF]; ring
  clear_value A₁ B₁ D₁ F₁ G₁ A₂ B₂ D₂ F₂ G₂
  have hY0 : ∀ y : ℂ, 2 * (y ^ 2 + 1) ^ 2 = (y ^ 2 + F₁ * y + G₁) * (2 * y ^ 2 + F₂ * y + G₂) := by
    intro y; have h := hnorm 0 y; simp only [quarticF] at h; linear_combination h
  have hy0 : G₁ * G₂ = 2 := by simpa using (hY0 0).symm
  have hy3 : 2 * F₁ + F₂ = 0 := by
    have h1 := hY0 1; have hm1 := hY0 (-1); have h2 := hY0 2; have hm2 := hY0 (-2)
    linear_combination ((hm2 - h2) - 2 * (hm1 - h1)) / 12
  have hy2 : 2 * G₁ + F₁ * F₂ + G₂ = 4 := by
    have h0 := hY0 0; have h1 := hY0 1; have hm1 := hY0 (-1); have h2 := hY0 2; have hm2 := hY0 (-2)
    linear_combination (16 * (h1 + hm1) - (h2 + hm2) - 30 * h0) / (-24)
  have hy1 : F₁ * G₂ + F₂ * G₁ = 0 := by
    have h1 := hY0 1; have hm1 := hY0 (-1); have h2 := hY0 2; have hm2 := hY0 (-2)
    linear_combination (8 * (hm1 - h1) - (hm2 - h2)) / 12
  have hFsplit : F₁ * (G₂ - 2 * G₁) = 0 := by linear_combination hy1 - G₁ * hy3
  rcases mul_eq_zero.mp hFsplit with hF1 | hGrel
  · have hF2 : F₂ = 0 := by linear_combination hy3 - 2 * hF1
    have hGsum : 2 * G₁ + G₂ = 4 := by linear_combination hy2 - F₂ * hF1
    have hG1 : G₁ = 1 := by
      have hsq : (G₁ - 1) ^ 2 = 0 := by linear_combination (hy0 - G₁ * hGsum) / (-2)
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
    have hG2 : G₂ = 2 := by linear_combination hGsum - 2 * hG1
    exact no_deg2_caseA A₁ B₁ D₁ A₂ B₂ D₂ fun x y ↦ by
      have h := hnorm x y; rw [hF1, hF2, hG1, hG2] at h; linear_combination h
  · have hG1sq : G₁ ^ 2 = 1 := by linear_combination (hy0 - G₁ * hGrel) / 2
    have hGcases : G₁ = 1 ∨ G₁ = -1 := by
      have hfac : (G₁ - 1) * (G₁ + 1) = 0 := by linear_combination hG1sq
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hGcases with hG1 | hG1
    · have hG2 : G₂ = 2 := by linear_combination hGrel + 2 * hG1
      have hF1sq : F₁ ^ 2 = 0 := by linear_combination (F₁ * hy3 - hy2 + 2 * hG1 + hG2) / 2
      have hF1 : F₁ = 0 := eq_zero_of_pow_eq_zero hF1sq
      have hF2 : F₂ = 0 := by linear_combination hy3 - 2 * hF1
      exact no_deg2_caseA A₁ B₁ D₁ A₂ B₂ D₂ fun x y ↦ by
        have h := hnorm x y; rw [hF1, hF2, hG1, hG2] at h; linear_combination h
    · have hG2 : G₂ = -2 := by linear_combination hGrel + 2 * hG1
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
      have hD : 2 * D₁ + D₂ = 0 := by
        have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
        simp only [quarticF] at h1 hm1 h2 hm2
        linear_combination (8 * (h1 - hm1) - (h2 - hm2)) / 12
      have hAD : A₁ * D₂ + A₂ * D₁ = 1 := by
        have h1 := hP 1 0; have hm1 := hP (-1) 0; have h2 := hP 2 0; have hm2 := hP (-2) 0
        simp only [quarticF] at h1 hm1 h2 hm2
        linear_combination ((hm2 - h2) - 2 * (hm1 - h1)) / 12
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
      have hcontra : (1 : ℂ) = 0 := by linear_combination -hAD + A₁ * hD2 + A₂ * hD1
      exact one_ne_zero hcontra

/-- **Lemma 6.1 (Irreducibility)**: The homogenized 2-nodal quartic (6.1) is irreducible in
`ℂ[X, Y, Z]`. -/
theorem quarticFMv_homog_irreducible : Irreducible (homogenizeC 4 quarticFMv) := by
  rw [homogenizeC_quarticFMv]
  have hFne : quarticHom ≠ 0 := by
    intro h0
    have h1 := congr_arg (eval ![(0 : ℂ), 0, 1]) h0
    simp [quarticHom] at h1
  refine ⟨?_, ?_⟩
  · intro hu
    rcases hu with ⟨u, hu⟩
    have hmul : quarticHom * (u⁻¹ : (MvPolynomial (Fin 3) ℂ)ˣ).val = 1 := by
      rw [← hu]; exact u.mul_inv
    obtain ⟨d₁, d₂, hsum, hG, _⟩ :=
      isHomogeneous_factors_of_mul (by rw [hmul]; exact isHomogeneous_one (Fin 3) ℂ)
        (by rw [hmul]; exact one_ne_zero)
    have h4 : d₁ = 4 := by
      have hcoeff : quarticHom.coeff (Finsupp.single 2 4) ≠ 0 := by
        intro h0
        have heval : eval ![(0 : ℂ), 0, 1] quarticHom = 2 := by simp [quarticHom]
        have heval0 : eval ![(0 : ℂ), 0, 1] quarticHom = 0 := by
          rw [eval_eq']
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hsum4 := quarticHom_isHomogeneous (MvPolynomial.mem_support_iff.mp he)
          rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at hsum4
          rw [Fin.prod_univ_three]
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
      rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at hd1
      simp at hd1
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
        · simp only [Ne.symm he, ↓reduceIte]
          by_contra hne'
          have hs := hG hne'
          rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at hs
          apply he; ext i; fin_cases i <;> simp <;> omega
      have hc0 : G.coeff 0 ≠ 0 := fun h0 ↦
        left_ne_zero_of_mul (hEq ▸ hFne) (by rw [hGC, h0, map_zero])
      exact hnot.1 (by rw [hGC]; exact isUnit_C_of_ne_zero hc0)
    have hd2 : 1 ≤ d₂ := by
      by_contra h0
      have hd0 : d₂ = 0 := by omega
      rw [hd0] at hH
      have hHC : H = C (H.coeff 0) := by
        ext e; rw [coeff_C]
        by_cases he : e = 0
        · subst he; simp
        · simp only [Ne.symm he, ↓reduceIte]
          by_contra hne'
          have hs := hH hne'
          rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at hs
          apply he; ext i; fin_cases i <;> simp <;> omega
      have hc0 : H.coeff 0 ≠ 0 := fun h0 ↦
        right_ne_zero_of_mul (hEq ▸ hFne) (by rw [hHC, h0, map_zero])
      exact hnot.2 (by rw [hHC]; exact isUnit_C_of_ne_zero hc0)
    have hcases : d₁ = 1 ∨ d₁ = 2 ∨ d₂ = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact no_deg1_factor_quarticHom G H hG hEq
    · exact no_deg2_factor_quarticHom G H hG (by rwa [show d₂ = 2 by omega] at hH) hEq
    · exact no_deg1_factor_quarticHom H G hH (by rw [hEq, mul_comm])

end LogarithmicRigidity
