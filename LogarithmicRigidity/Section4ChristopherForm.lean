/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib
import ChallengeDefs
import LogarithmicRigidity.FormalSeparatrix
import LogarithmicRigidity.FormalBlowupCore
import LogarithmicRigidity.Section4ChristopherDynamics

/-!
# Section 4: Projective Foliation & Generic Non-Dicriticality of Christopher's Vector Field

Given a real homogeneous degree-`m` (`m ≥ 2`) polynomial `F ∈ ℝ[X, Y, Z]` (homogenization of
`f(x, y) = F(x, y, 1)`), defines the projective degree-`m` 1-form `christopherForm F M α β`
induced by `christopherVF f M α β`:
- `A = Z ((X + M Z) F_X + β F)`
- `B = Z ((X + M Z) F_Y - α F)`
- `C = Z (X + M Z) F_Z - ((m + β) X - α Y + m M Z) F`

Proves unconditionally (zero custom axioms, zero `sorry`):
1. `christopherForm_euler`: `X A + Y B + Z C = 0` identically.
2. `christopherForm_homog`: `A, B, C` are homogeneous of degree `m + 1`.
3. `christopherForm_nonDicritical_of_eigenratio`: any projective singularity `p ∈ ℂℙ²` whose
   affine chart linearization has invertible Jacobian with eigenvalue ratio `∉ ℚ_{>0}` (or
   `Re(lam₁ / lam₂) < 0`, or non-rational ratio) is non-dicritical via `lemma_2_1_nondicritical_germ`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-- Lift a real polynomial `F ∈ ℝ[X, Y, Z]` to `ℂ[X, Y, Z]`. -/
noncomputable def liftRtoC3 (F : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.map Complex.ofRealHom F

lemma liftRtoC3_isHomogeneous {n : ℕ} {F : MvPolynomial (Fin 3) ℝ} (hF : F.IsHomogeneous n) :
    (liftRtoC3 F).IsHomogeneous n := by
  intro e he
  unfold liftRtoC3 at he
  rw [MvPolynomial.coeff_map] at he
  have hne : F.coeff e ≠ 0 := fun h0 ↦ he (by rw [h0, map_zero])
  exact hF hne

lemma liftRtoC3_pderiv (i : Fin 3) (F : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv i (liftRtoC3 F) = liftRtoC3 (MvPolynomial.pderiv i F) := by
  ext e
  unfold liftRtoC3
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    MvPolynomial.coeff_pderiv]
  simp

/-- Projective degree-`m` 1-form `ω = A dX + B dY + C dZ` associated to a homogeneous degree-`m`
curve `F ∈ ℂ[X, Y, Z]` and parameters `M, α, β : ℂ`:
- `A = Z ((X + M Z) F_X + β F)`
- `B = Z ((X + M Z) F_Y - α F)`
- `C = Z (X + M Z) F_Z - ((m + β) X - α Y + m M Z) F`. -/
noncomputable def christopherForm {m : ℕ} (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous m)
    (M α β : ℂ) : HomogOneForm m where
  A := X 2 * ((X 0 + C M * X 2) * pderiv 0 F + C β * F)
  B := X 2 * ((X 0 + C M * X 2) * pderiv 1 F - C α * F)
  C := X 2 * (X 0 + C M * X 2) * pderiv 2 F -
    (C ((m : ℂ) + β) * X 0 - C α * X 1 + C ((m : ℂ) * M) * X 2) * F
  homA := by
    have hX2 : (X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 2
    have hXM : (X 0 + C M * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ 0).add (by simpa using (isHomogeneous_C (Fin 3) M).mul hX2)
    have hFX : (pderiv 0 F).IsHomogeneous (m - 1) := by
      intro e he
      rw [coeff_pderiv] at he
      have hne : F.coeff (e + Finsupp.single 0 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
      have hw := hF hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hw ⊢
      simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Fin.reduceEq, ↓reduceIte] at hw ⊢
      omega
    have h1 : ((X 0 + C M * X 2) * pderiv 0 F).IsHomogeneous m := by
      by_cases hm : m = 0
      · subst hm
        have hpd0 : pderiv 0 F = 0 := by
          ext e; rw [coeff_pderiv]
          have h0 : F.coeff (e + Finsupp.single 0 1) = 0 := by
            by_contra hne
            have hw := hF hne
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at hw
            simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul,
              mul_one, Fin.reduceEq, ↓reduceIte] at hw
            omega
          rw [h0, zero_mul]; simp
        rw [hpd0, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      · simpa [show 1 + (m - 1) = m by omega] using hXM.mul hFX
    have h2 : (C β * F).IsHomogeneous m := by
      simpa using (isHomogeneous_C (Fin 3) β).mul hF
    simpa [add_comm] using hX2.mul (h1.add h2)
  homB := by
    have hX2 : (X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 2
    have hXM : (X 0 + C M * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ 0).add (by simpa using (isHomogeneous_C (Fin 3) M).mul hX2)
    have hFY : (pderiv 1 F).IsHomogeneous (m - 1) := by
      intro e he
      rw [coeff_pderiv] at he
      have hne : F.coeff (e + Finsupp.single 1 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
      have hw := hF hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hw ⊢
      simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Fin.reduceEq, ↓reduceIte] at hw ⊢
      omega
    have h1 : ((X 0 + C M * X 2) * pderiv 1 F).IsHomogeneous m := by
      by_cases hm : m = 0
      · subst hm
        have hpd1 : pderiv 1 F = 0 := by
          ext e; rw [coeff_pderiv]
          have h0 : F.coeff (e + Finsupp.single 1 1) = 0 := by
            by_contra hne
            have hw := hF hne
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at hw
            simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul,
              mul_one, Fin.reduceEq, ↓reduceIte] at hw
            omega
          rw [h0, zero_mul]; simp
        rw [hpd1, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      · simpa [show 1 + (m - 1) = m by omega] using hXM.mul hFY
    have h2 : (C α * F).IsHomogeneous m := by
      simpa using (isHomogeneous_C (Fin 3) α).mul hF
    simpa [add_comm] using hX2.mul (h1.sub h2)
  homC := by
    have hX2 : (X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 2
    have hXM : (X 0 + C M * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ 0).add (by simpa using (isHomogeneous_C (Fin 3) M).mul hX2)
    have hFZ : (pderiv 2 F).IsHomogeneous (m - 1) := by
      intro e he
      rw [coeff_pderiv] at he
      have hne : F.coeff (e + Finsupp.single 2 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
      have hw := hF hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hw ⊢
      simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Fin.reduceEq, ↓reduceIte] at hw ⊢
      omega
    have h1 : (X 2 * (X 0 + C M * X 2) * pderiv 2 F).IsHomogeneous (m + 1) := by
      by_cases hm : m = 0
      · subst hm
        have hpd2 : pderiv 2 F = 0 := by
          ext e; rw [coeff_pderiv]
          have h0 : F.coeff (e + Finsupp.single 2 1) = 0 := by
            by_contra hne
            have hw := hF hne
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at hw
            simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul,
              mul_one, Fin.reduceEq, ↓reduceIte] at hw
            omega
          rw [h0, zero_mul]; simp
        rw [hpd2, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      · simpa [show 1 + 1 + (m - 1) = m + 1 by omega] using (hX2.mul hXM).mul hFZ
    have hL0 : (C ((m : ℂ) + β) * (X 0 : MvPolynomial (Fin 3) ℂ)).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 3) ((m : ℂ) + β)).mul (isHomogeneous_X ℂ (0 : Fin 3))
    have hL1 : (C α * (X 1 : MvPolynomial (Fin 3) ℂ)).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 3) α).mul (isHomogeneous_X ℂ (1 : Fin 3))
    have hL2 : (C ((m : ℂ) * M) * (X 2 : MvPolynomial (Fin 3) ℂ)).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 3) ((m : ℂ) * M)).mul hX2
    have hL : (C ((m : ℂ) + β) * X 0 - C α * X 1 + C ((m : ℂ) * M) * X 2 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := (hL0.sub hL1).add hL2
    have h2 : ((C ((m : ℂ) + β) * X 0 - C α * X 1 + C ((m : ℂ) * M) * X 2) * F).IsHomogeneous (m + 1) := by
      simpa [add_comm] using MvPolynomial.IsHomogeneous.mul hL hF
    exact h1.sub h2
  euler := by
    have heuler : X 0 * pderiv 0 F + X 1 * pderiv 1 F + X 2 * pderiv 2 F =
        ((m : ℕ) : MvPolynomial (Fin 3) ℂ) * F := by
      simpa [Fin.sum_univ_three] using prop_5_1_euler_homogeneous F m hF
    have hC1 : C ((m : ℂ) + β) = ((m : ℕ) : MvPolynomial (Fin 3) ℂ) + C β := by
      rw [map_add, map_natCast]
    have hC2 : C ((m : ℂ) * M) = ((m : ℕ) : MvPolynomial (Fin 3) ℂ) * C M := by
      rw [map_mul, map_natCast]
    rw [hC1, hC2]
    linear_combination X 2 * (X 0 + C M * X 2) * heuler


/-- Homogenization `homogenizeC m` evaluated at `Z = 1` recovers the complexified affine polynomial. -/
private lemma evalZ1_homogenizeC {m : ℕ} (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] (homogenizeC m p) =
      MvPolynomial.map Complex.ofRealHom p := by
  unfold homogenizeC
  rw [map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.map_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
    Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.C_mul_monomial, mul_one]
  have he : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1) = e := by
    refine Finsupp.ext fun i ↦ ?_
    fin_cases i <;> simp
  rw [he]; rfl

/-- Two homogeneous polynomials of the same degree `D` in `ℂ[X, Y, Z]` that agree upon setting
`Z = 1` are equal. -/
private lemma eq_of_isHomogeneous_of_evalZ1_eq {D : ℕ} {P Q : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous D) (hQ : Q.IsHomogeneous D)
    (heq : MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] P =
           MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] Q) :
    P = Q := by
  have hdiff : (P - Q).IsHomogeneous D := hP.sub hQ
  have h0 : MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] (P - Q) = 0 := by
    rw [map_sub, heq, sub_self]
  suffices hPQ : P - Q = 0 from sub_eq_zero.mp hPQ
  ext e
  change (P - Q).coeff e = 0
  by_cases hdeg : Finsupp.weight (1 : Fin 3 → ℕ) e = D
  · have hc : (MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] (P - Q)).coeff
        (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = 0 := by rw [h0]; simp
    rw [← hc]
    conv_rhs => rw [(P - Q).as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single e]
    · rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro d hd hne
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have hne' : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) ≠
          Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
        intro h
        apply hne
        have hd0 : d 0 = e 0 := by
          have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simpa using this
        have hd1 : d 1 = e 1 := by
          have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) h; simpa using this
        have hd_deg : Finsupp.weight (1 : Fin 3 → ℕ) d = D := hdiff (mem_support_iff.mp hd)
        have hsum_d : d 0 + d 1 + d 2 = D := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hd_deg
          simpa using hd_deg
        have hsum_e : e 0 + e 1 + e 2 = D := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hdeg
          simpa using hdeg
        exact Finsupp.ext fun i ↦ by fin_cases i <;> simp [hd0, hd1] <;> omega
      rw [if_neg hne']
    · intro hnot
      rw [notMem_support_iff.mp hnot]; simp
  · by_contra hne; exact hdeg (hdiff hne)

/-- Partial derivatives commute with `Z = 1` specialization for `i ∈ {0, 1}`. -/
private lemma evalZ1_pderiv_castSucc (i : Fin 2) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] (pderiv i.castSucc F) =
      pderiv i (MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    fin_cases i <;> fin_cases j <;> simp

private lemma evalZ1_pderiv0 (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] (pderiv 0 F) =
      pderiv 0 (MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] F) :=
  evalZ1_pderiv_castSucc 0 F

private lemma evalZ1_pderiv1 (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] (pderiv 1 F) =
      pderiv 1 (MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1, 1] F) :=
  evalZ1_pderiv_castSucc 1 F

/-- `christopherVF f M α β` induces the projective 1-form `christopherForm (homogenizeC m f) ...`
whenever `christopherForm` is saturated. -/
theorem christopherVF_inducesSaturatedFoliation {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin 2) ℝ} (hf_deg : f.totalDegree ≤ m) (M α β : ℝ)
    (hsat : (christopherForm (homogenizeC m f) (homogenizeC_isHomogeneous hf_deg)
      (M : ℂ) (α : ℂ) (β : ℂ)).IsSaturated) :
    (christopherVF f M α β).InducesSaturatedFoliation m m
      (christopherForm (homogenizeC m f) (homogenizeC_isHomogeneous hf_deg)
        (M : ℂ) (α : ℂ) (β : ℂ)) := by
  set F : MvPolynomial (Fin 3) ℂ := homogenizeC m f
  have hF : F.IsHomogeneous m := homogenizeC_isHomogeneous hf_deg
  set ω := christopherForm F hF (M : ℂ) (α : ℂ) (β : ℂ)
  have hXM_deg : (X 0 + C M : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    le_trans (totalDegree_add _ _) (max_le (by simp) (by simp))
  have hpd_le : ∀ i : Fin 2, (pderiv i f).totalDegree ≤ m - 1 := fun i ↦ by
    rw [totalDegree]
    refine Finset.sup_le fun e he ↦ ?_
    rw [mem_support_iff, coeff_pderiv] at he
    have hne : f.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have hle := le_totalDegree (mem_support_iff.mpr hne)
    have hsum : (e + Finsupp.single i 1).sum (fun _ k ↦ k) = e.sum (fun _ k ↦ k) + 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> simp <;> omega
    omega
  have hP_le : (christopherVF f M α β).P.totalDegree ≤ m := by
    dsimp only [christopherVF]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · have h1 := totalDegree_mul (-(X 0 + C M)) (pderiv 1 f)
      rw [totalDegree_neg] at h1
      have h2 := hpd_le 1
      omega
    · have h1 := totalDegree_mul (C α) f
      rw [totalDegree_C, zero_add] at h1
      omega
  have hQ_le : (christopherVF f M α β).Q.totalDegree ≤ m := by
    dsimp only [christopherVF]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · have h1 := totalDegree_mul (X 0 + C M) (pderiv 0 f)
      have h2 := hpd_le 0
      omega
    · have h1 := totalDegree_mul (C β) f
      rw [totalDegree_C, zero_add] at h1
      omega
  have hhom_Q : homogenizeC m (christopherVF f M α β).Q =
      (X 0 + C (M : ℂ) * X 2) * pderiv 0 F + C (β : ℂ) * F := by
    have hhom_rhs : ((X 0 + C (M : ℂ) * X 2) * pderiv 0 F + C (β : ℂ) * F).IsHomogeneous m := by
      have hXM : (X 0 + C (M : ℂ) * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
        (isHomogeneous_X ℂ 0).add
          (by simpa using (isHomogeneous_C (Fin 3) (M : ℂ)).mul (isHomogeneous_X ℂ 2))
      have hFX : (pderiv 0 F).IsHomogeneous (m - 1) := by
        intro e he; rw [coeff_pderiv] at he
        have hne : F.coeff (e + Finsupp.single 0 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
        have hw := hF hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hw ⊢
        simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
          Fin.reduceEq, ↓reduceIte] at hw ⊢
        omega
      have h1 : ((X 0 + C (M : ℂ) * X 2) * pderiv 0 F).IsHomogeneous m := by
        simpa [show 1 + (m - 1) = m by omega] using hXM.mul hFX
      have h2 : (C (β : ℂ) * F).IsHomogeneous m := by
        simpa using (isHomogeneous_C (Fin 3) (β : ℂ)).mul hF
      exact h1.add h2
    refine eq_of_isHomogeneous_of_evalZ1_eq (homogenizeC_isHomogeneous hQ_le) hhom_rhs ?_
    rw [evalZ1_homogenizeC]
    simp only [christopherVF, map_add, map_mul, map_X, map_C, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mul_one, evalZ1_pderiv0 F, F, evalZ1_homogenizeC]
    have hpd0_map : pderiv 0 (MvPolynomial.map Complex.ofRealHom f) =
        MvPolynomial.map Complex.ofRealHom (pderiv 0 f) := by
      ext e; rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv]; simp
    rw [hpd0_map]
    simp [MvPolynomial.algebraMap_eq]
  have hhom_P : homogenizeC m (christopherVF f M α β).P =
      -((X 0 + C (M : ℂ) * X 2) * pderiv 1 F - C (α : ℂ) * F) := by
    have hhom_rhs : (-((X 0 + C (M : ℂ) * X 2) * pderiv 1 F - C (α : ℂ) * F)).IsHomogeneous m := by
      have hXM : (X 0 + C (M : ℂ) * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
        (isHomogeneous_X ℂ 0).add
          (by simpa using (isHomogeneous_C (Fin 3) (M : ℂ)).mul (isHomogeneous_X ℂ 2))
      have hFY : (pderiv 1 F).IsHomogeneous (m - 1) := by
        intro e he; rw [coeff_pderiv] at he
        have hne : F.coeff (e + Finsupp.single 1 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
        have hw := hF hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hw ⊢
        simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
          Fin.reduceEq, ↓reduceIte] at hw ⊢
        omega
      have h1 : ((X 0 + C (M : ℂ) * X 2) * pderiv 1 F).IsHomogeneous m := by
        simpa [show 1 + (m - 1) = m by omega] using hXM.mul hFY
      have h2 : (C (α : ℂ) * F).IsHomogeneous m := by
        simpa using (isHomogeneous_C (Fin 3) (α : ℂ)).mul hF
      exact (h1.sub h2).neg
    refine eq_of_isHomogeneous_of_evalZ1_eq (homogenizeC_isHomogeneous hP_le) hhom_rhs ?_
    rw [evalZ1_homogenizeC]
    simp only [christopherVF, map_add, map_sub, map_mul, map_neg, map_X, map_C, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mul_one, evalZ1_pderiv1 F, F, evalZ1_homogenizeC]
    have hpd1_map : pderiv 1 (MvPolynomial.map Complex.ofRealHom f) =
        MvPolynomial.map Complex.ofRealHom (pderiv 1 f) := by
      ext e; rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv]; simp
    rw [hpd1_map]
    simp [MvPolynomial.algebraMap_eq]; ring
  have hhom_0 : homogenizeC m (0 : MvPolynomial (Fin 2) ℝ) = 0 := by simp [homogenizeC]
  refine ⟨hsat, 1, one_ne_zero, by simpa using isHomogeneous_one (Fin 3) ℂ,
    (christopherVF f M α β).P, (christopherVF f M α β).Q, 0,
      hP_le, hQ_le, Or.inl rfl, by simp, by simp, ?_, ?_, ?_⟩
  · simp [ω, christopherForm, hhom_Q, hhom_0]
  · simp [ω, christopherForm, hhom_P, hhom_0]; ring
  · rw [one_mul, hhom_P, hhom_Q]
    dsimp only [ω, christopherForm]
    have heuler : X 0 * pderiv 0 F + X 1 * pderiv 1 F + X 2 * pderiv 2 F =
        ((m : ℕ) : MvPolynomial (Fin 3) ℂ) * F := by
      simpa [Fin.sum_univ_three] using prop_5_1_euler_homogeneous F m hF
    have hC1 : C ((m : ℂ) + (β : ℂ)) = ((m : ℕ) : MvPolynomial (Fin 3) ℂ) + C (β : ℂ) := by
      rw [map_add, map_natCast]
    have hC2 : C ((m : ℂ) * (M : ℂ)) = ((m : ℕ) : MvPolynomial (Fin 3) ℂ) * C (M : ℂ) := by
      rw [map_mul, map_natCast]
    rw [hC1, hC2]
    linear_combination (X 0 + C (M : ℂ) * X 2) * heuler


/-! ## 3. Non-Dicriticality Criteria via `tauRatio` and Affine Chart Linearization -/

/-- If `lam₁, lam₂ ≠ 0` satisfy `Re(lam₂ / lam₁) < 0`, then `Re(tauRatio (lam₁ + lam₂) (lam₁ * lam₂)) < 4`. -/
lemma re_tauRatio_lt_four_of_re_div_neg {lam₁ lam₂ : ℂ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (hneg : (lam₂ / lam₁).re < 0) :
    (tauRatio (lam₁ + lam₂) (lam₁ * lam₂)).re < 4 := by
  set z : ℂ := lam₂ / lam₁
  have hz_ne : z ≠ 0 := div_ne_zero hlam₂ hlam₁
  have htau : tauRatio (lam₁ + lam₂) (lam₁ * lam₂) = z + z⁻¹ + 2 := by
    unfold tauRatio
    dsimp only [z]
    field_simp [hlam₁, hlam₂]
    ring
  rw [htau]
  have hinv_re : z⁻¹.re = z.re / Complex.normSq z := Complex.inv_re z
  have hnsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
  have hinv_neg : z⁻¹.re < 0 := by rw [hinv_re]; exact div_neg_of_neg_of_pos hneg hnsq_pos
  simp only [Complex.add_re, Complex.re_ofNat]
  linarith

/-- If `det ≠ 0` and `‖tr‖ ^ 2 < 4 * ‖det‖`, then `Re(tauRatio tr det) < 4`. -/
lemma re_tauRatio_lt_four_of_norm_sq_lt {tr det : ℂ} (hdet : det ≠ 0)
    (hlt : ‖tr‖ ^ 2 < 4 * ‖det‖) :
    (tauRatio tr det).re < 4 := by
  have hdet_pos : 0 < ‖det‖ := norm_pos_iff.mpr hdet
  have h1 : (tauRatio tr det).re ≤ ‖tauRatio tr det‖ := Complex.re_le_norm _
  have h2 : ‖tauRatio tr det‖ = ‖tr‖ ^ 2 / ‖det‖ := by
    unfold tauRatio
    rw [norm_div, norm_pow]
  have h3 : ‖tr‖ ^ 2 / ‖det‖ < 4 := (div_lt_iff₀ hdet_pos).mpr hlt
  linarith

/-- Coefficient of `X i` in `mvPolyToPowerSeries P` equals `eval ![0, 0] (pderiv i P)`. -/
lemma coeff_single_mvPolyToPowerSeries (P : MvPolynomial (Fin 2) ℂ) (i : Fin 2) :
    MvPowerSeries.coeff (Finsupp.single i 1) (mvPolyToPowerSeries P) =
      MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv i P) := by
  change P.coeff (Finsupp.single i 1) = MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv i P)
  have h0 : (![0, 0] : Fin 2 → ℂ) = 0 := by ext j; fin_cases j <;> rfl
  rw [h0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv,
    zero_add]
  simp

/-- Constant coefficient of `mvPolyToPowerSeries P` equals `eval ![0, 0] P`. -/
lemma constantCoeff_mvPolyToPowerSeries (P : MvPolynomial (Fin 2) ℂ) :
    MvPowerSeries.constantCoeff (mvPolyToPowerSeries P) = MvPolynomial.eval ![0, 0] P := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
  change P.coeff 0 = MvPolynomial.eval ![0, 0] P
  have h0 : (![0, 0] : Fin 2 → ℂ) = 0 := by ext j; fin_cases j <;> rfl
  rw [h0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

/-- Translation algebra endomorphism `(x, y) ↦ (x + x₀, y + y₀)` on `ℂ[x, y]`. -/
noncomputable def translate2 (x₀ y₀ : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![X 0 + C x₀, X 1 + C y₀]

lemma eval_translate2 (x₀ y₀ : ℂ) (u : Fin 2 → ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval u (translate2 x₀ y₀ P) = MvPolynomial.eval ![u 0 + x₀, u 1 + y₀] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translate2]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; fin_cases i <;> simp [translate2]

lemma eval_zero_translate2 (x₀ y₀ : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![0, 0] (translate2 x₀ y₀ P) = MvPolynomial.eval ![x₀, y₀] P := by
  rw [eval_translate2]; simp

lemma pderiv_translate2 (x₀ y₀ : ℂ) (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv i (translate2 x₀ y₀ P) = translate2 x₀ y₀ (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translate2]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, hp]
    fin_cases i <;> fin_cases j <;> simp [translate2]

/-- Affine chart matrix `M(x₀, y₀) = ![![1, 0, x₀], ![0, 1, y₀], ![0, 0, 1]]` at `![x₀, y₀, 1]`. -/
def affineChartMat (x₀ y₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![1, 0, x₀], ![0, 1, y₀], ![0, 0, 1]]

lemma affineChartMat_det (x₀ y₀ : ℂ) : IsUnit (affineChartMat x₀ y₀).det := by
  rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp [affineChartMat]

lemma affineChartMat_col2 (x₀ y₀ : ℂ) :
    ∀ i : Fin 3, affineChartMat x₀ y₀ i 2 = (![x₀, y₀, 1] : Fin 3 → ℂ) i := by
  intro i; fin_cases i <;> simp [affineChartMat]

lemma chartLinearSubst_affineChartMat (x₀ y₀ : ℂ) (G : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.aeval (chartLinearSubst (affineChartMat x₀ y₀)) G =
      translate2 x₀ y₀ (MvPolynomial.aeval ![X 0, X 1, 1] G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [translate2]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [chartLinearSubst, affineChartMat, translate2]

/-- In the standard affine chart `Z = 1` centered at `(x₀, y₀)`, `chartA` and `chartB` of
`christopherForm F hF M α β` are the translations of `Q_C = (x + M) f_x + β f` and
`-P_C = (x + M) f_y - α f` respectively. -/
lemma christopherForm_chartA_affine {m : ℕ} (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous m)
    (M α β x₀ y₀ : ℂ) :
    let fC : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval ![X 0, X 1, 1] F
    (christopherForm F hF M α β).chartA (affineChartMat x₀ y₀) =
      mvPolyToPowerSeries (translate2 x₀ y₀
        ((X 0 + C M) * pderiv 0 fC + C β * fC)) := by
  intro fC
  unfold HomogOneForm.chartA
  congr 1
  have h00 : affineChartMat x₀ y₀ 0 0 = 1 := rfl
  have h10 : affineChartMat x₀ y₀ 1 0 = 0 := rfl
  have h20 : affineChartMat x₀ y₀ 2 0 = 0 := rfl
  rw [h00, h10, h20]
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero]
  rw [chartLinearSubst_affineChartMat]
  congr 1
  simp only [christopherForm, map_add, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, mul_one,
    evalZ1_pderiv0 F, MvPolynomial.algebraMap_eq]
  rfl

lemma christopherForm_chartB_affine {m : ℕ} (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous m)
    (M α β x₀ y₀ : ℂ) :
    let fC : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval ![X 0, X 1, 1] F
    (christopherForm F hF M α β).chartB (affineChartMat x₀ y₀) =
      mvPolyToPowerSeries (translate2 x₀ y₀
        ((X 0 + C M) * pderiv 1 fC - C α * fC)) := by
  intro fC
  unfold HomogOneForm.chartB
  congr 1
  have h01 : affineChartMat x₀ y₀ 0 1 = 0 := rfl
  have h11 : affineChartMat x₀ y₀ 1 1 = 1 := rfl
  have h21 : affineChartMat x₀ y₀ 2 1 = 0 := rfl
  rw [h01, h11, h21]
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add]
  rw [chartLinearSubst_affineChartMat]
  congr 1
  simp only [christopherForm, map_sub, map_add, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, mul_one,
    evalZ1_pderiv1 F, MvPolynomial.algebraMap_eq]
  rfl

/-- **Type 2 Non-Dicriticality (`Z = 1`, `f = 0`, `x = -M`)**:
At any point `p = ![-M, y₀, 1]` where `f(-M, y₀) = 0`, `f_y(-M, y₀) ≠ 0`, `β > 0`, and
`|α| * ‖f_x(-M, y₀) / f_y(-M, y₀)‖ < β`, `christopherForm` is non-dicritical at `p`. -/
theorem christopherForm_nonDicritical_Z1_f0 {m : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous m) (M α β : ℝ) (hβ : 0 < β) (y₀ : ℂ)
    (hf0 : MvPolynomial.eval ![-(M : ℂ), y₀] (MvPolynomial.aeval ![X 0, X 1, 1] F) = 0)
    (hfy : MvPolynomial.eval ![-(M : ℂ), y₀]
      (pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F)) ≠ 0)
    (hα_small : |α| * ‖MvPolynomial.eval ![-(M : ℂ), y₀]
        (pderiv 0 (MvPolynomial.aeval ![X 0, X 1, 1] F)) /
      MvPolynomial.eval ![-(M : ℂ), y₀]
        (pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F))‖ < β) :
    (christopherForm F hF (M : ℂ) (α : ℂ) (β : ℂ)).IsNonDicriticalAt ![-(M : ℂ), y₀, 1] := by
  set fC : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval ![X 0, X 1, 1] F
  set fx0 : ℂ := MvPolynomial.eval ![-(M : ℂ), y₀] (pderiv 0 fC)
  set fy0 : ℂ := MvPolynomial.eval ![-(M : ℂ), y₀] (pderiv 1 fC)
  refine ⟨affineChartMat (-(M : ℂ)) y₀, affineChartMat_det _ _, affineChartMat_col2 _ _, ?_⟩
  rw [christopherForm_chartA_affine, christopherForm_chartB_affine]
  set PA : MvPolynomial (Fin 2) ℂ := (X 0 + C (M : ℂ)) * pderiv 0 fC + C (β : ℂ) * fC
  set PB : MvPolynomial (Fin 2) ℂ := (X 0 + C (M : ℂ)) * pderiv 1 fC - C (α : ℂ) * fC
  have hA0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries (translate2 (-(M : ℂ)) y₀ PA)) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries, eval_zero_translate2]
    simp [PA, hf0]
  have hB0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries (translate2 (-(M : ℂ)) y₀ PB)) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries, eval_zero_translate2]
    simp [PB, hf0]
  have hAx : MvPowerSeries.coeff (Finsupp.single 0 1)
      (mvPolyToPowerSeries (translate2 (-(M : ℂ)) y₀ PA)) = (1 + (β : ℂ)) * fx0 := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
    simp only [PA, map_add, Derivation.leibniz, pderiv_C_mul, pderiv_C, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne, map_one, map_zero, ↓reduceIte,
      smul_eq_mul, map_mul, eval_add, eval_X, eval_C, Matrix.cons_val_zero, neg_add_cancel,
      zero_mul, mul_zero, zero_add, add_zero, one_mul]
    dsimp only [fx0]; ring
  have hAy : MvPowerSeries.coeff (Finsupp.single 1 1)
      (mvPolyToPowerSeries (translate2 (-(M : ℂ)) y₀ PA)) = (β : ℂ) * fy0 := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
    simp only [PA, map_add, Derivation.leibniz, pderiv_C, pderiv_X,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, map_mul, eval_X, eval_C,
      Matrix.cons_val_zero, neg_add_cancel, zero_mul, mul_zero, zero_add, add_zero]
    rfl
  have hBx : MvPowerSeries.coeff (Finsupp.single 0 1)
      (mvPolyToPowerSeries (translate2 (-(M : ℂ)) y₀ PB)) = fy0 - (α : ℂ) * fx0 := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
    simp only [PB, map_sub, map_add, Derivation.leibniz, pderiv_C_mul, pderiv_C, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne, map_one, map_zero, ↓reduceIte,
      smul_eq_mul, map_mul, eval_sub, eval_add, eval_X, eval_C, Matrix.cons_val_zero,
      neg_add_cancel, zero_mul, mul_zero, zero_add, add_zero, one_mul]
    dsimp only [fx0, fy0]; ring
  have hBy : MvPowerSeries.coeff (Finsupp.single 1 1)
      (mvPolyToPowerSeries (translate2 (-(M : ℂ)) y₀ PB)) = -(α : ℂ) * fy0 := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
    simp only [PB, map_sub, map_add, Derivation.leibniz, pderiv_C_mul, pderiv_C, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_one, map_zero, Fin.reduceEq,
      ↓reduceIte, smul_eq_mul, map_mul, eval_sub, eval_add, eval_X, eval_C, Matrix.cons_val_zero,
      neg_add_cancel, zero_mul, mul_zero, zero_add, add_zero]
    dsimp only [fy0]; ring
  -- Eigenvalues of `(-B, A)` are `lam₁ = -fy0`, `lam₂ = (α : ℂ) * fx0 + (β : ℂ) * fy0`.
  set lam₁ : ℂ := -fy0
  set lam₂ : ℂ := (α : ℂ) * fx0 + (β : ℂ) * fy0
  have hlam₁_ne : lam₁ ≠ 0 := neg_ne_zero.mpr hfy
  have hdiv_re : (lam₂ / lam₁).re < 0 := by
    have hdiv_eq : lam₂ / lam₁ = -((β : ℂ) + (α : ℂ) * (fx0 / fy0)) := by
      dsimp only [lam₁, lam₂]
      field_simp [hfy]
      ring
    rw [hdiv_eq]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    have hre_le : ((α : ℂ) * (fx0 / fy0)).re ≤ |α| * ‖fx0 / fy0‖ := by
      calc ((α : ℂ) * (fx0 / fy0)).re
          ≤ ‖(α : ℂ) * (fx0 / fy0)‖ := Complex.re_le_norm _
        _ = ‖(α : ℂ)‖ * ‖fx0 / fy0‖ := norm_mul _ _
        _ = |α| * ‖fx0 / fy0‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hre_ge : -(|α| * ‖fx0 / fy0‖) ≤ ((α : ℂ) * (fx0 / fy0)).re := by
      have h1 := Complex.neg_re ((α : ℂ) * (fx0 / fy0))
      have h2 : (-((α : ℂ) * (fx0 / fy0))).re ≤ ‖-((α : ℂ) * (fx0 / fy0))‖ := Complex.re_le_norm _
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
      linarith
    linarith
  have hlam₂_ne : lam₂ ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hdiv_re
    simp at hdiv_re
  have htr_eq : -(fy0 - (α : ℂ) * fx0) + (β : ℂ) * fy0 = lam₁ + lam₂ := by
    dsimp only [lam₁, lam₂]; ring
  have hdet_eq : -(fy0 - (α : ℂ) * fx0) * ((β : ℂ) * fy0) -
      (-(-(α : ℂ) * fy0)) * ((1 + (β : ℂ)) * fx0) = lam₁ * lam₂ := by
    dsimp only [lam₁, lam₂]; ring
  apply lemma_2_1_nondicritical_germ _ _ hA0 hB0
  · dsimp only; rw [hAx, hAy, hBx, hBy, hdet_eq]
    exact mul_ne_zero hlam₁_ne hlam₂_ne
  · dsimp only; rw [hAx, hAy, hBx, hBy, htr_eq, hdet_eq]
    intro ⟨_, hre⟩
    exact not_lt_of_ge hre (re_tauRatio_lt_four_of_re_div_neg hlam₁_ne hlam₂_ne hdiv_re)

/-- **Type 1 Non-Dicriticality (`Z = 1`, `f ≠ 0`)**:
At any affine singularity `p = ![x₀, y₀, 1]` with `x₀ + M ≠ 0`, the trace of the linearization
of `christopherForm` is `tr = -α * f(x₀, y₀) / (x₀ + M)`. Hence whenever `det ≠ 0` and
`‖tr‖ ^ 2 < 4 * ‖det‖`, `christopherForm` is non-dicritical at `p`. -/
theorem christopherForm_nonDicritical_Z1_fne0 {m : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous m) (M α β x₀ y₀ : ℂ)
    (hA_zero : MvPolynomial.eval ![x₀, y₀]
      ((X 0 + C M) * pderiv 0 (MvPolynomial.aeval ![X 0, X 1, 1] F) +
        C β * MvPolynomial.aeval ![X 0, X 1, 1] F) = 0)
    (hB_zero : MvPolynomial.eval ![x₀, y₀]
      ((X 0 + C M) * pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F) -
        C α * MvPolynomial.aeval ![X 0, X 1, 1] F) = 0)
    (hxM : x₀ + M ≠ 0)
    (hdet_ne :
      let fC : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval ![X 0, X 1, 1] F;
      let PA : MvPolynomial (Fin 2) ℂ := (X 0 + C M) * pderiv 0 fC + C β * fC;
      let PB : MvPolynomial (Fin 2) ℂ := (X 0 + C M) * pderiv 1 fC - C α * fC;
      -(MvPolynomial.eval ![x₀, y₀] (pderiv 0 PB)) * (MvPolynomial.eval ![x₀, y₀] (pderiv 1 PA)) -
        (-(MvPolynomial.eval ![x₀, y₀] (pderiv 1 PB))) *
          (MvPolynomial.eval ![x₀, y₀] (pderiv 0 PA)) ≠ 0)
    (htau_lt :
      let fC : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval ![X 0, X 1, 1] F;
      let PA : MvPolynomial (Fin 2) ℂ := (X 0 + C M) * pderiv 0 fC + C β * fC;
      let PB : MvPolynomial (Fin 2) ℂ := (X 0 + C M) * pderiv 1 fC - C α * fC;
      ‖-α * MvPolynomial.eval ![x₀, y₀] fC / (x₀ + M)‖ ^ 2 <
        4 * ‖-(MvPolynomial.eval ![x₀, y₀] (pderiv 0 PB)) *
            (MvPolynomial.eval ![x₀, y₀] (pderiv 1 PA)) -
          (-(MvPolynomial.eval ![x₀, y₀] (pderiv 1 PB))) *
            (MvPolynomial.eval ![x₀, y₀] (pderiv 0 PA))‖) :
    (christopherForm F hF M α β).IsNonDicriticalAt ![x₀, y₀, 1] := by
  set fC : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval ![X 0, X 1, 1] F
  set PA : MvPolynomial (Fin 2) ℂ := (X 0 + C M) * pderiv 0 fC + C β * fC
  set PB : MvPolynomial (Fin 2) ℂ := (X 0 + C M) * pderiv 1 fC - C α * fC
  refine ⟨affineChartMat x₀ y₀, affineChartMat_det _ _, affineChartMat_col2 _ _, ?_⟩
  rw [christopherForm_chartA_affine, christopherForm_chartB_affine]
  have hA0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries (translate2 x₀ y₀ PA)) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries, eval_zero_translate2]; exact hA_zero
  have hB0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries (translate2 x₀ y₀ PB)) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries, eval_zero_translate2]; exact hB_zero
  have hAx : MvPowerSeries.coeff (Finsupp.single 0 1)
      (mvPolyToPowerSeries (translate2 x₀ y₀ PA)) = MvPolynomial.eval ![x₀, y₀] (pderiv 0 PA) := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
  have hAy : MvPowerSeries.coeff (Finsupp.single 1 1)
      (mvPolyToPowerSeries (translate2 x₀ y₀ PA)) = MvPolynomial.eval ![x₀, y₀] (pderiv 1 PA) := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
  have hBx : MvPowerSeries.coeff (Finsupp.single 0 1)
      (mvPolyToPowerSeries (translate2 x₀ y₀ PB)) = MvPolynomial.eval ![x₀, y₀] (pderiv 0 PB) := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
  have hBy : MvPowerSeries.coeff (Finsupp.single 1 1)
      (mvPolyToPowerSeries (translate2 x₀ y₀ PB)) = MvPolynomial.eval ![x₀, y₀] (pderiv 1 PB) := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
  -- Exact trace identity: `-PB_x + PA_y = -α * f(x₀, y₀) / (x₀ + M)`.
  have htr_id : -(MvPolynomial.eval ![x₀, y₀] (pderiv 0 PB)) +
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 PA) =
      -α * MvPolynomial.eval ![x₀, y₀] fC / (x₀ + M) := by
    have hcomm : pderiv 0 (pderiv 1 fC) = pderiv 1 (pderiv 0 fC) := pderiv_comm 0 1 fC
    have hPBx : MvPolynomial.eval ![x₀, y₀] (pderiv 0 PB) =
        MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) +
        (x₀ + M) * MvPolynomial.eval ![x₀, y₀] (pderiv 0 (pderiv 1 fC)) -
        α * MvPolynomial.eval ![x₀, y₀] (pderiv 0 fC) := by
      simp only [PB, map_sub, map_add, Derivation.leibniz, pderiv_C_mul, pderiv_C, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne, map_one, map_zero, ↓reduceIte,
        smul_eq_mul, map_mul, eval_sub, eval_add, eval_X, eval_C, Matrix.cons_val_zero,
        one_mul, add_zero]
      ring
    have hPAy : MvPolynomial.eval ![x₀, y₀] (pderiv 1 PA) =
        (x₀ + M) * MvPolynomial.eval ![x₀, y₀] (pderiv 1 (pderiv 0 fC)) +
        β * MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) := by
      simp only [PA, map_add, Derivation.leibniz, pderiv_C_mul, pderiv_C, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_one, map_zero, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul, map_mul, eval_add, eval_X, eval_C, Matrix.cons_val_zero,
        zero_mul, zero_add, add_zero]
      ring
    have hfx_eq : (x₀ + M) * MvPolynomial.eval ![x₀, y₀] (pderiv 0 fC) =
        -β * MvPolynomial.eval ![x₀, y₀] fC := by
      have hA' : MvPolynomial.eval ![x₀, y₀] ((X 0 + C M) * pderiv 0 fC + C β * fC) = 0 := hA_zero
      simp only [map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero] at hA'
      linear_combination hA'
    have hfy_eq : (x₀ + M) * MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) =
        α * MvPolynomial.eval ![x₀, y₀] fC := by
      have hB' : MvPolynomial.eval ![x₀, y₀] ((X 0 + C M) * pderiv 1 fC - C α * fC) = 0 := hB_zero
      simp only [map_sub, map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero] at hB'
      linear_combination hB'
    rw [hPBx, hPAy, hcomm]
    rw [eq_div_iff hxM]
    linear_combination α * hfx_eq + (β - 1) * hfy_eq
  apply lemma_2_1_nondicritical_germ _ _ hA0 hB0
  · dsimp only; rw [hAx, hAy, hBx, hBy]; exact hdet_ne
  · dsimp only; rw [hAx, hAy, hBx, hBy, htr_id]
    intro ⟨_, hre⟩
    exact not_lt_of_ge hre (re_tauRatio_lt_four_of_norm_sq_lt hdet_ne htau_lt)


/-! ## 4. Chart at Infinity (`Z = 0`) Linearization -/

/-- Chart matrix `M_∞(u₀) = ![![1, 0, u₀], ![0, 0, 1], ![0, 1, 0]]` centered at `![u₀, 1, 0]`. -/
def infChartMat (u₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![1, 0, u₀], ![0, 0, 1], ![0, 1, 0]]

lemma infChartMat_det (u₀ : ℂ) : IsUnit (infChartMat u₀).det := by
  rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp [infChartMat]

lemma infChartMat_col2 (u₀ : ℂ) :
    ∀ i : Fin 3, infChartMat u₀ i 2 = (![u₀, 1, 0] : Fin 3 → ℂ) i := by
  intro i; fin_cases i <;> simp [infChartMat]

lemma eval_chartLinearSubst_infChartMat (u₀ : ℂ) (v : Fin 2 → ℂ) (G : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) G) =
      MvPolynomial.eval ![v 0 + u₀, 1, v 1] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [chartLinearSubst, infChartMat]

lemma pderiv0_chartLinearSubst_infChartMat (u₀ : ℂ) (G : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.pderiv 0 (MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) G) =
      MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) (MvPolynomial.pderiv 0 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, hp]
    fin_cases i <;> simp [chartLinearSubst, infChartMat]

lemma eval_zero_pderiv0_chartLinearSubst_infChartMat (u₀ : ℂ) (G : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval ![0, 0]
      (MvPolynomial.pderiv 0 (MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) G)) =
      MvPolynomial.eval ![u₀, 1, 0] (MvPolynomial.pderiv 0 G) := by
  rw [pderiv0_chartLinearSubst_infChartMat, eval_chartLinearSubst_infChartMat]
  simp

/-- If `lam₁, lam₂ ≠ 0` have non-real ratio `r = lam₁ / lam₂` (`r.im ≠ 0`) with `‖r‖ ≠ 1`, then
`(tauRatio (lam₁ + lam₂) (lam₁ * lam₂)).im ≠ 0`. -/
lemma im_tauRatio_ne_zero_of_im_div_ne_zero {lam₁ lam₂ : ℂ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (him : (lam₁ / lam₂).im ≠ 0) (hnorm : ‖lam₁ / lam₂‖ ≠ 1) :
    (tauRatio (lam₁ + lam₂) (lam₁ * lam₂)).im ≠ 0 := by
  set r : ℂ := lam₁ / lam₂
  have hr_ne : r ≠ 0 := div_ne_zero hlam₁ hlam₂
  have htau : tauRatio (lam₁ + lam₂) (lam₁ * lam₂) = r + r⁻¹ + 2 := by
    unfold tauRatio; dsimp only [r]; field_simp [hlam₁, hlam₂]; ring
  rw [htau]
  have hinv_im : r⁻¹.im = -r.im / Complex.normSq r := Complex.inv_im r
  simp only [Complex.add_im, Complex.im_ofNat, add_zero, hinv_im]
  have hnsq_pos : 0 < Complex.normSq r := Complex.normSq_pos.mpr hr_ne
  have hnsq_ne1 : Complex.normSq r ≠ 1 := by
    intro h1
    apply hnorm
    rw [Complex.norm_def, h1, Real.sqrt_one]
  intro h0
  have hmul : r.im * (Complex.normSq r - 1) = 0 := by
    have h1 := congr_arg (· * Complex.normSq r) h0
    field_simp [ne_of_gt hnsq_pos] at h1
    linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact him h1
  · exact hnsq_ne1 (sub_eq_zero.mp h2)

/-- **Type 3a (Non-Real Roots at Infinity `Z = 0`)**:
At `p = ![u₀, 1, 0]` with `F(u₀, 1, 0) = 0`, `F_X(u₀, 1, 0) ≠ 0`, `u₀ ≠ 0`, if the eigenvalue ratio
`r = ((m : ℂ) + β) - α / u₀` satisfies `r ≠ 0`, `r.im ≠ 0`, and `‖r‖ ≠ 1`, then
`christopherForm` is non-dicritical at `p`. -/
theorem christopherForm_nonDicritical_Z0_nonreal {m : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous m) (M α β u₀ : ℂ)
    (hF0 : MvPolynomial.eval ![u₀, 1, 0] F = 0)
    (hFX : MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 F) ≠ 0)
    (hu₀ : u₀ ≠ 0)
    (hr_ne : ((m : ℂ) + β) - α / u₀ ≠ 0)
    (hr_im : (((m : ℂ) + β) - α / u₀).im ≠ 0)
    (hr_norm : ‖((m : ℂ) + β) - α / u₀‖ ≠ 1) :
    (christopherForm F hF M α β).IsNonDicriticalAt ![u₀, 1, 0] := by
  refine ⟨infChartMat u₀, infChartMat_det u₀, infChartMat_col2 u₀, ?_⟩
  set PA : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) (christopherForm F hF M α β).A
  set PB : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) (christopherForm F hF M α β).C
  have hchA : (christopherForm F hF M α β).chartA (infChartMat u₀) = mvPolyToPowerSeries PA := by
    unfold HomogOneForm.chartA; congr 1
    simp only [PA, infChartMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, map_one, map_zero, one_mul, zero_mul, add_zero]
  have hchB : (christopherForm F hF M α β).chartB (infChartMat u₀) = mvPolyToPowerSeries PB := by
    unfold HomogOneForm.chartB; congr 1
    simp only [PB, infChartMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, map_one, map_zero, one_mul, zero_mul, add_zero, zero_add]
  rw [hchA, hchB]
  have hA0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries PA) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries]
    dsimp only [PA]
    rw [eval_chartLinearSubst_infChartMat]
    simp [christopherForm]
  have hB0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries PB) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries]
    dsimp only [PB]
    rw [eval_chartLinearSubst_infChartMat]
    simp [christopherForm, hF0]
  set FX0 : ℂ := MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 F)
  set lam₁ : ℂ := (((m : ℂ) + β) * u₀ - α) * FX0
  set lam₂ : ℂ := u₀ * FX0
  have hAx : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries PA) = 0 := by
    rw [coeff_single_mvPolyToPowerSeries, eval_zero_pderiv0_chartLinearSubst_infChartMat]
    simp [christopherForm, Derivation.leibniz]
  have hAy : MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries PA) = lam₂ := by
    rw [coeff_single_mvPolyToPowerSeries]
    have hPA_eq : PA = X 1 * MvPolynomial.aeval (chartLinearSubst (infChartMat u₀))
        ((X 0 + C M * X 2) * pderiv 0 F + C β * F) := by
      simp only [PA, christopherForm, map_mul, aeval_X, chartLinearSubst, infChartMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
    rw [hPA_eq, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul,
      zero_add, eval_one, mul_one, eval_chartLinearSubst_infChartMat]
    simp [hF0, lam₂, FX0]
  have hBx : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries PB) = -lam₁ := by
    rw [coeff_single_mvPolyToPowerSeries, eval_zero_pderiv0_chartLinearSubst_infChartMat]
    simp only [christopherForm, map_sub, Derivation.leibniz, pderiv_X, pderiv_C,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      map_one, map_zero, pderiv_C_mul, smul_eq_mul, map_add, map_mul, eval_sub, eval_add,
      eval_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero, hF0]
    dsimp only [lam₁, FX0]; ring
  have hlam₂_ne : lam₂ ≠ 0 := mul_ne_zero hu₀ hFX
  have hdiv : lam₁ / lam₂ = ((m : ℂ) + β) - α / u₀ := by
    dsimp only [lam₁, lam₂]
    field_simp [hu₀, hFX]
  have hlam₁_ne : lam₁ ≠ 0 := by
    intro h0; rw [h0, zero_div] at hdiv; exact hr_ne hdiv.symm
  apply lemma_2_1_nondicritical_germ _ _ hA0 hB0
  · dsimp only; rw [hAx, hAy, hBx]
    simpa [neg_neg, mul_zero, sub_zero] using mul_ne_zero hlam₁_ne hlam₂_ne
  · dsimp only; rw [hAx, hAy, hBx]
    intro ⟨him, _⟩
    have hsim : - -lam₁ * lam₂ - -MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries PB) * 0 =
        lam₁ * lam₂ := by ring
    have hsim2 : - -lam₁ + lam₂ = lam₁ + lam₂ := by ring
    rw [hsim, hsim2] at him
    exact im_tauRatio_ne_zero_of_im_div_ne_zero hlam₁_ne hlam₂_ne
      (hdiv.symm ▸ hr_im) (hdiv.symm ▸ hr_norm) him

private lemma euler_identity_fin3 {m : ℕ} {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous m) :
    X 0 * pderiv 0 F + X 1 * pderiv 1 F + X 2 * pderiv 2 F = C (m : ℂ) * F := by
  have h := prop_5_1_euler_homogeneous F m hF
  rw [Fin.sum_univ_three] at h
  rw [map_natCast]
  exact h

/-- **Type 3b Non-Dicriticality (`Z = 0, F(u_*, 1, 0) ≠ 0, u_* = α / (m + β)`)**:
When `β < 0 < m + β` and `|α|` is small enough that `Re((β + u_* F_X / F) / (m + β)) < 0`,
the unique non-curve singularity `![u_*, 1, 0]` at infinity is a hyperbolic saddle with negative
eigenvalue ratio, hence non-dicritical via `lemma_2_1_nondicritical_germ`. -/
theorem christopherForm_nonDicritical_Z0_ustar {m : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous m) (M : ℂ) (α β : ℝ)
    (hmb_pos : 0 < (m : ℝ) + β)
    (hβ_neg : β < 0)
    (hF0 : MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F ≠ 0)
    (hα_small : |α| * ‖MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (pderiv 0 F) /
      MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F‖ < (-β) * ((m : ℝ) + β)) :
    (christopherForm F hF M (α : ℂ) (β : ℂ)).IsNonDicriticalAt
      ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] := by
  have hmb_ne : ((m : ℂ) + (β : ℂ)) ≠ 0 := by
    have : ((m : ℝ) + β : ℝ) ≠ 0 := ne_of_gt hmb_pos
    exact_mod_cast this
  set u₀ : ℂ := (α : ℂ) / ((m : ℂ) + (β : ℂ))
  have hu₀_rel : ((m : ℂ) + (β : ℂ)) * u₀ = (α : ℂ) := mul_div_cancel₀ (α : ℂ) hmb_ne
  refine ⟨infChartMat u₀, infChartMat_det u₀, infChartMat_col2 u₀, ?_⟩
  set PA : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) (christopherForm F hF M (α : ℂ) (β : ℂ)).A
  set PB : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) (christopherForm F hF M (α : ℂ) (β : ℂ)).C
  have hchA : (christopherForm F hF M (α : ℂ) (β : ℂ)).chartA (infChartMat u₀) =
      mvPolyToPowerSeries PA := by
    unfold HomogOneForm.chartA; congr 1
    simp only [PA, infChartMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, map_one, map_zero, one_mul, zero_mul, add_zero]
  have hchB : (christopherForm F hF M (α : ℂ) (β : ℂ)).chartB (infChartMat u₀) =
      mvPolyToPowerSeries PB := by
    unfold HomogOneForm.chartB; congr 1
    simp only [PB, infChartMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, map_one, map_zero, one_mul, zero_mul, add_zero, zero_add]
  rw [hchA, hchB]
  -- Euler identity for `F`: `X 0 * F_X + X 1 * F_Y + X 2 * F_Z = m * F`.
  have heul : X 0 * pderiv 0 F + X 1 * pderiv 1 F + X 2 * pderiv 2 F = C (m : ℂ) * F :=
    euler_identity_fin3 hF
  set F0 : ℂ := MvPolynomial.eval ![u₀, 1, 0] F
  set FX0 : ℂ := MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 F)
  have heul0 : u₀ * FX0 + MvPolynomial.eval ![u₀, 1, 0] (pderiv 1 F) = (m : ℂ) * F0 := by
    have h := congr_arg (MvPolynomial.eval ![u₀, 1, 0]) heul
    simp only [map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero, one_mul] at h
    exact h
  have heul_dx0 : FX0 + u₀ * MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 0 F)) +
      MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 1 F)) = (m : ℂ) * FX0 := by
    have h := congr_arg (fun P ↦ MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 P)) heul
    simp only [map_add, Derivation.leibniz, pderiv_X, pderiv_C,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      map_one, map_zero, pderiv_C_mul, smul_eq_mul, map_mul, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] at h
    dsimp only [FX0]
    linear_combination h
  have hA0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries PA) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries]
    dsimp only [PA]
    rw [eval_chartLinearSubst_infChartMat]
    simp [christopherForm]
  have hB0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries PB) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries]
    dsimp only [PB]
    rw [eval_chartLinearSubst_infChartMat]
    simp only [christopherForm, map_sub, map_add, map_mul, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, mul_zero, one_mul, add_zero, zero_add]
    change 0 - (((m : ℂ) + (β : ℂ)) * u₀ - (α : ℂ) * 1) * F0 = 0
    linear_combination -F0 * hu₀_rel
  set lam₁ : ℂ := ((m : ℂ) + (β : ℂ)) * F0
  set lam₂ : ℂ := u₀ * FX0 + (β : ℂ) * F0
  have hAx : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries PA) = 0 := by
    rw [coeff_single_mvPolyToPowerSeries, eval_zero_pderiv0_chartLinearSubst_infChartMat]
    simp [christopherForm, Derivation.leibniz]
  have hAy : MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries PA) = lam₂ := by
    rw [coeff_single_mvPolyToPowerSeries]
    have hPA_eq : PA = X 1 * MvPolynomial.aeval (chartLinearSubst (infChartMat u₀))
        ((X 0 + C M * X 2) * pderiv 0 F + C (β : ℂ) * F) := by
      simp only [PA, christopherForm, map_mul, aeval_X, chartLinearSubst, infChartMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
    rw [hPA_eq, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul,
      zero_add, eval_one, mul_one, eval_chartLinearSubst_infChartMat]
    simp [lam₂, FX0, F0]
  have hBx : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries PB) = -lam₁ := by
    rw [coeff_single_mvPolyToPowerSeries, eval_zero_pderiv0_chartLinearSubst_infChartMat]
    simp only [christopherForm, map_sub, map_add, map_neg, Derivation.leibniz, pderiv_X, pderiv_C,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      map_one, map_zero, pderiv_C_mul, smul_eq_mul, map_mul, eval_sub, eval_add, eval_mul,
      eval_neg, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
    dsimp only [lam₁, F0, FX0]
    linear_combination -FX0 * hu₀_rel
  have hlam₁_ne : lam₁ ≠ 0 := mul_ne_zero hmb_ne hF0
  have hdiv : lam₂ / lam₁ = ((β : ℂ) + u₀ * (FX0 / F0)) / ((m : ℂ) + (β : ℂ)) := by
    dsimp only [lam₁, lam₂]
    field_simp [hmb_ne, hF0]; ring
  have hre_neg : (lam₂ / lam₁).re < 0 := by
    rw [hdiv]
    have hmb_re : ((m : ℂ) + (β : ℂ)) = (((m : ℝ) + β : ℝ) : ℂ) := by push_cast; rfl
    rw [hmb_re, Complex.div_ofReal_re]
    apply div_neg_of_neg_of_pos _ hmb_pos
    rw [Complex.add_re, Complex.ofReal_re]
    have hre_le : (u₀ * (FX0 / F0)).re ≤ ‖u₀ * (FX0 / F0)‖ := Complex.re_le_norm _
    have hnorm_u : ‖u₀‖ = |α| / ((m : ℝ) + β) := by
      dsimp only [u₀]
      rw [norm_div, hmb_re, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hmb_pos]
    have hnorm_prod : ‖u₀ * (FX0 / F0)‖ = |α| * ‖FX0 / F0‖ / ((m : ℝ) + β) := by
      rw [norm_mul, hnorm_u, div_mul_eq_mul_div]
    have hlt : |α| * ‖FX0 / F0‖ / ((m : ℝ) + β) < -β :=
      (div_lt_iff₀ hmb_pos).mpr hα_small
    linarith
  have hlam₂_ne : lam₂ ≠ 0 := by
    intro h0; rw [h0, zero_div, Complex.zero_re] at hre_neg; exact lt_irrefl 0 hre_neg
  apply lemma_2_1_nondicritical_germ _ _ hA0 hB0
  · dsimp only; rw [hAx, hAy, hBx]
    simpa [neg_neg, mul_zero, sub_zero] using mul_ne_zero hlam₁_ne hlam₂_ne
  · dsimp only; rw [hAx, hAy, hBx]
    intro ⟨_, hre⟩
    have hsim : - -lam₁ * lam₂ - -MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries PB) * 0 =
        lam₁ * lam₂ := by ring
    have hsim2 : - -lam₁ + lam₂ = lam₁ + lam₂ := by ring
    rw [hsim, hsim2] at hre
    have hlt4 := re_tauRatio_lt_four_of_re_div_neg hlam₁_ne hlam₂_ne hre_neg
    linarith


/-! ## 5. Scale Invariance, Non-Resonant Types 2 & 3a, and Global Non-Dicriticality -/

lemma eval_smul_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (c : ℂ) (p : Fin 3 → ℂ) :
    MvPolynomial.eval (c • p) P = c ^ d * MvPolynomial.eval p P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : e 0 + e 1 + e 2 = d := by
    have h := hP (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at h
    simpa using h
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← hdeg, pow_add, pow_add]; ring

lemma isNonDicriticalAt_smul {m : ℕ} (ω : HomogOneForm m) {c : ℂ} (hc : c ≠ 0)
    {p : Fin 3 → ℂ} (hnd : ω.IsNonDicriticalAt p) :
    ω.IsNonDicriticalAt (c • p) := by
  rcases hnd with ⟨M, hMdet, hMcol, hMnd⟩
  refine ⟨c • M, ?_, fun i ↦ ?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hc)).mul hMdet
  · simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, hMcol i]
  · have hlin : ∀ i, chartLinearSubst (c • M) i =
        MvPolynomial.C c * chartLinearSubst M i := fun i ↦ by
      unfold chartLinearSubst
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul]; ring
    have hhom_eval : ∀ (P : MvPolynomial (Fin 3) ℂ), P.IsHomogeneous (m + 1) →
        MvPolynomial.aeval (chartLinearSubst (c • M)) P =
        MvPolynomial.C (c ^ (m + 1)) * MvPolynomial.aeval (chartLinearSubst M) P := by
      intro P hP
      apply MvPolynomial.funext; intro u
      have h1 : (fun i ↦ MvPolynomial.eval u (chartLinearSubst (c • M) i)) =
          c • (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i)) := by
        funext i; rw [hlin i]; simp
      simp only [map_mul, MvPolynomial.eval_C]
      have hev : ∀ (f : Fin 3 → MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 3) ℂ),
          MvPolynomial.eval u (MvPolynomial.aeval f Q) =
          MvPolynomial.eval (fun i ↦ MvPolynomial.eval u (f i)) Q := by
        intro f Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ha]
      rw [hev, hev, h1, eval_smul_isHomogeneous hP]
    have hCmul : ∀ (a : ℂ) (Q : MvPolynomial (Fin 2) ℂ),
        mvPolyToPowerSeries (MvPolynomial.C a * Q) =
        MvPowerSeries.C a * mvPolyToPowerSeries Q := fun a Q ↦ by
      ext e
      rw [MvPowerSeries.coeff_C_mul]
      exact MvPolynomial.coeff_C_mul e a Q
    have hA_eq : ω.chartA (c • M) = MvPowerSeries.C (c ^ (m + 2)) * ω.chartA M := by
      unfold HomogOneForm.chartA
      rw [← hCmul]
      congr 1
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hhom_eval ω.A ω.homA,
        hhom_eval ω.B ω.homB, hhom_eval ω.C ω.homC, pow_succ]
      ring
    have hB_eq : ω.chartB (c • M) = MvPowerSeries.C (c ^ (m + 2)) * ω.chartB M := by
      unfold HomogOneForm.chartB
      rw [← hCmul]
      congr 1
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hhom_eval ω.A ω.homA,
        hhom_eval ω.B ω.homB, hhom_eval ω.C ω.homC, pow_succ]
      ring
    have hu : IsUnit (MvPowerSeries.C ((c ^ (m + 2))⁻¹) : MvPowerSeries (Fin 2) ℂ) :=
      (MvPowerSeries.isUnit_iff_constantCoeff).mpr
        (by rw [MvPowerSeries.constantCoeff_C]; exact isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hc)))
    rw [hA_eq, hB_eq]
    refine isNonDicriticalGerm_of_unit_mul hu ?_
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hc), map_one,
      one_mul, one_mul]
    exact hMnd

/-- **Type 2 Non-Resonant Non-Dicriticality (`Z = 1, f = 0, x = -M`)**:
For arbitrary `M, α, β : ℂ` (including `β < 0`), at `p = ![-M, y₀, 1]` with `f(-M, y₀) = 0` and
`f_y(-M, y₀) ≠ 0`, if the eigenvalues `μ₁ = -f_y(-M, y₀)` and
`μ₂ = α f_x(-M, y₀) + β f_y(-M, y₀)` satisfy `s μ₁ ≠ r μ₂` for all `r, s ≥ 1`, then
`christopherForm` is non-dicritical at `p` via `isNonDicriticalGerm_of_eigenvalues`. -/
theorem christopherForm_nonDicritical_Z1_f0_nonresonant {m : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous m) (M α β y₀ : ℂ)
    (hf0 : MvPolynomial.eval ![-M, y₀] (MvPolynomial.aeval ![X 0, X 1, 1] F) = 0)
    (hres : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s →
      (s : ℂ) * (-MvPolynomial.eval ![-M, y₀] (pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F))) ≠
      (r : ℂ) * (α * MvPolynomial.eval ![-M, y₀] (pderiv 0 (MvPolynomial.aeval ![X 0, X 1, 1] F)) +
        β * MvPolynomial.eval ![-M, y₀] (pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F)))) :
    (christopherForm F hF M α β).IsNonDicriticalAt ![-M, y₀, 1] := by
  set fC : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval ![X 0, X 1, 1] F
  set fx0 : ℂ := MvPolynomial.eval ![-M, y₀] (pderiv 0 fC)
  set fy0 : ℂ := MvPolynomial.eval ![-M, y₀] (pderiv 1 fC)
  refine ⟨affineChartMat (-M) y₀, affineChartMat_det _ _, affineChartMat_col2 _ _, ?_⟩
  rw [christopherForm_chartA_affine, christopherForm_chartB_affine]
  set PA : MvPolynomial (Fin 2) ℂ := (X 0 + C M) * pderiv 0 fC + C β * fC
  set PB : MvPolynomial (Fin 2) ℂ := (X 0 + C M) * pderiv 1 fC - C α * fC
  have hA0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries (translate2 (-M) y₀ PA)) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries, eval_zero_translate2]; simp [PA, hf0]
  have hB0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries (translate2 (-M) y₀ PB)) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries, eval_zero_translate2]; simp [PB, hf0]
  have hAx : MvPowerSeries.coeff (Finsupp.single 0 1)
      (mvPolyToPowerSeries (translate2 (-M) y₀ PA)) = (1 + β) * fx0 := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
    simp only [PA, map_add, Derivation.leibniz, pderiv_C_mul, pderiv_C, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne, map_one, map_zero, ↓reduceIte,
      smul_eq_mul, map_mul, eval_add, eval_X, eval_C, Matrix.cons_val_zero, neg_add_cancel,
      zero_mul, mul_zero, zero_add, add_zero, one_mul]
    dsimp only [fx0]; ring
  have hAy : MvPowerSeries.coeff (Finsupp.single 1 1)
      (mvPolyToPowerSeries (translate2 (-M) y₀ PA)) = β * fy0 := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
    simp only [PA, map_add, Derivation.leibniz, pderiv_C, pderiv_X,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, map_mul, eval_X, eval_C,
      Matrix.cons_val_zero, neg_add_cancel, zero_mul, mul_zero, zero_add, add_zero]
    rfl
  have hBx : MvPowerSeries.coeff (Finsupp.single 0 1)
      (mvPolyToPowerSeries (translate2 (-M) y₀ PB)) = fy0 - α * fx0 := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
    simp only [PB, map_sub, map_add, Derivation.leibniz, pderiv_C_mul, pderiv_C, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne, map_one, map_zero, ↓reduceIte,
      smul_eq_mul, map_mul, eval_sub, eval_add, eval_X, eval_C, Matrix.cons_val_zero,
      neg_add_cancel, zero_mul, mul_zero, zero_add, add_zero, one_mul]
    dsimp only [fx0, fy0]; ring
  have hBy : MvPowerSeries.coeff (Finsupp.single 1 1)
      (mvPolyToPowerSeries (translate2 (-M) y₀ PB)) = -α * fy0 := by
    rw [coeff_single_mvPolyToPowerSeries, pderiv_translate2, eval_zero_translate2]
    simp only [PB, map_sub, map_add, Derivation.leibniz, pderiv_C_mul, pderiv_C, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_one, map_zero, Fin.reduceEq,
      ↓reduceIte, smul_eq_mul, map_mul, eval_sub, eval_add, eval_X, eval_C, Matrix.cons_val_zero,
      neg_add_cancel, zero_mul, mul_zero, zero_add, add_zero]
    dsimp only [fy0]; ring
  refine isNonDicriticalGerm_of_eigenvalues _ _ hA0 hB0 (-fy0) (α * fx0 + β * fy0) ?_ ?_ hres
  · rw [hBx, hAy]; ring
  · rw [hAx, hAy, hBx, hBy]; ring

/-- **Type 3a Non-Resonant Non-Dicriticality (Both Real & Non-Real Roots at `Z = 0`)**:
At `p = ![u₀, 1, 0]` with `F(u₀, 1, 0) = 0`, `F_X(u₀, 1, 0) ≠ 0`, `u₀ ≠ 0`, if the eigenvalue
ratio `((m : ℂ) + β) - α / u₀` is not a positive rational (`s * (((m : ℂ) + β) - α / u₀) ≠ r`
for all `r, s ≥ 1`), then `christopherForm` is non-dicritical at `p`. -/
theorem christopherForm_nonDicritical_Z0_root_nonresonant {m : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous m) (M α β u₀ : ℂ)
    (hF0 : MvPolynomial.eval ![u₀, 1, 0] F = 0)
    (hFX : MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 F) ≠ 0)
    (hu₀ : u₀ ≠ 0)
    (hres : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s →
      (s : ℂ) * (((m : ℂ) + β) - α / u₀) ≠ (r : ℂ)) :
    (christopherForm F hF M α β).IsNonDicriticalAt ![u₀, 1, 0] := by
  refine ⟨infChartMat u₀, infChartMat_det u₀, infChartMat_col2 u₀, ?_⟩
  set PA : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) (christopherForm F hF M α β).A
  set PB : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (chartLinearSubst (infChartMat u₀)) (christopherForm F hF M α β).C
  have hchA : (christopherForm F hF M α β).chartA (infChartMat u₀) = mvPolyToPowerSeries PA := by
    unfold HomogOneForm.chartA; congr 1
    simp only [PA, infChartMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, map_one, map_zero, one_mul, zero_mul, add_zero]
  have hchB : (christopherForm F hF M α β).chartB (infChartMat u₀) = mvPolyToPowerSeries PB := by
    unfold HomogOneForm.chartB; congr 1
    simp only [PB, infChartMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, map_one, map_zero, one_mul, zero_mul, add_zero, zero_add]
  rw [hchA, hchB]
  have hA0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries PA) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries]
    dsimp only [PA]
    rw [eval_chartLinearSubst_infChartMat]
    simp [christopherForm]
  have hB0 : MvPowerSeries.constantCoeff (mvPolyToPowerSeries PB) = 0 := by
    rw [constantCoeff_mvPolyToPowerSeries]
    dsimp only [PB]
    rw [eval_chartLinearSubst_infChartMat]
    simp [christopherForm, hF0]
  set FX0 : ℂ := MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 F)
  set μ₁ : ℂ := (((m : ℂ) + β) * u₀ - α) * FX0
  set μ₂ : ℂ := u₀ * FX0
  have hAx : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries PA) = 0 := by
    rw [coeff_single_mvPolyToPowerSeries, eval_zero_pderiv0_chartLinearSubst_infChartMat]
    simp [christopherForm, Derivation.leibniz]
  have hAy : MvPowerSeries.coeff (Finsupp.single 1 1) (mvPolyToPowerSeries PA) = μ₂ := by
    rw [coeff_single_mvPolyToPowerSeries]
    have hPA_eq : PA = X 1 * MvPolynomial.aeval (chartLinearSubst (infChartMat u₀))
        ((X 0 + C M * X 2) * pderiv 0 F + C β * F) := by
      simp only [PA, christopherForm, map_mul, aeval_X, chartLinearSubst, infChartMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_zero, map_one, zero_mul, one_mul, zero_add, add_zero]
    rw [hPA_eq, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul,
      zero_add, eval_one, mul_one, eval_chartLinearSubst_infChartMat]
    simp [hF0, μ₂, FX0]
  have hBx : MvPowerSeries.coeff (Finsupp.single 0 1) (mvPolyToPowerSeries PB) = -μ₁ := by
    rw [coeff_single_mvPolyToPowerSeries, eval_zero_pderiv0_chartLinearSubst_infChartMat]
    simp only [christopherForm, map_sub, Derivation.leibniz, pderiv_X, pderiv_C,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      map_one, map_zero, pderiv_C_mul, smul_eq_mul, map_add, map_mul, eval_sub, eval_add,
      eval_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero, hF0]
    dsimp only [μ₁, FX0]; ring
  refine isNonDicriticalGerm_of_eigenvalues _ _ hA0 hB0 μ₁ μ₂ ?_ ?_ ?_
  · rw [hBx, hAy]; ring
  · rw [hAx, hAy, hBx]; ring
  · intro r s hr hs hEq
    apply hres r s hr hs
    have hμ₂ : μ₂ ≠ 0 := mul_ne_zero hu₀ hFX
    have hdiv : μ₁ / μ₂ = ((m : ℂ) + β) - α / u₀ := by
      dsimp only [μ₁, μ₂]; field_simp [hu₀, hFX]
    rw [← hdiv]
    field_simp [hμ₂]
    rw [mul_comm μ₂]; exact hEq

/-- **Global Non-Dicriticality of `christopherForm`**:
Combines Types 1, 2, 3a, 3b and non-singularity at `![1, 0, 0]` to prove that
`christopherForm F hF M α β` is non-dicritical at every projective singularity `p ∈ ℂℙ²`. -/
theorem christopherForm_isNonDicritical_global {m : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous m) (M : ℂ) (α β : ℝ)
    (hmb_pos : 0 < (m : ℝ) + β)
    (hβ_neg : β < 0)
    (hF100 : MvPolynomial.eval ![1, 0, 0] F ≠ 0)
    (hF010 : MvPolynomial.eval ![0, 1, 0] F ≠ 0)
    (hF_smooth_aff : ∀ x₀ y₀ : ℂ,
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.aeval ![X 0, X 1, 1] F) = 0 →
      MvPolynomial.eval ![x₀, y₀] (pderiv 0 (MvPolynomial.aeval ![X 0, X 1, 1] F)) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F)) ≠ 0)
    (hType1 : ∀ x₀ y₀ : ℂ,
      x₀ + M ≠ 0 →
      MvPolynomial.eval ![x₀, y₀]
        ((X 0 + C M) * pderiv 0 (MvPolynomial.aeval ![X 0, X 1, 1] F) +
          C (β : ℂ) * MvPolynomial.aeval ![X 0, X 1, 1] F) = 0 →
      MvPolynomial.eval ![x₀, y₀]
        ((X 0 + C M) * pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F) -
          C (α : ℂ) * MvPolynomial.aeval ![X 0, X 1, 1] F) = 0 →
      (christopherForm F hF M (α : ℂ) (β : ℂ)).IsNonDicriticalAt ![x₀, y₀, 1])
    (hType2 : ∀ y₀ : ℂ,
      MvPolynomial.eval ![-M, y₀] (MvPolynomial.aeval ![X 0, X 1, 1] F) = 0 →
      ∀ r s : ℕ, 1 ≤ r → 1 ≤ s →
        (s : ℂ) * (-MvPolynomial.eval ![-M, y₀]
            (pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F))) ≠
        (r : ℂ) * ((α : ℂ) * MvPolynomial.eval ![-M, y₀]
            (pderiv 0 (MvPolynomial.aeval ![X 0, X 1, 1] F)) +
          (β : ℂ) * MvPolynomial.eval ![-M, y₀]
            (pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F))))
    (hType3a_smooth : ∀ u₀ : ℂ,
      MvPolynomial.eval ![u₀, 1, 0] F = 0 →
      MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 F) ≠ 0)
    (hType3a_res : ∀ u₀ : ℂ,
      MvPolynomial.eval ![u₀, 1, 0] F = 0 →
      ∀ r s : ℕ, 1 ≤ r → 1 ≤ s →
        (s : ℂ) * (((m : ℂ) + (β : ℂ)) - (α : ℂ) / u₀) ≠ (r : ℂ))
    (hType3b_F0 : MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F ≠ 0)
    (hType3b_small : |α| * ‖MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (pderiv 0 F) /
      MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F‖ < (-β) * ((m : ℝ) + β)) :
    ∀ p : Fin 3 → ℂ, (christopherForm F hF M (α : ℂ) (β : ℂ)).IsSingularAt p →
      (christopherForm F hF M (α : ℂ) (β : ℂ)).IsNonDicriticalAt p := by
  intro p hsing
  set ω := christopherForm F hF M (α : ℂ) (β : ℂ)
  have hmb_ne : ((m : ℂ) + (β : ℂ)) ≠ 0 := by
    have : ((m : ℝ) + β : ℝ) ≠ 0 := ne_of_gt hmb_pos
    exact_mod_cast this
  have hβ_ne : (β : ℂ) ≠ 0 := by exact_mod_cast ne_of_lt hβ_neg
  by_cases hp2 : p 2 ≠ 0
  · -- Affine chart `Z ≠ 0`: scale `p = p 2 • ![x₀, y₀, 1]`.
    set x₀ : ℂ := p 0 / p 2
    set y₀ : ℂ := p 1 / p 2
    have hscale : p = p 2 • ![x₀, y₀, 1] := by
      funext i; fin_cases i
      · simp [x₀, mul_div_cancel₀ _ hp2]
      · simp [y₀, mul_div_cancel₀ _ hp2]
      · simp
    have hA_aff : MvPolynomial.eval ![x₀, y₀, 1] ω.A = 0 := by
      have h := hsing.2.1
      rw [hscale, eval_smul_isHomogeneous ω.homA] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hp2)
    have hB_aff : MvPolynomial.eval ![x₀, y₀, 1] ω.B = 0 := by
      have h := hsing.2.2.1
      rw [hscale, eval_smul_isHomogeneous ω.homB] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hp2)
    have hev_z1 : ∀ G : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.eval ![x₀, y₀] (MvPolynomial.aeval ![X 0, X 1, 1] G) =
        MvPolynomial.eval ![x₀, y₀, 1] G := fun G ↦ by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha]; fin_cases i <;> simp
    have hA_eq : MvPolynomial.eval ![x₀, y₀]
        ((X 0 + C M) * pderiv 0 (MvPolynomial.aeval ![X 0, X 1, 1] F) +
          C (β : ℂ) * MvPolynomial.aeval ![X 0, X 1, 1] F) = 0 := by
      rw [← hA_aff]
      simp only [ω, christopherForm, ← evalZ1_pderiv0 F, map_add, map_mul, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, mul_one, hev_z1]
    have hB_eq : MvPolynomial.eval ![x₀, y₀]
        ((X 0 + C M) * pderiv 1 (MvPolynomial.aeval ![X 0, X 1, 1] F) -
          C (α : ℂ) * MvPolynomial.aeval ![X 0, X 1, 1] F) = 0 := by
      rw [← hB_aff]
      simp only [ω, christopherForm, ← evalZ1_pderiv1 F, map_sub, map_add, map_mul,
        eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, mul_one, hev_z1]
    rw [hscale]
    refine isNonDicriticalAt_smul ω hp2 ?_
    by_cases hxM : x₀ + M = 0
    · have hx0 : x₀ = -M := eq_neg_of_add_eq_zero_left hxM
      rw [hx0] at hA_eq ⊢
      have hf0 : MvPolynomial.eval ![-M, y₀] (MvPolynomial.aeval ![X 0, X 1, 1] F) = 0 := by
        simp only [map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, neg_add_cancel,
          zero_mul, zero_add] at hA_eq
        exact (mul_eq_zero.mp hA_eq).resolve_left hβ_ne
      exact christopherForm_nonDicritical_Z1_f0_nonresonant F hF M (α : ℂ) (β : ℂ) y₀ hf0
        (hType2 y₀ hf0)
    · exact hType1 x₀ y₀ hxM hA_eq hB_eq
  · -- Line at infinity `Z = 0`: `p 2 = 0`.
    push Not at hp2
    by_cases hp1 : p 1 ≠ 0
    · set u₀ : ℂ := p 0 / p 1
      have hscale : p = p 1 • ![u₀, 1, 0] := by
        funext i; fin_cases i
        · simp [u₀, mul_div_cancel₀ _ hp1]
        · simp
        · simp [hp2]
      have hC_inf : MvPolynomial.eval ![u₀, 1, 0] ω.C = 0 := by
        have h := hsing.2.2.2
        rw [hscale, eval_smul_isHomogeneous ω.homC] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hp1)
      have hC_fact : (((α : ℂ) - ((m : ℂ) + (β : ℂ)) * u₀) * MvPolynomial.eval ![u₀, 1, 0] F) = 0 := by
        have heul := congr_arg (MvPolynomial.eval ![u₀, 1, 0]) (euler_identity_fin3 hF)
        simp only [map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero, one_mul] at heul
        simp only [ω, christopherForm, map_sub, map_add, map_mul, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, mul_zero,
          one_mul, zero_add, add_zero] at hC_inf
        linear_combination hC_inf
      rw [hscale]
      refine isNonDicriticalAt_smul ω hp1 ?_
      rcases mul_eq_zero.mp hC_fact with hu_eq | hF0
      · have hu_val : u₀ = (α : ℂ) / ((m : ℂ) + (β : ℂ)) := by
          rw [eq_div_iff hmb_ne]
          linear_combination -hu_eq
        rw [hu_val]
        exact christopherForm_nonDicritical_Z0_ustar F hF M α β hmb_pos hβ_neg hType3b_F0 hType3b_small
      · have hu₀_ne : u₀ ≠ 0 := by
          intro h0; rw [h0] at hF0; exact hF010 hF0
        exact christopherForm_nonDicritical_Z0_root_nonresonant F hF M (α : ℂ) (β : ℂ) u₀
          hF0 (hType3a_smooth u₀ hF0) hu₀_ne (hType3a_res u₀ hF0)
    · -- `p 2 = 0` and `p 1 = 0`, so `p 0 ≠ 0`: `ω.C(1, 0, 0) = -(m + β) * F(1, 0, 0) ≠ 0`!
      push Not at hp1
      have hp0 : p 0 ≠ 0 := fun h0 ↦ hsing.1 (by funext i; fin_cases i <;> simp [h0, hp1, hp2])
      have hscale : p = p 0 • ![1, 0, 0] := by
        funext i; fin_cases i <;> simp [hp1, hp2]
      have hC_100 : MvPolynomial.eval ![1, 0, 0] ω.C = 0 := by
        have h := hsing.2.2.2
        rw [hscale, eval_smul_isHomogeneous ω.homC] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hp0)
      simp only [ω, christopherForm, map_sub, map_add, map_mul, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, mul_zero,
        one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub] at hC_100
      exact absurd hC_100 (neg_ne_zero.mpr (mul_ne_zero hmb_ne hF100))

end LogarithmicRigidity
