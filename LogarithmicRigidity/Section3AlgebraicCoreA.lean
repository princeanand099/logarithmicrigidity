/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import LogarithmicRigidity.JacobianSyzygies

/-!
# Section 3 Algebraic Core: Closedness `d(ω / F) = 0` Implies Logarithmic Rigidity

This module proves **Pillar A** of Theorem 1.1 completely unconditionally on top of Mathlib `v4.35.0`
(zero custom axioms, zero `sorry`):

1. `HomogOneForm.IsClosedDiv`: exact polynomial formulation of `d(ω / F) = 0`.
2. `exists_const_sub_mul_dvd_of_jacobian_dvd`: in `ℂ[x, y]`, if `f` is irreducible, `f ∤ q`, and
   `f ∣ ((q ∂_x p - p ∂_x q) ∂_y f - (q ∂_y p - p ∂_y q) ∂_x f)`, then `∃ c : ℂ, f ∣ (p - C c * q)`.
   Proved via the quotient derivation `D₀(g) = ∂_x g ∂_y f - ∂_y g ∂_x f` on `Frac(ℂ[x, y] / (f))`,
   algebraicity over `ℂ(x)`, `minpoly` differentiation, and `IsAlgClosed ℂ`.
3. `homog_const_of_jacobian_dvd`: homogeneous 3-variable lift for `F_i, P, Q ∈ ℂ[X, Y, Z]`.
4. `isLogarithmic_of_isClosedDiv`: if `ω : HomogOneForm m` is saturated, `F = ∏ F_i` is squarefree
   homogeneous of degree `m + 2`, `ω.IsInvariantCurve F`, and `ω.IsClosedDiv F`, then
   `ω.IsLogarithmic k F_i d_i`.
-/

namespace LogarithmicRigidity

open MvPolynomial

lemma isHomogeneous_pderiv_fin3 {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (s : Fin 3) : (pderiv s P).IsHomogeneous (d - 1) := by
  intro e he
  rw [coeff_pderiv] at he
  have hne : P.coeff (e + Finsupp.single s 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
  have hwt := hP hne
  have hwt1 : Finsupp.weight (1 : Fin 3 → ℕ) (Finsupp.single s 1) = 1 := by
    simp [Finsupp.weight_apply]
  rw [map_add, hwt1] at hwt
  omega

lemma eq_C_of_isUnit_mvPoly {σ : Type*} [DecidableEq σ] {u : MvPolynomial σ ℂ}
    (hu : IsUnit u) : u.coeff 0 ≠ 0 ∧ u = C (u.coeff 0) := by
  have h := MvPolynomial.isUnit_iff.mp hu
  refine ⟨h.1.ne_zero, ?_⟩
  ext e
  rw [coeff_C]
  by_cases he : e = 0
  · subst he; simp
  · simp only [he, Ne.symm he, ↓reduceIte]
    exact IsNilpotent.eq_zero (h.2 e he)

lemma prime_X_fin3 (i : Fin 3) : Prime (X i : MvPolynomial (Fin 3) ℂ) := by
  refine ⟨X_ne_zero i, ?_, ?_⟩
  · intro hu
    have h0 := (eq_C_of_isUnit_mvPoly hu).1
    rw [coeff_X] at h0
    have hne : Finsupp.single i (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    simp only [hne, ↓reduceIte] at h0
    exact h0 rfl
  · intro a b hdvd
    let ev0 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
      aeval (Function.update (fun j : Fin 3 ↦ (X j : MvPolynomial (Fin 3) ℂ)) i 0)
    have hev0_X : ev0 (X i) = 0 := by simp [ev0]
    have hdvd_iff : ∀ P : MvPolynomial (Fin 3) ℂ, ev0 P = 0 → X i ∣ P := by
      intro P hP0
      refine ⟨∑ e ∈ P.support, monomial (e - Finsupp.single i 1) (P.coeff e), ?_⟩
      conv_lhs => rw [P.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hei : 1 ≤ e i := by
        by_contra hlt
        have he0 : e i = 0 := by omega
        have hc := congr_arg (fun Q : MvPolynomial (Fin 3) ℂ ↦ Q.coeff e) hP0
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
        have hev_c : (ev0 P).coeff e = P.coeff e := by
          conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
          rw [Finset.sum_eq_single e]
          · simp only [ev0, aeval_monomial, algebraMap_eq]
            have hprod : e.prod (fun j k ↦
                Function.update (fun j : Fin 3 ↦ (X j : MvPolynomial (Fin 3) ℂ)) i 0 j ^ k) =
                monomial e 1 := by
              rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
              have hpt : ∀ j : Fin 3,
                  Function.update (fun j : Fin 3 ↦ (X j : MvPolynomial (Fin 3) ℂ)) i 0 j ^ e j =
                  X j ^ e j := fun j ↦ by
                by_cases hj : j = i
                · subst hj; simp [he0]
                · simp [Function.update_of_ne hj]
              simp_rw [hpt]
              rw [monomial_eq, map_one, one_mul,
                Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
            rw [hprod, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          · intro e' _ hne
            simp only [ev0, aeval_monomial, algebraMap_eq]
            by_cases he'0 : e' i = 0
            · have hprod : e'.prod (fun j k ↦
                  Function.update (fun j : Fin 3 ↦ (X j : MvPolynomial (Fin 3) ℂ)) i 0 j ^ k) =
                  monomial e' 1 := by
                rw [Finsupp.prod_of_support_subset e' (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
                have hpt : ∀ j : Fin 3,
                    Function.update (fun j : Fin 3 ↦ (X j : MvPolynomial (Fin 3) ℂ)) i 0 j ^ e' j =
                    X j ^ e' j := fun j ↦ by
                  by_cases hj : j = i
                  · subst hj; simp [he'0]
                  · simp [Function.update_of_ne hj]
                simp_rw [hpt]
                rw [monomial_eq, map_one, one_mul,
                  Finsupp.prod_of_support_subset e' (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
              rw [hprod, C_mul_monomial, mul_one, coeff_monomial, if_neg hne]
            · have h0 : e'.prod (fun j k ↦
                  Function.update (fun j : Fin 3 ↦ (X j : MvPolynomial (Fin 3) ℂ)) i 0 j ^ k) = 0 := by
                rw [Finsupp.prod_of_support_subset e' (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
                refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
                simp [zero_pow he'0]
              rw [h0, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          · intro hnot; exact absurd he hnot
        rw [hev_c] at hc
        exact (mem_support_iff.mp he) hc
      rw [X, monomial_mul_monomial, one_mul]
      have hfeq : e = Finsupp.single i 1 + (e - Finsupp.single i 1) := by
        ext j; by_cases hj : j = i
        · subst hj; simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
      rw [← hfeq]
    rcases hdvd with ⟨q, hq⟩
    have h0 : ev0 a * ev0 b = 0 := by
      rw [← map_mul, hq, map_mul, hev0_X, zero_mul]
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact Or.inl (hdvd_iff a ha)
    · exact Or.inr (hdvd_iff b hb)

lemma eq_zero_of_homog_dvd_lt {dA dB : ℕ} {A B : MvPolynomial (Fin 3) ℂ}
    (hA : A.IsHomogeneous dA) (hB : B.IsHomogeneous dB) (hlt : dB < dA) (hdvd : A ∣ B) :
    B = 0 := by
  classical
  rcases hdvd with ⟨w, hw⟩
  by_contra hne
  have hA_ne : A ≠ 0 := fun h0 ↦ hne (by rw [hw, h0, zero_mul])
  have hw_ne : w ≠ 0 := fun h0 ↦ hne (by rw [hw, h0, mul_zero])
  obtain ⟨e₀, he₀, _⟩ := Finset.exists_min_image w.support
    (fun s : Fin 3 →₀ ℕ ↦ s 0 + s 1 + s 2) (support_nonempty.mpr hw_ne)
  let n₀ := e₀ 0 + e₀ 1 + e₀ 2
  have hdeg_eq : ∀ e : Fin 3 →₀ ℕ, e.degree = Finsupp.weight (1 : Fin 3 → ℕ) e := fun e ↦ by
    rw [Finsupp.degree_apply, Finsupp.weight_apply]; simp [Finsupp.sum]
  have hwt_sum : ∀ e : Fin 3 →₀ ℕ, Finsupp.weight (1 : Fin 3 → ℕ) e = e 0 + e 1 + e 2 := fun e ↦ by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
    simp
  have hw_hom_ne : homogeneousComponent n₀ w ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff e₀) h0
    rw [coeff_homogeneousComponent, hdeg_eq, hwt_sum, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp he₀ hc
  have hcomp := congr_arg (homogeneousComponent (dA + n₀)) hw
  have hL : homogeneousComponent (dA + n₀) B = 0 := by
    ext e; rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hwt
    · by_contra hne'
      have hwt2 := hB hne'
      rw [hdeg_eq] at hwt; omega
    · rfl
  have hR : homogeneousComponent (dA + n₀) (A * w) = A * homogeneousComponent n₀ w := by
    ext e
    rw [coeff_homogeneousComponent]
    split_ifs with hwt
    · rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_homogeneousComponent]
      by_cases hx1 : x.1 ∈ A.support
      · have hx_wt : Finsupp.weight 1 x.1 + Finsupp.weight 1 x.2 = dA + n₀ := by
          rw [← map_add, hx, ← hdeg_eq]; exact hwt
        have hx1_wt : Finsupp.weight 1 x.1 = dA := hA (mem_support_iff.mp hx1)
        have hx2_deg : x.2.degree = n₀ := by rw [hdeg_eq]; omega
        simp only [hx2_deg, ↓reduceIte]
      · rw [notMem_support_iff.mp hx1, zero_mul, zero_mul]
    · symm; rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_homogeneousComponent]
      split_ifs with hx2
      · by_cases hx1 : x.1 ∈ A.support
        · exfalso; apply hwt
          have hx1_wt : Finsupp.weight 1 x.1 = dA := hA (mem_support_iff.mp hx1)
          rw [hdeg_eq, ← hx, map_add, hx1_wt, ← hdeg_eq, hx2]
        · rw [notMem_support_iff.mp hx1, zero_mul]
      · rw [mul_zero]
  rw [hL, hR] at hcomp
  exact mul_ne_zero hA_ne hw_hom_ne hcomp.symm

/-- Polynomial formulation of `d(ω / F) = 0` for a homogeneous 1-form `ω` and curve `F`. -/
def HomogOneForm.IsClosedDiv {m : ℕ} (ω : HomogOneForm m)
    (F : MvPolynomial (Fin 3) ℂ) : Prop :=
  F * (pderiv 0 ω.B - pderiv 1 ω.A) = ω.B * pderiv 0 F - ω.A * pderiv 1 F ∧
  F * (pderiv 1 ω.C - pderiv 2 ω.B) = ω.C * pderiv 1 F - ω.B * pderiv 2 F ∧
  F * (pderiv 2 ω.A - pderiv 0 ω.C) = ω.A * pderiv 2 F - ω.C * pderiv 0 F

/-- Indexing helper for the three components `(A, B, C)` of a `HomogOneForm`. -/
def HomogOneForm.comp {m : ℕ} (ω : HomogOneForm m) : Fin 3 → MvPolynomial (Fin 3) ℂ
  | 0 => ω.A
  | 1 => ω.B
  | 2 => ω.C

lemma HomogOneForm.comp_isHomogeneous {m : ℕ} (ω : HomogOneForm m) (s : Fin 3) :
    (ω.comp s).IsHomogeneous (m + 1) := by
  fin_cases s
  · exact ω.homA
  · exact ω.homB
  · exact ω.homC

lemma HomogOneForm.isInvariantCurve_comp {m : ℕ} {ω : HomogOneForm m}
    {F : MvPolynomial (Fin 3) ℂ} (hinv : ω.IsInvariantCurve F) (a b : Fin 3) :
    F ∣ (ω.comp a * pderiv b F - ω.comp b * pderiv a F) := by
  rcases hinv with ⟨h12, h20, h01⟩
  fin_cases a <;> fin_cases b
  · simp [HomogOneForm.comp]
  · exact h01
  · simpa [HomogOneForm.comp, sub_eq_neg_add] using dvd_neg.mpr h20
  · simpa [HomogOneForm.comp, sub_eq_neg_add] using dvd_neg.mpr h01
  · simp [HomogOneForm.comp]
  · exact h12
  · exact h20
  · simpa [HomogOneForm.comp, sub_eq_neg_add] using dvd_neg.mpr h12
  · simp [HomogOneForm.comp]

lemma HomogOneForm.isClosedDiv_comp {m : ℕ} {ω : HomogOneForm m}
    {F : MvPolynomial (Fin 3) ℂ} (hcl : ω.IsClosedDiv F) (a b : Fin 3) :
    F * (pderiv a (ω.comp b) - pderiv b (ω.comp a)) =
      ω.comp b * pderiv a F - ω.comp a * pderiv b F := by
  rcases hcl with ⟨h01, h12, h20⟩
  fin_cases a <;> fin_cases b <;> dsimp only [HomogOneForm.comp, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
  · simp
  · exact h01
  · linear_combination -h20
  · linear_combination -h01
  · simp
  · exact h12
  · exact h20
  · linear_combination -h12
  · simp

/-! ## 1. From `d(ω / F) = 0` to Vanishing Residue Jacobian Modulo `F_i` -/

/-- Partial derivatives of `MvPolynomial` commute: `∂_a ∂_b P = ∂_b ∂_a P`. -/
lemma pderiv_comm_fin3 (a b : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
    pderiv a (pderiv b P) = pderiv b (pderiv a P) := by
  ext e
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  by_cases hab : a = b
  · subst hab; rfl
  · have hadd : e + Finsupp.single a 1 + Finsupp.single b 1 =
        e + Finsupp.single b 1 + Finsupp.single a 1 := by
      rw [add_assoc, add_comm (Finsupp.single a 1), ← add_assoc]
    have ha : (e + Finsupp.single b (1 : ℕ)) a = e a := by
      simp [Finsupp.add_apply, Finsupp.single_apply, hab]
    have hb : (e + Finsupp.single a (1 : ℕ)) b = e b := by
      simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hab]
    rw [hadd, ha, hb]; ring

/-- Key algebraic cancellation: if `F = Fi * Fhat` (`Fi` irreducible, `Fi ∤ Fhat`),
`ω.IsInvariantCurve F`, and `ω.IsClosedDiv F`, then for `P = ω_r` and `Q = Fhat * ∂_r Fi`,
the Wronskian/Jacobian `(Q ∂_a P - P ∂_a Q) ∂_b Fi - (Q ∂_b P - P ∂_b Q) ∂_a Fi` is
divisible by `Fi` for all `a, b : Fin 3`. -/
lemma isClosedDiv_imp_jacobian_dvd {m : ℕ} {ω : HomogOneForm m}
    {F Fi Fhat : MvPolynomial (Fin 3) ℂ}
    (hF : F = Fi * Fhat) (hFi : Irreducible Fi) (hndvd : ¬ (Fi ∣ Fhat))
    (hinv : ω.IsInvariantCurve F) (hcl : ω.IsClosedDiv F)
    (r : Fin 3) :
    let P := ω.comp r
    let Q := Fhat * pderiv r Fi
    ∀ a b : Fin 3,
      Fi ∣ ((Q * pderiv a P - P * pderiv a Q) * pderiv b Fi -
            (Q * pderiv b P - P * pderiv b Q) * pderiv a Fi) := by
  intro P Q a b
  have hFi_ne : Fi ≠ 0 := hFi.ne_zero
  have hFi_prime : Prime Fi := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFi
  have hrel : ∀ s : Fin 3, ∃ R : MvPolynomial (Fin 3) ℂ,
      Q * ω.comp s = P * Fhat * pderiv s Fi + Fi * R := by
    intro s
    have h1 : F ∣ (ω.comp r * pderiv s F - ω.comp s * pderiv r F) :=
      ω.isInvariantCurve_comp hinv r s
    have h2 : Fi ∣ (ω.comp r * pderiv s F - ω.comp s * pderiv r F) :=
      dvd_trans ⟨Fhat, hF⟩ h1
    rcases h2 with ⟨T, hT⟩
    have hds : pderiv s F = Fhat * pderiv s Fi + Fi * pderiv s Fhat := by
      rw [hF, Derivation.leibniz]; ring
    have hdr : pderiv r F = Fhat * pderiv r Fi + Fi * pderiv r Fhat := by
      rw [hF, Derivation.leibniz]; ring
    rw [hds, hdr] at hT
    refine ⟨ω.comp r * pderiv s Fhat - ω.comp s * pderiv r Fhat - T, ?_⟩
    dsimp only [P, Q]
    linear_combination -hT
  obtain ⟨Ra, hRa⟩ := hrel a
  obtain ⟨Rb, hRb⟩ := hrel b
  have hda_F : pderiv a F = Fhat * pderiv a Fi + Fi * pderiv a Fhat := by
    rw [hF, Derivation.leibniz]; ring
  have hdb_F : pderiv b F = Fhat * pderiv b Fi + Fi * pderiv b Fhat := by
    rw [hF, Derivation.leibniz]; ring
  -- Differentiate Q * ω_b = P * Fhat * ∂_b Fi + Fi * Rb w.r.t. a
  have hd_a_Rb : Q * pderiv a (ω.comp b) + pderiv a Q * ω.comp b =
      (pderiv a P * Fhat + P * pderiv a Fhat) * pderiv b Fi +
      P * Fhat * pderiv a (pderiv b Fi) +
      pderiv a Fi * Rb + Fi * pderiv a Rb := by
    have h := congr_arg (pderiv a) hRb
    simp only [map_add, Derivation.leibniz] at h
    linear_combination h
  -- Differentiate Q * ω_a = P * Fhat * ∂_a Fi + Fi * Ra w.r.t. b
  have hd_b_Ra : Q * pderiv b (ω.comp a) + pderiv b Q * ω.comp a =
      (pderiv b P * Fhat + P * pderiv b Fhat) * pderiv a Fi +
      P * Fhat * pderiv b (pderiv a Fi) +
      pderiv b Fi * Ra + Fi * pderiv b Ra := by
    have h := congr_arg (pderiv b) hRa
    simp only [map_add, Derivation.leibniz] at h
    linear_combination h
  -- From d(ω / F) = 0:
  have hcl_ab := ω.isClosedDiv_comp hcl a b
  rw [hda_F, hdb_F, hF] at hcl_ab
  -- Multiply hcl_ab by Q^2, eliminate ω_a, ω_b in the F_i-free terms, and divide by F_i
  have hdiv_step : Fi * (Q ^ 2 * Fhat * (pderiv a (ω.comp b) - pderiv b (ω.comp a))) =
      Fi * (Q * Fhat * (Rb * pderiv a Fi - Ra * pderiv b Fi) +
            Q ^ 2 * (ω.comp b * pderiv a Fhat - ω.comp a * pderiv b Fhat)) := by
    linear_combination Q ^ 2 * hcl_ab + Q * Fhat * pderiv a Fi * hRb - Q * Fhat * pderiv b Fi * hRa
  have hcancel : Q ^ 2 * Fhat * (pderiv a (ω.comp b) - pderiv b (ω.comp a)) =
      Q * Fhat * (Rb * pderiv a Fi - Ra * pderiv b Fi) +
      Q ^ 2 * (ω.comp b * pderiv a Fhat - ω.comp a * pderiv b Fhat) :=
    mul_left_cancel₀ hFi_ne hdiv_step
  -- Now eliminate Q * ∂_a ω_b - Q * ∂_b ω_a using hd_a_Rb and hd_b_Ra, and Q * ω_a/b using hRa/hRb
  have hcomm := pderiv_comm_fin3 a b Fi
  have hmain : Fhat ^ 2 *
      ((Q * pderiv a P - P * pderiv a Q) * pderiv b Fi -
       (Q * pderiv b P - P * pderiv b Q) * pderiv a Fi) =
      Fi * (Q * Fhat * (pderiv b Ra - pderiv a Rb) +
            Fhat * (pderiv a Q * Rb - pderiv b Q * Ra) +
            Q * (Rb * pderiv a Fhat - Ra * pderiv b Fhat)) := by
    linear_combination
      hcancel
      - Q * Fhat * hd_a_Rb
      + Q * Fhat * hd_b_Ra
      + Fhat * pderiv a Q * hRb
      - Fhat * pderiv b Q * hRa
      + Q * pderiv a Fhat * hRb
      - Q * pderiv b Fhat * hRa
      - Q * P * Fhat ^ 2 * hcomm
  have hdvd_prod : Fi ∣ Fhat ^ 2 *
      ((Q * pderiv a P - P * pderiv a Q) * pderiv b Fi -
       (Q * pderiv b P - P * pderiv b Q) * pderiv a Fi) := ⟨_, hmain⟩
  have hndvd_sq : ¬ (Fi ∣ Fhat ^ 2) := by
    intro h2
    rw [sq] at h2
    exact (hFi_prime.dvd_or_dvd h2).elim hndvd hndvd
  exact (hFi_prime.dvd_or_dvd hdvd_prod).resolve_left hndvd_sq

/-! ## 2. Kernel of the Quotient Derivation on `Frac(ℂ[x, y] / (f))` is `ℂ` -/

/-- In `ℂ[x]`, if `u' v = u v'` with `v ≠ 0`, then `u = C c * v` for some `c : ℂ`. -/
lemma poly_const_of_deriv_ratio_zero {u v : Polynomial ℂ} (hv : v ≠ 0)
    (h : Polynomial.derivative u * v = u * Polynomial.derivative v) :
    ∃ c : ℂ, u = Polynomial.C c * v := by
  set g := EuclideanDomain.gcd u v
  have hg_ne : g ≠ 0 := fun hg0 ↦ hv (by
    have hdv : g ∣ v := EuclideanDomain.gcd_dvd_right u v
    rw [hg0, zero_dvd_iff] at hdv; exact hdv)
  obtain ⟨u₀, hu₀⟩ : g ∣ u := EuclideanDomain.gcd_dvd_left u v
  obtain ⟨v₀, hv₀⟩ : g ∣ v := EuclideanDomain.gcd_dvd_right u v
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv (by rw [hv₀, h0, mul_zero])
  have hcop : IsCoprime u₀ v₀ := by
    refine ⟨EuclideanDomain.gcdA u v, EuclideanDomain.gcdB u v, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA u v * u₀ + EuclideanDomain.gcdB u v * v₀)
        = (g * u₀) * EuclideanDomain.gcdA u v + (g * v₀) * EuclideanDomain.gcdB u v := by ring
      _ = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v := by rw [← hu₀, ← hv₀]
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab u v).symm
      _ = g * 1 := (mul_one g).symm
  have h0 : Polynomial.derivative u₀ * v₀ = u₀ * Polynomial.derivative v₀ := by
    have hdu : Polynomial.derivative u =
        Polynomial.derivative g * u₀ + g * Polynomial.derivative u₀ := by
      rw [hu₀, Polynomial.derivative_mul]
    have hdv : Polynomial.derivative v =
        Polynomial.derivative g * v₀ + g * Polynomial.derivative v₀ := by
      rw [hv₀, Polynomial.derivative_mul]
    rw [hdu, hdv, hu₀, hv₀] at h
    have hmul : g ^ 2 * (Polynomial.derivative u₀ * v₀) =
        g ^ 2 * (u₀ * Polynomial.derivative v₀) := by linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 2 hg_ne) hmul
  have hv₀_dvd : v₀ ∣ Polynomial.derivative v₀ := by
    have hd : v₀ ∣ u₀ * Polynomial.derivative v₀ := ⟨Polynomial.derivative u₀, by rw [← h0]; ring⟩
    exact hcop.symm.dvd_of_dvd_mul_left hd
  have hdv₀ : Polynomial.derivative v₀ = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hv₀_dvd hne
    have hlt : (Polynomial.derivative v₀).natDegree < v₀.natDegree :=
      Polynomial.natDegree_derivative_lt (by
        intro h0'; rw [Polynomial.eq_C_of_natDegree_eq_zero h0', Polynomial.derivative_C] at hne; exact hne rfl)
    omega
  have hv₀_deg : v₀.natDegree = 0 := by
    by_contra hne
    have hpos : 0 < v₀.natDegree := Nat.pos_of_ne_zero hne
    have hcoeff : (Polynomial.derivative v₀).coeff (v₀.natDegree - 1) =
        (v₀.natDegree : ℂ) * v₀.coeff v₀.natDegree := by
      rw [Polynomial.coeff_derivative]
      have h1 : v₀.natDegree - 1 + 1 = v₀.natDegree := by omega
      have h1' : ((v₀.natDegree - 1 : ℕ) : ℂ) + 1 = (v₀.natDegree : ℂ) := by exact_mod_cast h1
      rw [h1, h1']; ring
    rw [hdv₀, Polynomial.coeff_zero] at hcoeff
    have hlc : v₀.coeff v₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv₀_ne
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hne) hlc hcoeff.symm
  rw [hdv₀, mul_zero] at h0
  have hdu₀ : Polynomial.derivative u₀ = 0 := (mul_eq_zero.mp h0).resolve_right hv₀_ne
  have hu₀_deg : u₀.natDegree = 0 := by
    by_contra hne
    have hcoeff : (Polynomial.derivative u₀).coeff (u₀.natDegree - 1) =
        (u₀.natDegree : ℂ) * u₀.coeff u₀.natDegree := by
      rw [Polynomial.coeff_derivative]
      have h1 : u₀.natDegree - 1 + 1 = u₀.natDegree := by omega
      have h1' : ((u₀.natDegree - 1 : ℕ) : ℂ) + 1 = (u₀.natDegree : ℂ) := by exact_mod_cast h1
      rw [h1, h1']; ring
    rw [hdu₀, Polynomial.coeff_zero] at hcoeff
    have hu₀_ne : u₀ ≠ 0 := fun h' ↦ by rw [h', Polynomial.natDegree_zero] at hne; exact hne rfl
    have hlc : u₀.coeff u₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu₀_ne
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hne) hlc hcoeff.symm
  rw [Polynomial.eq_C_of_natDegree_eq_zero hu₀_deg] at hu₀
  rw [Polynomial.eq_C_of_natDegree_eq_zero hv₀_deg] at hv₀
  have hv0_c : v₀.coeff 0 ≠ 0 := by
    intro h0'; rw [h0', map_zero, mul_zero] at hv₀; exact hv hv₀
  refine ⟨u₀.coeff 0 / v₀.coeff 0, ?_⟩
  rw [hu₀, hv₀, ← mul_assoc, mul_comm (Polynomial.C (u₀.coeff 0 / v₀.coeff 0)) g, mul_assoc,
    ← Polynomial.C_mul, div_mul_cancel₀ _ hv0_c]

/-- Embedding of `ℂ[x]` into `ℂ[x, y]` sending `X ↦ X 0`. -/
noncomputable def polyToMv2 : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  Polynomial.aeval (X (0 : Fin 2))

/-- Converts `p ∈ ℂ[x, y]` into a univariate polynomial in `y = X 1` over `ℂ[x]`. -/
noncomputable def mv2ToPolyY : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

lemma mv2ToPolyY_eval₂ (p : MvPolynomial (Fin 2) ℂ) :
    Polynomial.aeval (X (1 : Fin 2)) ((mv2ToPolyY p).map (polyToMv2.toRingHom)) = p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [mv2ToPolyY, polyToMv2, Polynomial.aeval_C]
  | add a b ha hb =>
    simp only [map_add, Polynomial.map_add, ha, hb]
  | mul_X a j ha =>
    simp only [map_mul, Polynomial.map_mul, ha]
    fin_cases j
    · simp [mv2ToPolyY, polyToMv2, Polynomial.aeval_C]
    · simp [mv2ToPolyY, polyToMv2]

lemma polyToMv2_comp_mv2ToPolyY (u : Polynomial ℂ) :
    mv2ToPolyY (polyToMv2 u) = Polynomial.C u := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    simp only [polyToMv2, mv2ToPolyY, Polynomial.aeval_monomial, map_mul, map_pow,
      aeval_X, Matrix.cons_val_zero, Polynomial.algebraMap_eq, Polynomial.C_mul,
      Polynomial.C_pow]
    simp [← Polynomial.C_mul_X_pow_eq_monomial]

lemma mv2ToPolyY_pderiv1 (p : MvPolynomial (Fin 2) ℂ) :
    mv2ToPolyY (pderiv 1 p) = Polynomial.derivative (mv2ToPolyY p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [mv2ToPolyY]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, Polynomial.derivative_mul, ha]
    fin_cases j
    · simp [mv2ToPolyY, mul_comm]
    · simp [mv2ToPolyY, add_comm, mul_comm]

lemma polyToMv2_pderiv0 (u : Polynomial ℂ) :
    pderiv 0 (polyToMv2 u) = polyToMv2 (Polynomial.derivative u) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    simp only [polyToMv2, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      Polynomial.algebraMap_eq, algebraMap_eq]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero, Derivation.leibniz_pow, pderiv_X_self,
      nsmul_eq_mul, smul_eq_mul, mul_one]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq]
      rw [← C_eq_coe_nat]
      ring

lemma polyToMv2_pderiv1 (u : Polynomial ℂ) :
    pderiv 1 (polyToMv2 u) = 0 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    simp only [polyToMv2, Polynomial.aeval_monomial, Polynomial.algebraMap_eq, algebraMap_eq]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero, Derivation.leibniz_pow,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), smul_zero, smul_zero, mul_zero]

lemma mv2ToPolyY_injective : Function.Injective mv2ToPolyY := by
  intro f g hfg
  have h := congr_arg (fun P : Polynomial (Polynomial ℂ) ↦
    Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) (P.map polyToMv2.toRingHom)) hfg
  rwa [mv2ToPolyY_eval₂, mv2ToPolyY_eval₂] at h

/-- **Core Function-Field Lemma (Case `∂_y f ≠ 0`)**:
In `ℂ[x, y]`, if `f` is irreducible with `∂_y f ≠ 0`, `f ∤ q`, and
`f ∣ ((q ∂_x p - p ∂_x q) ∂_y f - (q ∂_y p - p ∂_y q) ∂_x f)`, then `∃ c : ℂ, f ∣ (p - C c * q)`. -/
lemma exists_const_sub_mul_dvd_of_jacobian_dvd_of_pderiv1_ne {f p q : MvPolynomial (Fin 2) ℂ}
    (hf : Irreducible f) (hf1 : pderiv 1 f ≠ 0) (hq : ¬ (f ∣ q))
    (hjac : f ∣ ((q * pderiv 0 p - p * pderiv 0 q) * pderiv 1 f -
                 (q * pderiv 1 p - p * pderiv 1 q) * pderiv 0 f)) :
    ∃ c : ℂ, f ∣ (p - C c * q) := by
  classical
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {f}
  haveI hI_prime : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf_prime
  let A := MvPolynomial (Fin 2) ℂ ⧸ I
  haveI : IsDomain A := Ideal.Quotient.isDomain I
  let mk : MvPolynomial (Fin 2) ℂ →+* A := Ideal.Quotient.mk I
  have hmk_zero : ∀ g, mk g = 0 ↔ f ∣ g := fun g ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  -- `f` has positive `y`-degree, so `f ∤ ∂_y f` and `f ∤ polyToMv2 u` for `u ≠ 0`
  have hfy_deg : 0 < (mv2ToPolyY f).natDegree := by
    by_contra h0
    have hdeg0 : (mv2ToPolyY f).natDegree = 0 := by omega
    have hderiv0 : Polynomial.derivative (mv2ToPolyY f) = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
    rw [← mv2ToPolyY_pderiv1] at hderiv0
    have hpd0 : pderiv 1 f = 0 := mv2ToPolyY_injective (by rw [hderiv0, map_zero])
    exact hf1 hpd0
  have hndvd_f1 : ¬ (f ∣ pderiv 1 f) := by
    rintro ⟨w, hw⟩
    have hmap := congr_arg mv2ToPolyY hw
    rw [mv2ToPolyY_pderiv1, map_mul] at hmap
    have hd_ne : Polynomial.derivative (mv2ToPolyY f) ≠ 0 := fun h0 ↦
      hf1 (mv2ToPolyY_injective (by rw [mv2ToPolyY_pderiv1, h0, map_zero]))
    have hw_ne : mv2ToPolyY w ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmap; exact hd_ne hmap
    have hf_ne' : mv2ToPolyY f ≠ 0 := fun h0 ↦ hd_ne (by rw [h0, Polynomial.derivative_zero])
    have hdeg := congr_arg Polynomial.natDegree hmap
    rw [Polynomial.natDegree_mul hf_ne' hw_ne] at hdeg
    have hlt := Polynomial.natDegree_derivative_lt (by omega : (mv2ToPolyY f).natDegree ≠ 0)
    omega
  have hndvd_poly : ∀ u : Polynomial ℂ, u ≠ 0 → ¬ (f ∣ polyToMv2 u) := by
    intro u hu ⟨w, hw⟩
    have hmap := congr_arg mv2ToPolyY hw
    rw [polyToMv2_comp_mv2ToPolyY, map_mul] at hmap
    have hu_ne : Polynomial.C u ≠ 0 := Polynomial.C_ne_zero.mpr hu
    have hw_ne : mv2ToPolyY w ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmap; exact hu_ne hmap
    have hf_ne' : mv2ToPolyY f ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmap; exact hu_ne hmap
    have hdeg := congr_arg Polynomial.natDegree hmap
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hf_ne' hw_ne] at hdeg
    omega
  -- Quotient derivation D_A : A → A induced by D₀(g) = ∂_x g ∂_y f - ∂_y g ∂_x f
  let D0 : MvPolynomial (Fin 2) ℂ → MvPolynomial (Fin 2) ℂ :=
    fun g ↦ pderiv 0 g * pderiv 1 f - pderiv 1 g * pderiv 0 f
  have hD0_add : ∀ g h, D0 (g + h) = D0 g + D0 h := fun g h ↦ by
    simp only [D0, map_add]; ring
  have hD0_mul : ∀ g h, D0 (g * h) = g * D0 h + h * D0 g := fun g h ↦ by
    simp only [D0, Derivation.leibniz]; ring
  have hD0_f : D0 f = 0 := by simp only [D0]; ring
  have hD0_mem : ∀ g ∈ I, mk (D0 g) = 0 := by
    intro g hg
    rw [Ideal.mem_span_singleton] at hg
    rcases hg with ⟨w, rfl⟩
    rw [hD0_mul, hD0_f, mul_zero, add_zero, map_mul, (hmk_zero f).mpr dvd_rfl, zero_mul]
  let DA : A → A := Quotient.lift (fun g ↦ mk (D0 g)) (fun g₁ g₂ hrel ↦ by
    have hsub : g₁ - g₂ ∈ I := Ideal.Quotient.eq.mp (Quotient.sound hrel)
    have h0 := hD0_mem (g₁ - g₂) hsub
    have hDsub : D0 (g₁ - g₂) = D0 g₁ - D0 g₂ := by
      simp only [D0, map_sub]; ring
    rw [hDsub, map_sub, sub_eq_zero] at h0
    exact h0)
  have hDA_mk : ∀ g, DA (mk g) = mk (D0 g) := fun _ ↦ rfl
  have hDA_add : ∀ x y : A, DA (x + y) = DA x + DA y := by
    intro x y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
    change DA (mk (g + h)) = DA (mk g) + DA (mk h)
    rw [hDA_mk, hDA_mk, hDA_mk, hD0_add, map_add]
  have hDA_mul : ∀ x y : A, DA (x * y) = x * DA y + y * DA x := by
    intro x y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
    change DA (mk (g * h)) = mk g * DA (mk h) + mk h * DA (mk g)
    rw [hDA_mk, hDA_mk, hDA_mk, hD0_mul, map_add, map_mul, map_mul]
  have hDA_zero : DA 0 = 0 := by
    change DA (mk 0) = 0; rw [hDA_mk]; simp [D0]
  have hDA_one : DA 1 = 0 := by
    change DA (mk 1) = 0; rw [hDA_mk]; simp [D0]
  -- Fraction field L = FractionRing A and scaled derivation D : L → L
  let L := FractionRing A
  let ι : A →+* L := algebraMap A L
  have hι_inj : Function.Injective ι := IsFractionRing.injective A L
  let δ : L := ι (mk (pderiv 1 f))
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have h1 : mk (pderiv 1 f) = 0 := hι_inj (by rwa [map_zero])
    exact hndvd_f1 ((hmk_zero _).mp h1)
  let D : L → L := fun z ↦
    let a := Classical.choose (IsLocalization.surj (nonZeroDivisors A) z)
    (ι a.2.1 * ι (DA a.1) - ι a.1 * ι (DA a.2.1)) / ((ι a.2.1) ^ 2 * δ)
  have hD_eq : ∀ (a : A) (b : nonZeroDivisors A),
      D (ι a / ι b.1) = (ι b.1 * ι (DA a) - ι a * ι (DA b.1)) / ((ι b.1) ^ 2 * δ) := by
    intro a b
    have hb_ne : ι b.1 ≠ 0 :=
      fun h0 ↦ nonZeroDivisors.ne_zero b.2 (hι_inj (by rwa [map_zero]))
    dsimp only [D]
    set p_ch := Classical.choose (IsLocalization.surj (nonZeroDivisors A) (ι a / ι b.1))
    have hp_spec : (ι a / ι b.1) * ι p_ch.2.1 = ι p_ch.1 :=
      Classical.choose_spec (IsLocalization.surj (nonZeroDivisors A) (ι a / ι b.1))
    have hb'_ne : ι p_ch.2.1 ≠ 0 :=
      fun h0 ↦ nonZeroDivisors.ne_zero p_ch.2.2 (hι_inj (by rwa [map_zero]))
    have hcross : a * p_ch.2.1 = p_ch.1 * b.1 := by
      apply hι_inj
      rw [map_mul, map_mul]
      have := congr_arg (· * ι b.1) hp_spec
      field_simp [hb_ne] at this
      linear_combination -this
    have hDcross : DA (a * p_ch.2.1) = DA (p_ch.1 * b.1) := congr_arg DA hcross
    rw [hDA_mul, hDA_mul] at hDcross
    have hDcrossL := congr_arg ι hDcross
    simp only [map_add, map_mul] at hDcrossL
    have hcrossL : ι a * ι p_ch.2.1 = ι p_ch.1 * ι b.1 := by
      rw [← map_mul, hcross, map_mul]
    field_simp [hb_ne, hb'_ne, hδ_ne]
    linear_combination
      ι p_ch.2.1 * ι b.1 * hDcrossL
      + (ι b.1 * ι (DA p_ch.2.1) + ι p_ch.2.1 * ι (DA b.1)) * hcrossL
  have hD_add : ∀ x y : L, D (x + y) = D x + D y := by
    intro x y
    obtain ⟨⟨a₁, b₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors A) x
    obtain ⟨⟨a₂, b₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors A) y
    have hb₁ : ι b₁.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero b₁.2 (hι_inj (by rwa [map_zero]))
    have hb₂ : ι b₂.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero b₂.2 (hι_inj (by rwa [map_zero]))
    have hx : x = ι a₁ / ι b₁.1 := (eq_div_iff hb₁).mpr h₁
    have hy : y = ι a₂ / ι b₂.1 := (eq_div_iff hb₂).mpr h₂
    have hxy : x + y = ι (a₁ * b₂.1 + a₂ * b₁.1) / ι (b₁ * b₂).1 := by
      rw [hx, hy, Submonoid.coe_mul, map_add, map_mul, map_mul, map_mul]
      field_simp [hb₁, hb₂]
    rw [hxy, hD_eq, hx, hy, hD_eq, hD_eq, Submonoid.coe_mul, hDA_add, hDA_mul, hDA_mul, hDA_mul]
    simp only [map_add, map_mul]
    field_simp [hb₁, hb₂, hδ_ne]
    ring
  have hD_mul : ∀ x y : L, D (x * y) = x * D y + y * D x := by
    intro x y
    obtain ⟨⟨a₁, b₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors A) x
    obtain ⟨⟨a₂, b₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors A) y
    have hb₁ : ι b₁.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero b₁.2 (hι_inj (by rwa [map_zero]))
    have hb₂ : ι b₂.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero b₂.2 (hι_inj (by rwa [map_zero]))
    have hx : x = ι a₁ / ι b₁.1 := (eq_div_iff hb₁).mpr h₁
    have hy : y = ι a₂ / ι b₂.1 := (eq_div_iff hb₂).mpr h₂
    have hxy : x * y = ι (a₁ * a₂) / ι (b₁ * b₂).1 := by
      rw [hx, hy, Submonoid.coe_mul, map_mul, map_mul]
      field_simp [hb₁, hb₂]
    rw [hxy, hD_eq, hx, hy, hD_eq, hD_eq, Submonoid.coe_mul, hDA_mul, hDA_mul]
    simp only [map_add, map_mul]
    field_simp [hb₁, hb₂, hδ_ne]
    ring
  have hD_zero : D 0 = 0 := by
    have h : (0 : L) = ι 0 / ι (1 : nonZeroDivisors A).1 := by simp
    rw [h, hD_eq, OneMemClass.coe_one, hDA_zero, hDA_one]; simp
  have hD_one : D 1 = 0 := by
    have h : (1 : L) = ι 1 / ι (1 : nonZeroDivisors A).1 := by simp
    rw [h, hD_eq, OneMemClass.coe_one, hDA_one]; simp
  have hD_pow : ∀ (x : L) (n : ℕ), D (x ^ n) = (n : L) * x ^ (n - 1) * D x := by
    intro x n
    induction n with
    | zero => simp [hD_one]
    | succ k ih =>
      rw [pow_succ, hD_mul, ih]
      cases k with
      | zero => simp [hD_one]
      | succ j =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [show x ^ (j + 1) = x ^ j * x from pow_succ x j]
        ring
  -- Check D(λ) = 0 where λ = ι (mk p) / ι (mk q)
  have hq_nzd : mk q ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ hq ((hmk_zero q).mp h0))
  let lam : L := ι (mk p) / ι (mk q)
  have hD_lam : D lam = 0 := by
    change D (ι (mk p) / ι (⟨mk q, hq_nzd⟩ : nonZeroDivisors A).1) = 0
    rw [hD_eq, hDA_mk, hDA_mk]
    have hnum : ι (mk q) * ι (mk (D0 p)) - ι (mk p) * ι (mk (D0 q)) = 0 := by
      rw [← map_mul ι, ← map_mul ι, ← map_sub ι, ← map_mul mk, ← map_mul mk, ← map_sub mk]
      have h0 : mk (q * D0 p - p * D0 q) = 0 := by
        rw [hmk_zero]
        convert hjac using 1
        dsimp only [D0]; ring
      rw [h0, map_zero]
    rw [hnum, zero_div]
  -- Embedding φ : Polynomial ℂ →+* L via u ↦ ι (mk (polyToMv2 u))
  let φ : Polynomial ℂ →+* L := ι.comp (mk.comp polyToMv2.toRingHom)
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ h
    have hsub : φ (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
    by_contra hne
    have hsub_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmk0 : mk (polyToMv2 (u₁ - u₂)) = 0 := hι_inj (by simpa [φ] using hsub)
    exact hndvd_poly (u₁ - u₂) hsub_ne ((hmk_zero _).mp hmk0)
  have hD_φ : ∀ u : Polynomial ℂ, D (φ u) = φ (Polynomial.derivative u) := by
    intro u
    have h1 : φ u = ι (mk (polyToMv2 u)) / ι (1 : nonZeroDivisors A).1 := by simp [φ]
    rw [h1, hD_eq, hDA_mk, hDA_one]
    have hD0u : D0 (polyToMv2 u) = polyToMv2 (Polynomial.derivative u) * pderiv 1 f := by
      simp only [D0, polyToMv2_pderiv0, polyToMv2_pderiv1, zero_mul, sub_zero]
    rw [hD0u, map_mul, map_mul]
    simp only [OneMemClass.coe_one, map_one, one_mul, map_zero, mul_zero, sub_zero, one_pow]
    exact mul_div_cancel_right₀ _ hδ_ne
  -- Show λ is algebraic over `φ(Polynomial ℂ)`, i.e., there exists a nonzero polynomial over `ℂ[x]`
  -- vanishing at `λ`. Since `L = Frac(A)` and `y = ι (mk (X 1))` is algebraic over `K = Frac(ℂ[x])`,
  -- we lift `φ` to `K = RatFunc ℂ →+* L` and show `L` is finite-dimensional over `K`!
  let K := FractionRing (Polynomial ℂ)
  let ψ : K →+* L := IsLocalization.lift (M := nonZeroDivisors (Polynomial ℂ)) (g := φ)
    (fun y ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦
      nonZeroDivisors.ne_zero y.2 (hφ_inj (by rwa [map_zero]))))
  letI : Algebra K L := ψ.toAlgebra
  have hψ_alg : ∀ u : Polynomial ℂ,
      algebraMap K L (algebraMap (Polynomial ℂ) K u) = φ u := fun u ↦ by
    change ψ (algebraMap (Polynomial ℂ) K u) = φ u
    exact IsLocalization.lift_eq _ u
  -- Show `yL = ι (mk (X 1))` is integral over `K` using `mv2ToPolyY f`
  let yL : L := ι (mk (X (1 : Fin 2)))
  have hy_int : IsIntegral K yL := by
    let P_f : Polynomial K := (mv2ToPolyY f).map (algebraMap (Polynomial ℂ) K)
    have hPf_ne : P_f ≠ 0 := by
      intro h0
      have hlc : (mv2ToPolyY f).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by
          rw [h, Polynomial.natDegree_zero] at hfy_deg; omega)
      have hc := congr_arg (fun Q : Polynomial K ↦ Q.coeff (mv2ToPolyY f).natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hlc (IsFractionRing.injective (Polynomial ℂ) K (by rwa [map_zero]))
    have hPf_eval : Polynomial.aeval yL P_f = 0 := by
      have hcomp : Polynomial.aeval yL P_f =
          ι (mk (Polynomial.aeval (X (1 : Fin 2)) ((mv2ToPolyY f).map polyToMv2.toRingHom))) := by
        dsimp only [P_f]
        induction (mv2ToPolyY f) using Polynomial.induction_on' with
        | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
        | monomial n u =>
          simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, hψ_alg,
            map_mul, map_pow]
          rfl
      rw [hcomp, mv2ToPolyY_eval₂, (hmk_zero f).mpr dvd_rfl, map_zero]
    exact isIntegral_iff_exists_monic_aeval_eq_zero.mpr
      ⟨Polynomial.C P_f.leadingCoeff⁻¹ * P_f,
        Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
          (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hPf_ne)),
        by rw [map_mul, hPf_eval, mul_zero]⟩
  -- Every element of `A` lies in `Algebra.adjoin K {yL}`, which is a finite-dimensional K-subalgebra,
  -- hence a field! Therefore `lam = ι (mk p) / ι (mk q)` lies in `Algebra.adjoin K {yL}` and is
  -- integral over `K`!
  let S : Subalgebra K L := Algebra.adjoin K {yL}
  haveI hS_fin : Module.Finite K S :=
    Algebra.finite_adjoin_simple_of_isIntegral hy_int
  have hmk_mem_S : ∀ g : MvPolynomial (Fin 2) ℂ, ι (mk g) ∈ S := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      have hc : ι (mk (C c)) = algebraMap K L (algebraMap (Polynomial ℂ) K (Polynomial.C c)) := by
        rw [hψ_alg]; simp [φ, polyToMv2]
      rw [hc]; exact S.algebraMap_mem _
    | add a b ha hb =>
      rw [map_add, map_add]; exact S.add_mem ha hb
    | mul_X a j ha =>
      rw [map_mul, map_mul]
      refine S.mul_mem ha ?_
      fin_cases j
      · have hx : ι (mk (X 0)) = algebraMap K L (algebraMap (Polynomial ℂ) K Polynomial.X) := by
          rw [hψ_alg]; simp [φ, polyToMv2]
        rw [hx]; exact S.algebraMap_mem _
      · exact Algebra.subset_adjoin rfl
  have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact S.zero_mem
    · have hint : IsIntegral K (⟨x, hx⟩ : S) := IsIntegral.of_finite K ⟨x, hx⟩
      have hintL : IsIntegral K x := by
        simpa using hint.map S.val
      -- Use minimal polynomial of x over K: x * (...) = -a_0 ≠ 0
      set μx := minpoly K x
      have hμ_irred : Irreducible μx := minpoly.irreducible hintL
      have ha0 : μx.coeff 0 ≠ 0 := by
        intro h0
        have hX_dvd : Polynomial.X ∣ μx := Polynomial.X_dvd_iff.mpr h0
        rcases hX_dvd with ⟨Q, hQ⟩
        have hQ_unit : IsUnit Q := (hμ_irred.isUnit_or_isUnit hQ).resolve_left
          (Polynomial.irreducible_X.not_isUnit)
        have hdeg1 : μx.natDegree = 1 := by
          have hQ0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQ_unit
          have hQne : Q ≠ 0 := hQ_unit.ne_zero
          rw [hQ, Polynomial.natDegree_mul Polynomial.X_ne_zero hQne, Polynomial.natDegree_X, hQ0]
        have hμ_eq : μx = Polynomial.X := by
          have hmon : μx.Monic := minpoly.monic hintL
          rw [hQ, Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
            one_mul] at hmon
          have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon
            (Polynomial.natDegree_eq_zero_of_isUnit hQ_unit)
          rw [hQ, hQ1, mul_one]
        have h0' : Polynomial.aeval x μx = 0 := minpoly.aeval K x
        rw [hμ_eq, Polynomial.aeval_X] at h0'
        exact hx0 h0'
      have hsum : ∑ i ∈ Finset.range (μx.natDegree + 1),
          algebraMap K L (μx.coeff i) * x ^ i = 0 := by
        simpa [Polynomial.aeval_eq_sum_range] using minpoly.aeval K x
      rw [Finset.sum_range_succ'] at hsum
      simp only [pow_zero, mul_one] at hsum
      have hfactor : x * (∑ i ∈ Finset.range μx.natDegree,
          algebraMap K L (μx.coeff (i + 1)) * x ^ i) = -(algebraMap K L (μx.coeff 0)) := by
        have hpull : x * (∑ i ∈ Finset.range μx.natDegree,
            algebraMap K L (μx.coeff (i + 1)) * x ^ i) =
            ∑ i ∈ Finset.range μx.natDegree,
              algebraMap K L (μx.coeff (i + 1)) * x ^ (i + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ]; ring
        rw [hpull]; linear_combination hsum
      have ha0_L : algebraMap K L (μx.coeff 0) ≠ 0 :=
        fun h ↦ ha0 ((RingHom.injective (algebraMap K L)) (by rwa [map_zero]))
      have hinv_eq : x⁻¹ = -(algebraMap K L (μx.coeff 0)⁻¹) *
          (∑ i ∈ Finset.range μx.natDegree, algebraMap K L (μx.coeff (i + 1)) * x ^ i) := by
        apply mul_left_cancel₀ hx0
        rw [mul_inv_cancel₀ hx0]
        calc (1 : L) = -(algebraMap K L (μx.coeff 0)⁻¹) * (-(algebraMap K L (μx.coeff 0))) := by
              rw [neg_mul_neg, ← map_mul, inv_mul_cancel₀ ha0, map_one]
          _ = -(algebraMap K L (μx.coeff 0)⁻¹) * (x * ∑ i ∈ Finset.range μx.natDegree,
                algebraMap K L (μx.coeff (i + 1)) * x ^ i) := by rw [← hfactor]
          _ = x * (-(algebraMap K L (μx.coeff 0)⁻¹) *
                ∑ i ∈ Finset.range μx.natDegree, algebraMap K L (μx.coeff (i + 1)) * x ^ i) := by
              ring
      rw [hinv_eq]
      refine S.mul_mem (S.neg_mem (S.algebraMap_mem _)) (S.sum_mem fun i _ ↦ ?_)
      exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hx i)
  have hlam_mem : lam ∈ S := by
    rw [show lam = ι (mk p) * (ι (mk q))⁻¹ from div_eq_mul_inv _ _]
    exact S.mul_mem (hmk_mem_S p) (hS_inv _ (hmk_mem_S q))
  have hlam_int : IsIntegral K lam := by
    have := IsIntegral.of_finite K (⟨lam, hlam_mem⟩ : S)
    simpa using this.map S.val
  -- Differentiate `minpoly K lam` at `lam`!
  set μ := minpoly K lam
  have hμ_monic : μ.Monic := minpoly.monic hlam_int
  have hμ_eval : Polynomial.aeval lam μ = 0 := minpoly.aeval K lam
  -- First show `D` maps `ψ(K)` into `ψ(K)` via rational derivative
  have hD_K : ∀ r : K, ∃ r' : K, D (algebraMap K L r) = algebraMap K L r' ∧
      (r' = 0 → ∃ c : ℂ, r = algebraMap (Polynomial ℂ) K (Polynomial.C c)) := by
    intro r
    obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) r
    have hv_ne : v.1 ≠ 0 := nonZeroDivisors.ne_zero v.2
    have hφv : φ v.1 ≠ 0 := fun h0 ↦ hv_ne (hφ_inj (by rwa [map_zero]))
    have hr : r = algebraMap (Polynomial ℂ) K u / algebraMap (Polynomial ℂ) K v.1 := by
      have hvK : algebraMap (Polynomial ℂ) K v.1 ≠ 0 :=
        fun h0 ↦ hv_ne (IsFractionRing.injective (Polynomial ℂ) K (by rwa [map_zero]))
      exact (eq_div_iff hvK).mpr huv
    let r' : K := (algebraMap (Polynomial ℂ) K (Polynomial.derivative u * v.1 -
        u * Polynomial.derivative v.1)) / (algebraMap (Polynomial ℂ) K v.1) ^ 2
    refine ⟨r', ?_, ?_⟩
    · have hL_eq : algebraMap K L r = φ u / φ v.1 := by
        rw [hr, map_div₀, hψ_alg, hψ_alg]
      have hL_r' : algebraMap K L r' =
          (φ (Polynomial.derivative u) * φ v.1 - φ u * φ (Polynomial.derivative v.1)) /
            (φ v.1) ^ 2 := by
        dsimp only [r']
        rw [map_div₀, map_pow, hψ_alg, hψ_alg, map_sub, map_mul, map_mul]
      rw [hL_r']
      have hprod : D (algebraMap K L r * φ v.1) = D (φ u) := by
        rw [hL_eq, div_mul_cancel₀ _ hφv]
      rw [hD_mul, hD_φ, hD_φ] at hprod
      rw [hL_eq] at hprod
      field_simp [hφv] at hprod ⊢
      linear_combination hprod
    · intro hr'0
      have hvK : algebraMap (Polynomial ℂ) K v.1 ≠ 0 :=
        fun h0 ↦ hv_ne (IsFractionRing.injective (Polynomial ℂ) K (by rwa [map_zero]))
      have hnum0 : algebraMap (Polynomial ℂ) K
          (Polynomial.derivative u * v.1 - u * Polynomial.derivative v.1) = 0 := by
        dsimp only [r'] at hr'0
        exact (div_eq_zero_iff.mp hr'0).resolve_right (pow_ne_zero 2 hvK)
      have hpoly0 : Polynomial.derivative u * v.1 = u * Polynomial.derivative v.1 :=
        sub_eq_zero.mp (IsFractionRing.injective (Polynomial ℂ) K (by rwa [map_zero]))
      obtain ⟨c, hc⟩ := poly_const_of_deriv_ratio_zero hv_ne hpoly0
      refine ⟨c, ?_⟩
      rw [hr, hc, map_mul, mul_div_cancel_right₀ _ hvK]
  choose derivK hderivK_eq hderivK_zero using hD_K
  -- Build the polynomial `μ_D = ∑_{j < deg μ} derivK (μ.coeff j) * X^j` of degree < deg μ
  let μD : Polynomial K := ∑ j ∈ Finset.range μ.natDegree,
    Polynomial.monomial j (derivK (μ.coeff j))
  have hμD_eval : Polynomial.aeval lam μD = 0 := by
    have h0 : D (Polynomial.aeval lam μ) = 0 := by rw [hμ_eval, hD_zero]
    rw [Polynomial.aeval_eq_sum_range] at h0
    have hD_sum : ∀ s : Finset ℕ, ∀ F_ : ℕ → L, D (∑ j ∈ s, F_ j) = ∑ j ∈ s, D (F_ j) := by
      intro s F_
      induction s using Finset.induction_on with
      | empty => simp [hD_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, hD_add, ih, Finset.sum_insert ha]
    rw [hD_sum, Finset.sum_range_succ] at h0
    have htop : D (algebraMap K L (μ.coeff μ.natDegree) * lam ^ μ.natDegree) = 0 := by
      rw [hμ_monic.coeff_natDegree, map_one, one_mul, hD_pow, hD_lam, mul_zero]
    rw [htop, add_zero] at h0
    have hterm : ∀ j ∈ Finset.range μ.natDegree,
        D (algebraMap K L (μ.coeff j) * lam ^ j) = algebraMap K L (derivK (μ.coeff j)) * lam ^ j := by
      intro j _
      rw [hD_mul, hD_pow, hD_lam, mul_zero, mul_zero, zero_add, hderivK_eq, mul_comm]
    rw [Finset.sum_congr rfl hterm] at h0
    simpa [μD, map_sum, Polynomial.aeval_monomial] using h0
  have hμD_zero : μD = 0 := by
    by_contra hne
    have hdeg_lt : μD.natDegree < μ.natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨minpoly.natDegree_pos hlam_int, fun j hj ↦ ?_⟩
      exact lt_of_le_of_lt Polynomial.natDegree_monomial_le (Finset.mem_range.mp hj)
    have hdvd := minpoly.dvd K lam hμD_eval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    omega
  have hcoeff_const : ∀ j < μ.natDegree,
      ∃ c : ℂ, μ.coeff j = algebraMap (Polynomial ℂ) K (Polynomial.C c) := by
    intro j hj
    have hcj : μD.coeff j = 0 := by rw [hμD_zero, Polynomial.coeff_zero]
    have hcj_eq : μD.coeff j = derivK (μ.coeff j) := by
      simp only [μD, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    rw [hcj_eq] at hcj
    exact hderivK_zero (μ.coeff j) hcj
  -- Build the constant-coefficient polynomial `μC : Polynomial ℂ` whose image in `K[T]` is `μ`
  let coeffC : ℕ → ℂ := fun j ↦
    if hj : j < μ.natDegree then Classical.choose (hcoeff_const j hj)
    else if j = μ.natDegree then 1 else 0
  let μC : Polynomial ℂ := ∑ j ∈ Finset.range (μ.natDegree + 1), Polynomial.monomial j (coeffC j)
  have hμC_map : μC.map ((algebraMap (Polynomial ℂ) K).comp Polynomial.C) = μ := by
    ext j
    rw [Polynomial.coeff_map]
    simp only [μC, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hlt : j < μ.natDegree
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, coeffC, hlt, ↓reduceDIte, RingHom.comp_apply]
        exact (Classical.choose_spec (hcoeff_const j hlt)).symm
      · intro i _ hij; simp [hij]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · by_cases heq : j = μ.natDegree
      · subst heq
        rw [Finset.sum_eq_single μ.natDegree]
        · simp only [↓reduceIte, coeffC, lt_irrefl, ↓reduceDIte, map_one]
          exact hμ_monic.coeff_natDegree.symm
        · intro i _ hij; simp [hij]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hgt : μ.natDegree < j := by omega
        rw [Finset.sum_eq_zero, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        intro i hi
        have hi_lt : i < μ.natDegree + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hμC_deg : μC.natDegree = μ.natDegree := by
    have hinj : Function.Injective ((algebraMap (Polynomial ℂ) K).comp Polynomial.C) :=
      (IsFractionRing.injective (Polynomial ℂ) K).comp Polynomial.C_injective
    rw [← hμC_map, Polynomial.natDegree_map_eq_of_injective hinj]
  have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos hlam_int
  -- Since `ℂ` is algebraically closed, `μC` splits completely, so `μC(lam) = 0` forces `lam ∈ ℂ`
  let ιC : ℂ →+* L := (algebraMap K L).comp ((algebraMap (Polynomial ℂ) K).comp Polynomial.C)
  have hμC_eval : Polynomial.eval₂ ιC lam μC = 0 := by
    have h1 : Polynomial.eval₂ ιC lam μC = Polynomial.aeval lam μ := by
      rw [← hμC_map, Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [h1, hμ_eval]
  -- Strong induction on degree of any nonzero `P : Polynomial ℂ` with `eval₂ ιC lam P = 0`
  have hroot_C : ∀ (n : ℕ) (P : Polynomial ℂ), P ≠ 0 → P.natDegree ≤ n →
      Polynomial.eval₂ ιC lam P = 0 → ∃ c : ℂ, lam = ιC c := by
    intro n
    induction n with
    | zero =>
      intro P hP0 hdeg hev
      have hdeg0 : P.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hP0 hev
      rw [Polynomial.eval₂_C] at hev
      have hc0 : P.coeff 0 = 0 :=
        (RingHom.injective ιC) (by rwa [map_zero])
      exact absurd (by rw [hc0, map_zero]) hP0
    | succ k ih =>
      intro P hP0 hdeg hev
      by_cases h0 : P.natDegree = 0
      · have := ih P hP0 (by omega) hev; exact this
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (by
          intro hd
          have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd)
          omega)
        obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hc
        rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
          Polynomial.eval₂_C] at hev
        rcases mul_eq_zero.mp hev with hlam_c | hQ_ev
        · exact ⟨c, sub_eq_zero.mp hlam_c⟩
        · have hQ_ne : Q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hQ; exact hP0 hQ
          have hQ_deg : Q.natDegree ≤ k := by
            have := congr_arg Polynomial.natDegree hQ
            rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hQ_ne,
              Polynomial.natDegree_X_sub_C] at this
            omega
          exact ih Q hQ_ne hQ_deg hQ_ev
  have hμC_ne : μC ≠ 0 := fun h ↦ by
    rw [h, Polynomial.natDegree_zero] at hμC_deg; omega
  obtain ⟨c, hc⟩ := hroot_C μC.natDegree μC hμC_ne le_rfl hμC_eval
  -- Unpack `lam = ιC c` back to `f ∣ (p - C c * q)`
  refine ⟨c, ?_⟩
  rw [← hmk_zero]
  apply hι_inj
  rw [map_zero, map_sub, map_mul, map_sub, map_mul]
  have hιC_eq : ιC c = ι (mk (C c)) := by
    simp only [ιC, RingHom.comp_apply, hψ_alg, φ, polyToMv2, Polynomial.aeval_C, algebraMap_eq]
    rfl
  rw [hιC_eq] at hc
  have hq_neL : ι (mk q) ≠ 0 := fun h0 ↦ hq ((hmk_zero q).mp (hι_inj (by rwa [map_zero])))
  have hmul : ι (mk p) = ι (mk (C c)) * ι (mk q) := (div_eq_iff hq_neL).mp hc
  exact sub_eq_zero.mpr hmul

/-- Coordinate-swap automorphism `(X 0 ↔ X 1)` on `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def swapMv2 : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)

lemma swapMv2_pderiv (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ) :
    pderiv (Equiv.swap (0 : Fin 2) 1 i) (swapMv2 P) = swapMv2 (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [swapMv2]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul swapMv2, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ha]
    have hX : swapMv2 (X j) = X (Equiv.swap (0 : Fin 2) 1 j) := by
      simp [swapMv2, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [hX]
    by_cases hij : i = j
    · subst hij; simp [pderiv_X_self]
    · have hne : Equiv.swap (0 : Fin 2) 1 i ≠ Equiv.swap (0 : Fin 2) 1 j :=
        (Equiv.swap (0 : Fin 2) 1).injective.ne hij
      simp [pderiv_X, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_of_ne (Ne.symm hne)]

/-- **Unconditional 2-Variable Constant-Residue Theorem**:
If `f ∈ ℂ[x, y]` is irreducible, `f ∤ q`, and
`f ∣ ((q ∂_x p - p ∂_x q) ∂_y f - (q ∂_y p - p ∂_y q) ∂_x f)`, then `∃ c : ℂ, f ∣ (p - C c * q)`. -/
theorem exists_const_sub_mul_dvd_of_jacobian_dvd {f p q : MvPolynomial (Fin 2) ℂ}
    (hf : Irreducible f) (hq : ¬ (f ∣ q))
    (hjac : f ∣ ((q * pderiv 0 p - p * pderiv 0 q) * pderiv 1 f -
                 (q * pderiv 1 p - p * pderiv 1 q) * pderiv 0 f)) :
    ∃ c : ℂ, f ∣ (p - C c * q) := by
  by_cases hf1 : pderiv 1 f ≠ 0
  · exact exists_const_sub_mul_dvd_of_jacobian_dvd_of_pderiv1_ne hf hf1 hq hjac
  · push Not at hf1
    have hf0 : pderiv 0 f ≠ 0 := by
      intro hf0
      -- If both partial derivatives vanish, f is constant, contradicting Irreducible f
      have hconst : f = C (f.coeff 0) := by
        ext e
        by_cases he : e = 0
        · subst he; simp
        · rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm he)]
          have hpos : 0 < e 0 ∨ 0 < e 1 := by
            by_contra hnot; push Not at hnot
            apply he; ext i; fin_cases i <;> simp <;> omega
          rcases hpos with h0 | h1
          · have hc := congr_arg (fun P : MvPolynomial (Fin 2) ℂ ↦ P.coeff (e - Finsupp.single 0 1)) hf0
            rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
            have hadd : e - Finsupp.single 0 1 + Finsupp.single 0 1 = e := by
              ext i; fin_cases i <;> simp <;> omega
            rw [hadd] at hc
            have hne : (((e - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 : ℕ) : ℂ) + 1 ≠ 0 := by
              have h1 : (e - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 + 1 = e 0 := by simp; omega
              exact_mod_cast (show (e - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 + 1 ≠ 0 by omega)
            exact (mul_eq_zero.mp hc).resolve_right hne
          · have hc := congr_arg (fun P : MvPolynomial (Fin 2) ℂ ↦ P.coeff (e - Finsupp.single 1 1)) hf1
            rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
            have hadd : e - Finsupp.single 1 1 + Finsupp.single 1 1 = e := by
              ext i; fin_cases i <;> simp <;> omega
            rw [hadd] at hc
            have hne : (((e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 : ℕ) : ℂ) + 1 ≠ 0 := by
              have h1' : (e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 + 1 = e 1 := by simp; omega
              exact_mod_cast (show (e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 + 1 ≠ 0 by omega)
            exact (mul_eq_zero.mp hc).resolve_right hne
      have hne0 : f.coeff 0 ≠ 0 := fun h ↦ hf.ne_zero (by rw [hconst, h, map_zero])
      exact hf.not_isUnit (by rw [hconst]; exact (isUnit_iff_ne_zero.mpr hne0).map C)
    -- Apply `swapMv2` to swap `0 ↔ 1`
    have hf_sw : Irreducible (swapMv2 f) :=
      (MulEquiv.irreducible_iff swapMv2.toMulEquiv).mpr hf
    have hf1_sw : pderiv 1 (swapMv2 f) ≠ 0 := by
      have h := swapMv2_pderiv 0 f
      simp only [Equiv.swap_apply_left] at h
      rw [h]
      intro h0
      exact hf0 (swapMv2.injective (by rwa [map_zero]))
    have hq_sw : ¬ (swapMv2 f ∣ swapMv2 q) := by
      rintro ⟨w, hw⟩
      exact hq ⟨swapMv2.symm w, by
        have := congr_arg swapMv2.symm hw
        simpa using this⟩
    have hjac_sw : swapMv2 f ∣
        ((swapMv2 q * pderiv 0 (swapMv2 p) - swapMv2 p * pderiv 0 (swapMv2 q)) *
            pderiv 1 (swapMv2 f) -
         (swapMv2 q * pderiv 1 (swapMv2 p) - swapMv2 p * pderiv 1 (swapMv2 q)) *
            pderiv 0 (swapMv2 f)) := by
      have h0 := fun g ↦ swapMv2_pderiv 1 g
      have h1 := fun g ↦ swapMv2_pderiv 0 g
      simp only [Equiv.swap_apply_right, Equiv.swap_apply_left] at h0 h1
      rw [h0 p, h0 q, h0 f, h1 p, h1 q, h1 f]
      rcases hjac with ⟨w, hw⟩
      refine ⟨-(swapMv2 w), ?_⟩
      have hmap := congr_arg swapMv2 hw
      simp only [map_sub, map_mul] at hmap
      linear_combination -hmap
    obtain ⟨c, w, hw⟩ :=
      exists_const_sub_mul_dvd_of_jacobian_dvd_of_pderiv1_ne hf_sw hf1_sw hq_sw hjac_sw
    refine ⟨c, swapMv2.symm w, ?_⟩
    have hback := congr_arg swapMv2.symm hw
    simp only [map_sub, map_mul, AlgEquiv.symm_apply_apply] at hback
    have hCc : swapMv2.symm (C c) = C c := by
      rw [← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
    rw [hCc] at hback
    exact hback


end LogarithmicRigidity
