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

private lemma isHomogeneous_pderiv_fin3 {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (s : Fin 3) : (pderiv s P).IsHomogeneous (d - 1) := by
  intro e he
  rw [coeff_pderiv] at he
  have hne : P.coeff (e + Finsupp.single s 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
  have hwt := hP hne
  rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)] at hwt
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hwt
  omega

private lemma eq_C_of_isUnit_mvPoly {σ : Type*} {u : MvPolynomial σ ℂ} (hu : IsUnit u) :
    u.coeff 0 ≠ 0 ∧ u = C (u.coeff 0) := by
  have h := MvPolynomial.isUnit_iff.mp hu
  refine ⟨h.1.ne_zero, ?_⟩
  ext e
  rw [coeff_C]
  by_cases he : e = 0
  · subst he; simp
  · simp only [he, ↓reduceIte]
    exact IsNilpotent.eq_zero (h.2 e he)

private lemma prime_X_fin3 (i : Fin 3) : Prime (X i : MvPolynomial (Fin 3) ℂ) :=
  MvPolynomial.prime_X i

private lemma eq_zero_of_homog_dvd_lt {dA dB : ℕ} {A B : MvPolynomial (Fin 3) ℂ}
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
    simp [Finsupp.degree, Finsupp.weight_apply]
  have hwt_sum : ∀ e : Fin 3 →₀ ℕ, Finsupp.weight (1 : Fin 3 → ℕ) e = e 0 + e 1 + e 2 := fun e ↦ by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
    simp
  have hw_hom_ne : homogeneousComponent n₀ w ≠ 0 := by
    intro h0
    have hc := congr_arg (MvPolynomial.coeff e₀) h0
    rw [coeff_homogeneousComponent, hdeg_eq, hwt_sum, ite_eq_left.mpr (fun h ↦ absurd rfl h),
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
  fin_cases a <;> fin_cases b <;> dsimp only [HomogOneForm.comp]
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
      -hcancel
      + Q * Fhat * hd_a_Rb
      - Q * Fhat * hd_b_Ra
      - Fhat * pderiv a Q * hRb
      + Fhat * pderiv b Q * hRa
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
    · simp [mv2ToPolyY, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    · simp [mv2ToPolyY, pderiv_X_self, add_comm]

lemma polyToMv2_pderiv0 (u : Polynomial ℂ) :
    pderiv 0 (polyToMv2 u) = polyToMv2 (Polynomial.derivative u) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    simp only [polyToMv2, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      Polynomial.algebraMap_eq, algebraMap_eq]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero, Derivation.leibniz_pow, pderiv_X_self,
      mul_one]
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
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, mul_zero, mul_zero]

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
  have hI_prime : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf_prime
  let A := MvPolynomial (Fin 2) ℂ ⧸ I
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
    have hpd0 : pderiv 1 f = 0 := by
      have := congr_arg (fun P : Polynomial (Polynomial ℂ) ↦ Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) (P.map polyToMv2.toRingHom))
        hderiv0
      simpa [mv2ToPolyY_eval₂] using this
    exact hf1 hpd0
  have hndvd_f1 : ¬ (f ∣ pderiv 1 f) := by
    rintro ⟨w, hw⟩
    have hmap := congr_arg mv2ToPolyY hw
    rw [mv2ToPolyY_pderiv1, map_mul] at hmap
    have hd_ne : Polynomial.derivative (mv2ToPolyY f) ≠ 0 := by
      intro h0
      have := congr_arg (fun P : Polynomial (Polynomial ℂ) ↦ Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) (P.map polyToMv2.toRingHom)) h0
      rw [← mv2ToPolyY_pderiv1, mv2ToPolyY_eval₂] at this
      exact hf1 (by simpa using this)
    have hw_ne : mv2ToPolyY w ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmap; exact hd_ne hmap
    have hf_ne' : mv2ToPolyY f ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmap; exact hd_ne hmap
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
    have hsub : g₁ - g₂ ∈ I := Submodule.quotientRel_def.mp hrel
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
    rw [h, hD_eq, hDA_zero, hDA_one]; simp
  have hD_one : D 1 = 0 := by
    have h : (1 : L) = ι 1 / ι (1 : nonZeroDivisors A).1 := by simp
    rw [h, hD_eq, hDA_one]; simp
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
      rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, ← map_mul, ← map_sub]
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
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha]
    have hX : swapMv2 (X j) = X (Equiv.swap (0 : Fin 2) 1 j) := by
      simp [swapMv2, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [hX]
    by_cases hij : i = j
    · subst hij; simp [pderiv_X_self]
    · have hne : Equiv.swap (0 : Fin 2) 1 i ≠ Equiv.swap (0 : Fin 2) 1 j :=
        (Equiv.swap (0 : Fin 2) 1).injective.ne hij
      simp [pderiv_X_of_ne hij, pderiv_X_of_ne hne]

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
          · have hc := congr_arg (MvPolynomial.coeff (e - Finsupp.single 0 1)) hf0
            rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
            have hadd : e - Finsupp.single 0 1 + Finsupp.single 0 1 = e := by
              ext i; fin_cases i <;> simp <;> omega
            rw [hadd] at hc
            have hne : ((e - Finsupp.single 0 1) 0 : ℂ) + 1 ≠ 0 := by
              have : (e - Finsupp.single 0 1) 0 + 1 = e 0 := by simp; omega
              exact_mod_cast (show (e - Finsupp.single 0 1) 0 + 1 ≠ 0 by omega)
            exact (mul_eq_zero.mp hc).resolve_right hne
          · have hc := congr_arg (MvPolynomial.coeff (e - Finsupp.single 1 1)) hf1
            rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc
            have hadd : e - Finsupp.single 1 1 + Finsupp.single 1 1 = e := by
              ext i; fin_cases i <;> simp <;> omega
            rw [hadd] at hc
            have hne : ((e - Finsupp.single 1 1) 1 : ℂ) + 1 ≠ 0 := by
              exact_mod_cast (show (e - Finsupp.single 1 1) 1 + 1 ≠ 0 by omega)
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

/-! ## 3. Homogeneous 3-Variable Lift and Full Deduction of `ω.IsLogarithmic` -/

/-- Dehomogenization of `ℂ[X, Y, Z]` at `X_2 = 1` into `ℂ[x, y]`. -/
noncomputable def dehomogZ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![X 0, X 1, 1]

lemma dehomogZ_pderiv0 (P : MvPolynomial (Fin 3) ℂ) :
    dehomogZ (pderiv 0 P) = pderiv 0 (dehomogZ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogZ]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha]
    fin_cases j <;> simp [dehomogZ, pderiv_X_self, pderiv_X_of_ne]

lemma dehomogZ_pderiv1 (P : MvPolynomial (Fin 3) ℂ) :
    dehomogZ (pderiv 1 P) = pderiv 1 (dehomogZ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogZ]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha]
    fin_cases j <;> simp [dehomogZ, pderiv_X_self, pderiv_X_of_ne]

/-- Homogenization of `f ∈ ℂ[x, y]` of degree `≤ d` into `ℂ[X, Y, Z]`. -/
noncomputable def homogC3 (d : ℕ) (f : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ e ∈ f.support,
    monomial
      (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (d - (e 0 + e 1)))
      (f.coeff e)

lemma homogC3_isHomogeneous (d : ℕ) (f : MvPolynomial (Fin 2) ℂ) (hdeg : f.totalDegree ≤ d) :
    (homogC3 d f).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have he_le : e 0 + e 1 ≤ d := by
    have h1 : e.sum (fun _ n ↦ n) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
    have hsum : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  refine isHomogeneous_monomial _ _ ?_
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_three, Pi.one_apply, smul_eq_mul, mul_one,
    Finsupp.add_apply, Finsupp.single_apply]
  omega

lemma dehomogZ_homogC3 (d : ℕ) (f : MvPolynomial (Fin 2) ℂ) :
    dehomogZ (homogC3 d f) = f := by
  unfold homogC3
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [dehomogZ, aeval_monomial, algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, add_zero, zero_add]
  have hmon : monomial e (f.coeff e) = C (f.coeff e) * (X 0 ^ e 0 * X 1 ^ e 1) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  exact hmon.symm

lemma coeff_dehomogZ_of_homog {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (a b : ℕ) :
    (dehomogZ P).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      if a + b ≤ d then
        P.coeff (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 (d - (a + b)))
      else 0 := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
  have hterm : ∀ e ∈ P.support,
      (dehomogZ (monomial e (P.coeff e))).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        if e 0 = a ∧ e 1 = b then P.coeff e else 0 := by
    intro e _
    have hde : dehomogZ (monomial e (P.coeff e)) =
        monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (P.coeff e) := by
      simp only [dehomogZ, aeval_monomial, algebraMap_eq]
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_pow, mul_one]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero, add_zero, zero_add]
    rw [hde, coeff_monomial]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h1
      have h1' := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1
      simp at h0 h1'; exact ⟨h0, h1'⟩
    · exfalso; apply h1
      ext i; fin_cases i <;> simp [h2.1, h2.2]
    · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hle : a + b ≤ d
  · simp only [hle, ↓reduceIte]
    set e₀ : Fin 3 →₀ ℕ :=
      Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 (d - (a + b))
    by_cases hmem : e₀ ∈ P.support
    · rw [Finset.sum_eq_single e₀]
      · simp [e₀]
      · intro e he hne
        have he_sum : e 0 + e 1 + e 2 = d := by
          have hwt := hP (mem_support_iff.mp he)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hwt
          simpa using hwt
        split_ifs with hab
        · exfalso; apply hne
          ext i; fin_cases i <;> simp [e₀, hab.1, hab.2] <;> omega
        · rfl
      · intro hnot; exact absurd hmem hnot
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have he_sum : e 0 + e 1 + e 2 = d := by
        have hwt := hP (mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hwt
        simpa using hwt
      split_ifs with hab
      · exfalso; apply hmem
        have heq : e = e₀ := by ext i; fin_cases i <;> simp [e₀, hab.1, hab.2] <;> omega
        rwa [← heq]
      · rfl
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he_sum : e 0 + e 1 + e 2 = d := by
      have hwt := hP (mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hwt
      simpa using hwt
    split_ifs with hab
    · omega
    · rfl

lemma homogC3_dehomogZ {d : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) :
    homogC3 d (dehomogZ P) = P := by
  ext e
  unfold homogC3
  rw [coeff_sum]
  by_cases hsum : e 0 + e 1 + e 2 = d
  · set e2 : Fin 2 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)
    have hcoeff : (dehomogZ P).coeff e2 = P.coeff e := by
      rw [coeff_dehomogZ_of_homog hP (e 0) (e 1), if_pos (by omega)]
      congr 1; ext i; fin_cases i <;> simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] <;> omega
    by_cases hmem : e2 ∈ (dehomogZ P).support
    · rw [Finset.sum_eq_single e2]
      · rw [coeff_monomial]
        have heq : Finsupp.single (0 : Fin 3) (e2 0) + Finsupp.single 1 (e2 1) +
            Finsupp.single 2 (d - (e2 0 + e2 1)) = e := by
          ext i; fin_cases i <;> simp [e2] <;> omega
        rw [heq]; simp only [↓reduceIte, hcoeff]
      · intro b _ hne
        rw [coeff_monomial]
        have hne' : Finsupp.single (0 : Fin 3) (b 0) + Finsupp.single 1 (b 1) +
            Finsupp.single 2 (d - (b 0 + b 1)) ≠ e := by
          intro hEq; apply hne
          have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) hEq
          have h1 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) hEq
          simp at h0 h1; ext i; fin_cases i <;> simp [e2, h0, h1]
        simp only [hne', ↓reduceIte]
      · intro hnot; exact absurd hmem hnot
    · have h0 : P.coeff e = 0 := by rw [← hcoeff]; exact notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [coeff_monomial]
      split_ifs with hEq
      · exfalso; apply hmem
        have hb_eq : b = e2 := by
          have h0' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) hEq
          have h1' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) hEq
          simp at h0' h1'; ext i; fin_cases i <;> simp [e2, h0', h1']
        rwa [← hb_eq]
      · rfl
  · have hP0 : P.coeff e = 0 := by
      by_contra hne
      have hwt := hP hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hwt
      simp at hwt; omega
    rw [hP0]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [coeff_monomial]
    split_ifs with hEq
    · exfalso
      have hb_le : b 0 + b 1 ≤ d := by
        have hcb : (dehomogZ P).coeff (Finsupp.single 0 (b 0) + Finsupp.single 1 (b 1)) ≠ 0 := by
          have hb_fmt : Finsupp.single (0 : Fin 2) (b 0) + Finsupp.single 1 (b 1) = b := by
            ext i; fin_cases i <;> simp
          rw [hb_fmt]; exact mem_support_iff.mp hb
        rw [coeff_dehomogZ_of_homog hP (b 0) (b 1)] at hcb
        by_contra hgt; simp [hgt] at hcb
      have h0' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) hEq
      have h1' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) hEq
      have h2' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) hEq
      simp at h0' h1' h2'; omega
    · rfl

lemma dehomogZ_totalDegree_le {d : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) :
    (dehomogZ P).totalDegree ≤ d := by
  rw [totalDegree]
  refine Finset.sup_le fun b hb ↦ ?_
  have hcb : (dehomogZ P).coeff (Finsupp.single 0 (b 0) + Finsupp.single 1 (b 1)) ≠ 0 := by
    have hb_fmt : Finsupp.single (0 : Fin 2) (b 0) + Finsupp.single 1 (b 1) = b := by
      ext i; fin_cases i <;> simp
    rw [hb_fmt]; exact mem_support_iff.mp hb
  rw [coeff_dehomogZ_of_homog hP (b 0) (b 1)] at hcb
  have hle : b 0 + b 1 ≤ d := by by_contra hgt; simp [hgt] at hcb
  have hsum : b.sum (fun _ n ↦ n) = b 0 + b 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  omega

lemma dehomogZ_totalDegree_eq_of_not_dvd_X2 {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (hndvd : ¬ (X (2 : Fin 3) ∣ P)) :
    (dehomogZ P).totalDegree = d := by
  apply le_antisymm (dehomogZ_totalDegree_le hP)
  by_contra hlt
  push Not at hlt
  apply hndvd
  have hX2 : ∀ e ∈ P.support, 1 ≤ e 2 := by
    intro e he
    by_contra h0
    have he2 : e 2 = 0 := by omega
    have he_sum : e 0 + e 1 + e 2 = d := by
      have hwt := hP (mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hwt
      simpa using hwt
    have he01 : e 0 + e 1 = d := by omega
    have hc : (dehomogZ P).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) ≠ 0 := by
      rw [coeff_dehomogZ_of_homog hP (e 0) (e 1), if_pos (by omega)]
      have heq : Finsupp.single (0 : Fin 3) (e 0) + Finsupp.single 1 (e 1) +
          Finsupp.single 2 (d - (e 0 + e 1)) = e := by
        ext i; fin_cases i <;> simp <;> omega
      rw [heq]; exact mem_support_iff.mp he
    have hmem : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) ∈ (dehomogZ P).support :=
      mem_support_iff.mpr hc
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hmem
    have hsum' : (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1)).sum (fun _ n ↦ n) =
        e 0 + e 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp
    change (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1)).sum (fun _ n ↦ n) ≤
      (dehomogZ P).totalDegree at hle
    omega
  refine ⟨∑ e ∈ P.support, monomial (e - Finsupp.single 2 1) (P.coeff e), ?_⟩
  conv_lhs => rw [P.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h1 := hX2 e he
  rw [X, monomial_mul_monomial, one_mul]
  congr 1; ext i; fin_cases i <;> simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] <;> omega

lemma dehomogZ_dvd_iff_of_homog {dF dG : ℕ} {F G : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous dF) (hG : G.IsHomogeneous dG)
    (hndvd : ¬ (X (2 : Fin 3) ∣ F))
    (hdvd : dehomogZ F ∣ dehomogZ G) : F ∣ G := by
  rcases hdvd with ⟨h, hh⟩
  by_cases hG0 : G = 0
  · rw [hG0]; exact dvd_zero F
  · have hdeF_deg : (dehomogZ F).totalDegree = dF :=
      dehomogZ_totalDegree_eq_of_not_dvd_X2 hF hndvd
    have hdeF_ne : dehomogZ F ≠ 0 := by
      intro h0
      have hF0 : F = 0 := by rw [← homogC3_dehomogZ hF, h0]; simp [homogC3]
      exact hndvd (by rw [hF0]; exact dvd_zero _)
    by_cases hh0 : h = 0
    · rw [hh0, mul_zero] at hh
      have hG0' : G = 0 := by rw [← homogC3_dehomogZ hG, hh]; simp [homogC3]
      exact absurd hG0' hG0
    · have hdeg_sum : dF + h.totalDegree ≤ dG := by
        have h1 : (dehomogZ F * h).totalDegree = (dehomogZ F).totalDegree + h.totalDegree := by
          -- Over a field ℂ, totalDegree of product of nonzero polynomials equals sum of totalDegrees
          have hle := totalDegree_mul (dehomogZ F) h
          refine le_antisymm hle ?_
          -- Obtain max-degree homogeneous parts
          have hexF : ∃ e ∈ (dehomogZ F).support, e 0 + e 1 = (dehomogZ F).totalDegree := by
            have hne : (dehomogZ F).support.Nonempty := support_nonempty.mpr hdeF_ne
            obtain ⟨e, he, hmax⟩ := Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hne
            refine ⟨e, he, le_antisymm ?_ ?_⟩
            · have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
              have hs : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              change e.sum (fun _ n ↦ n) ≤ (dehomogZ F).totalDegree at this
              omega
            · rw [totalDegree]
              refine Finset.sup_le fun s hs ↦ ?_
              have hs' : s.sum (fun _ n ↦ n) = s 0 + s 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              have := hmax s hs
              omega
          have hexH : ∃ e ∈ h.support, e 0 + e 1 = h.totalDegree := by
            have hne : h.support.Nonempty := support_nonempty.mpr hh0
            obtain ⟨e, he, hmax⟩ := Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hne
            refine ⟨e, he, le_antisymm ?_ ?_⟩
            · have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
              have hs : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              change e.sum (fun _ n ↦ n) ≤ h.totalDegree at this
              omega
            · rw [totalDegree]
              refine Finset.sup_le fun s hs ↦ ?_
              have hs' : s.sum (fun _ n ↦ n) = s 0 + s 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              have := hmax s hs
              omega
          let SF := (dehomogZ F).support.filter (fun s ↦ s 0 + s 1 = (dehomogZ F).totalDegree)
          let SH := h.support.filter (fun s ↦ s 0 + s 1 = h.totalDegree)
          have hSF : SF.Nonempty := by
            obtain ⟨e, he, hdeg⟩ := hexF; exact ⟨e, Finset.mem_filter.mpr ⟨he, hdeg⟩⟩
          have hSH : SH.Nonempty := by
            obtain ⟨e, he, hdeg⟩ := hexH; exact ⟨e, Finset.mem_filter.mpr ⟨he, hdeg⟩⟩
          obtain ⟨eF, heF, hmaxF⟩ := Finset.exists_max_image SF (fun s ↦ s 0) hSF
          obtain ⟨eH, heH, hmaxH⟩ := Finset.exists_max_image SH (fun s ↦ s 0) hSH
          have heF_mem := (Finset.mem_filter.mp heF).1
          have heF_deg := (Finset.mem_filter.mp heF).2
          have heH_mem := (Finset.mem_filter.mp heH).1
          have heH_deg := (Finset.mem_filter.mp heH).2
          have hcoeff_prod : (dehomogZ F * h).coeff (eF + eH) =
              (dehomogZ F).coeff eF * h.coeff eH := by
            rw [coeff_mul, Finset.sum_eq_single (eF, eH)]
            · intro x hx hne
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
              by_cases hx1 : x.1 ∈ (dehomogZ F).support
              · by_cases hx2 : x.2 ∈ h.support
                · have hd1 : x.1 0 + x.1 1 ≤ (dehomogZ F).totalDegree := by
                    have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hx1
                    have hs : x.1.sum (fun _ n ↦ n) = x.1 0 + x.1 1 := by
                      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
                    change x.1.sum (fun _ n ↦ n) ≤ (dehomogZ F).totalDegree at this; omega
                  have hd2 : x.2 0 + x.2 1 ≤ h.totalDegree := by
                    have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hx2
                    have hs : x.2.sum (fun _ n ↦ n) = x.2 0 + x.2 1 := by
                      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
                    change x.2.sum (fun _ n ↦ n) ≤ h.totalDegree at this; omega
                  have hsum0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
                  have hsum1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
                  simp at hsum0 hsum1
                  have heq1 : x.1 0 + x.1 1 = (dehomogZ F).totalDegree := by omega
                  have heq2 : x.2 0 + x.2 1 = h.totalDegree := by omega
                  have hle1 := hmaxF x.1 (Finset.mem_filter.mpr ⟨hx1, heq1⟩)
                  have hle2 := hmaxH x.2 (Finset.mem_filter.mpr ⟨hx2, heq2⟩)
                  exfalso; apply hne
                  have hx10 : x.1 0 = eF 0 := by omega
                  have hx11 : x.1 1 = eF 1 := by omega
                  have hx20 : x.2 0 = eH 0 := by omega
                  have hx21 : x.2 1 = eH 1 := by omega
                  refine Prod.ext ?_ ?_
                  · ext i; fin_cases i <;> assumption
                  · ext i; fin_cases i <;> assumption
                · rw [notMem_support_iff.mp hx2, mul_zero]
              · rw [notMem_support_iff.mp hx1, zero_mul]
            · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) hnot
          have hne_c : (dehomogZ F * h).coeff (eF + eH) ≠ 0 := by
            rw [hcoeff_prod]
            exact mul_ne_zero (mem_support_iff.mp heF_mem) (mem_support_iff.mp heH_mem)
          have hmem_p : eF + eH ∈ (dehomogZ F * h).support := mem_support_iff.mpr hne_c
          have hsup := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hmem_p
          have hs : (eF + eH).sum (fun _ n ↦ n) = (eF 0 + eF 1) + (eH 0 + eH 1) := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp only [Finsupp.add_apply]; omega
          change (eF + eH).sum (fun _ n ↦ n) ≤ (dehomogZ F * h).totalDegree at hsup
          omega
        have h2 := dehomogZ_totalDegree_le hG
        rw [hh, h1, hdeF_deg] at h2
        exact h2
      let H : MvPolynomial (Fin 3) ℂ := homogC3 (dG - dF) h
      have hH_hom : H.IsHomogeneous (dG - dF) := homogC3_isHomogeneous (dG - dF) h (by omega)
      have hFH_hom : (F * H).IsHomogeneous dG := by
        have := hF.mul hH_hom
        rwa [show dF + (dG - dF) = dG by omega] at this
      have hde_eq : dehomogZ (F * H) = dehomogZ G := by
        rw [map_mul, dehomogZ_homogC3, ← hh]
      refine ⟨H, ?_⟩
      rw [← homogC3_dehomogZ hG, ← hde_eq, homogC3_dehomogZ hFH_hom]

lemma dehomogZ_irreducible {d : ℕ} {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous d) (hd : 0 < d) (hIrred : Irreducible F)
    (hndvd : ¬ (X (2 : Fin 3) ∣ F)) : Irreducible (dehomogZ F) := by
  have hdeF_deg : (dehomogZ F).totalDegree = d :=
    dehomogZ_totalDegree_eq_of_not_dvd_X2 hF hndvd
  have hdeF_ne : dehomogZ F ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hdeF_deg; omega
  refine ⟨?_, ?_⟩
  · intro hu
    have ⟨_, hC⟩ := eq_C_of_isUnit_mvPoly hu
    rw [hC, totalDegree_C] at hdeF_deg; omega
  · intro u v huv
    have hu_ne : u ≠ 0 := fun h0 ↦ hdeF_ne (by rw [huv, h0, zero_mul])
    have hv_ne : v ≠ 0 := fun h0 ↦ hdeF_ne (by rw [huv, h0, mul_zero])
    let U := homogC3 u.totalDegree u
    let V := homogC3 v.totalDegree v
    have hU_hom : U.IsHomogeneous u.totalDegree := homogC3_isHomogeneous _ u le_rfl
    have hV_hom : V.IsHomogeneous v.totalDegree := homogC3_isHomogeneous _ v le_rfl
    have hdeg_le : d ≤ u.totalDegree + v.totalDegree := by
      rw [← hdeF_deg, huv]; exact totalDegree_mul u v
    -- Actually u.totalDegree + v.totalDegree = d because U * V has dehomogZ = u * v = dehomogZ F
    have hUV_hom : (U * V).IsHomogeneous (u.totalDegree + v.totalDegree) := hU_hom.mul hV_hom
    have hUV_de : dehomogZ (U * V) = dehomogZ F := by
      rw [map_mul, dehomogZ_homogC3, dehomogZ_homogC3, huv]
    have hFX : F * X (2 : Fin 3) ^ (u.totalDegree + v.totalDegree - d) = U * V := by
      have hL_hom : (F * X (2 : Fin 3) ^ (u.totalDegree + v.totalDegree - d)).IsHomogeneous
          (u.totalDegree + v.totalDegree) := by
        have hX := (isHomogeneous_X ℂ (2 : Fin 3)).pow (u.totalDegree + v.totalDegree - d)
        simpa [show d + (u.totalDegree + v.totalDegree - d) = u.totalDegree + v.totalDegree
          by omega] using hF.mul hX
      rw [← homogC3_dehomogZ hL_hom, ← homogC3_dehomogZ hUV_hom]
      congr 1
      rw [hUV_de, map_mul, map_pow]
      have hX2 : dehomogZ (X (2 : Fin 3)) = 1 := by simp [dehomogZ]
      rw [hX2, one_pow, mul_one]
    have hU_ndvd : ¬ (X (2 : Fin 3) ∣ U) := by
      intro hX2
      have hlt : u.totalDegree < u.totalDegree := by
        -- U has a term with e 2 = 0 (from a max-degree term of u)
        have hne : u.support.Nonempty := support_nonempty.mpr hu_ne
        obtain ⟨e, he, hmax⟩ := Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hne
        have he_deg : e 0 + e 1 = u.totalDegree := by
          apply le_antisymm
          · have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
            have hs : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
            change e.sum (fun _ n ↦ n) ≤ u.totalDegree at this; omega
          · rw [totalDegree]; refine Finset.sup_le fun s hs ↦ ?_
            have hs' : s.sum (fun _ n ↦ n) = s 0 + s 1 := by
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
            have := hmax s hs; omega
        rcases hX2 with ⟨W, hW⟩
        have hc := congr_arg (MvPolynomial.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1))) hW
        have hR : (X (2 : Fin 3) * W).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = 0 := by
          rw [X, coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [coeff_monomial]
          split_ifs with hx1
          · exfalso
            have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) hx
            rw [← hx1] at this; simp at this
          · simp
        have hL : U.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = u.coeff e := by
          have := coeff_dehomogZ_of_homog hU_hom (e 0) (e 1)
          rw [dehomogZ_homogC3, if_pos (by omega), show u.totalDegree - (e 0 + e 1) = 0 by omega,
            Finsupp.single_zero, add_zero] at this
          have he_fmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
            ext i; fin_cases i <;> simp
          rw [he_fmt] at this; exact this.symm
        rw [hL, hR] at hc
        exact absurd hc (mem_support_iff.mp he)
      omega
    have hV_ndvd : ¬ (X (2 : Fin 3) ∣ V) := by
      intro hX2
      have hne : v.support.Nonempty := support_nonempty.mpr hv_ne
      obtain ⟨e, he, hmax⟩ := Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hne
      have he_deg : e 0 + e 1 = v.totalDegree := by
        apply le_antisymm
        · have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
          have hs : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          change e.sum (fun _ n ↦ n) ≤ v.totalDegree at this; omega
        · rw [totalDegree]; refine Finset.sup_le fun s hs ↦ ?_
          have hs' : s.sum (fun _ n ↦ n) = s 0 + s 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          have := hmax s hs; omega
      rcases hX2 with ⟨W, hW⟩
      have hc := congr_arg (MvPolynomial.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1))) hW
      have hR : (X (2 : Fin 3) * W).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = 0 := by
        rw [X, coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_monomial]
        split_ifs with hx1
        · exfalso
          have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) hx
          rw [← hx1] at this; simp at this
        · simp
      have hL : V.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = v.coeff e := by
        have := coeff_dehomogZ_of_homog hV_hom (e 0) (e 1)
        rw [dehomogZ_homogC3, if_pos (by omega), show v.totalDegree - (e 0 + e 1) = 0 by omega,
          Finsupp.single_zero, add_zero] at this
        have he_fmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
          ext i; fin_cases i <;> simp
        rw [he_fmt] at this; exact this.symm
      rw [hL, hR] at hc
      exact absurd hc (mem_support_iff.mp he)
    have hX2_prime : Prime (X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) := prime_X_fin3 2
    have hdiff0 : u.totalDegree + v.totalDegree - d = 0 := by
      by_contra hpos
      have hdvd_UV : X (2 : Fin 3) ∣ U * V := by
        rw [← hFX]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ hpos) _
      exact (hX2_prime.dvd_or_dvd hdvd_UV).elim hU_ndvd hV_ndvd
    rw [hdiff0, pow_zero, mul_one] at hFX
    rcases hIrred.isUnit_or_isUnit hFX with hUu | hVu
    · left
      have h1 : IsUnit (dehomogZ U) := hUu.map dehomogZ.toRingHom
      rwa [dehomogZ_homogC3] at h1
    · right
      have h1 : IsUnit (dehomogZ V) := hVu.map dehomogZ.toRingHom
      rwa [dehomogZ_homogC3] at h1

/-- Coordinate-swap automorphism `(X 0 ↔ X 2)` on `MvPolynomial (Fin 3) ℂ`. -/
noncomputable def swap02Mv3 : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 3) 2)

lemma swap02Mv3_pderiv (i : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
    pderiv (Equiv.swap (0 : Fin 3) 2 i) (swap02Mv3 P) = swap02Mv3 (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [swap02Mv3]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha]
    have hX : swap02Mv3 (X j) = X (Equiv.swap (0 : Fin 3) 2 j) := by
      simp [swap02Mv3, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [hX]
    by_cases hij : i = j
    · subst hij; simp [pderiv_X_self]
    · have hne : Equiv.swap (0 : Fin 3) 2 i ≠ Equiv.swap (0 : Fin 3) 2 j :=
        (Equiv.swap (0 : Fin 3) 2).injective.ne hij
      simp [pderiv_X_of_ne hij, pderiv_X_of_ne hne]

lemma swap02Mv3_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) :
    (swap02Mv3 P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hwt : e 0 + e 1 + e 2 = d := by
    have h := hP (mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at h
    simpa using h
  simp only [swap02Mv3, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]
  refine isHomogeneous_monomial _ _ ?_
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  simp only [Pi.one_apply, smul_eq_mul, mul_one,
    Finsupp.mapDomain_equiv_apply (Equiv.swap (0 : Fin 3) 2), Equiv.swap_symm,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 2 by decide)]
  omega

/-- Homogeneous 3-variable constant-residue theorem:
if `Fi` is irreducible homogeneous of degree `di > 0`, `P, Q` are homogeneous of the same
degree `dp`, `Fi ∤ Q`, and `Fi ∣ ((Q ∂_a P - P ∂_a Q) ∂_b Fi - (Q ∂_b P - P ∂_b Q) ∂_a Fi)`
for all `a, b : Fin 3`, then `∃ c : ℂ, Fi ∣ (P - C c * Q)`. -/
theorem homog_const_of_jacobian_dvd {di dp : ℕ} {Fi P Q : MvPolynomial (Fin 3) ℂ}
    (hdi : 0 < di) (hFi_hom : Fi.IsHomogeneous di) (hFi_irred : Irreducible Fi)
    (hP_hom : P.IsHomogeneous dp) (hQ_hom : Q.IsHomogeneous dp)
    (hndvdQ : ¬ (Fi ∣ Q))
    (hjac : ∀ a b : Fin 3,
      Fi ∣ ((Q * pderiv a P - P * pderiv a Q) * pderiv b Fi -
            (Q * pderiv b P - P * pderiv b Q) * pderiv a Fi)) :
    ∃ c : ℂ, Fi ∣ (P - C c * Q) := by
  have hcase_not_X2 : ∀ (Fi' P' Q' : MvPolynomial (Fin 3) ℂ),
      Fi'.IsHomogeneous di → Irreducible Fi' →
      P'.IsHomogeneous dp → Q'.IsHomogeneous dp →
      ¬ (X (2 : Fin 3) ∣ Fi') → ¬ (Fi' ∣ Q') →
      Fi' ∣ ((Q' * pderiv 0 P' - P' * pderiv 0 Q') * pderiv 1 Fi' -
             (Q' * pderiv 1 P' - P' * pderiv 1 Q') * pderiv 0 Fi') →
      ∃ c : ℂ, Fi' ∣ (P' - C c * Q') := by
    intro Fi' P' Q' hFi' hIr' hP' hQ' hnotX2 hnotQ' hj'
    have hf_irred : Irreducible (dehomogZ Fi') := dehomogZ_irreducible hFi' hdi hIr' hnotX2
    have hq_ndvd : ¬ (dehomogZ Fi' ∣ dehomogZ Q') := fun hd ↦
      hnotQ' (dehomogZ_dvd_iff_of_homog hFi' hQ' hnotX2 hd)
    have hjac2 : dehomogZ Fi' ∣
        ((dehomogZ Q' * pderiv 0 (dehomogZ P') - dehomogZ P' * pderiv 0 (dehomogZ Q')) *
            pderiv 1 (dehomogZ Fi') -
         (dehomogZ Q' * pderiv 1 (dehomogZ P') - dehomogZ P' * pderiv 1 (dehomogZ Q')) *
            pderiv 0 (dehomogZ Fi')) := by
      rcases hj' with ⟨w, hw⟩
      refine ⟨dehomogZ w, ?_⟩
      have hm := congr_arg dehomogZ hw
      simp only [map_sub, map_mul, dehomogZ_pderiv0, dehomogZ_pderiv1] at hm
      exact hm
    obtain ⟨c, hc⟩ := exists_const_sub_mul_dvd_of_jacobian_dvd hf_irred hq_ndvd hjac2
    have hCQ' : (C c * Q').IsHomogeneous dp := by simpa [zero_add] using (isHomogeneous_C _ c).mul hQ'
    refine ⟨c, dehomogZ_dvd_iff_of_homog hFi' (hP'.sub hCQ') hnotX2 ?_⟩
    simpa [map_sub, map_mul, dehomogZ] using hc
  by_cases hX2 : X (2 : Fin 3) ∣ Fi
  · -- Swap X 0 ↔ X 2: since X 2 ∣ Fi and Fi is irreducible, Fi = u * X 2, so swap02Mv3 Fi = u * X 0
    -- is NOT divisible by X 2!
    have hX2_sw : ¬ (X (2 : Fin 3) ∣ swap02Mv3 Fi) := by
      rcases hX2 with ⟨u, hu⟩
      have hu_unit : IsUnit u := (hFi_irred.isUnit_or_isUnit hu).resolve_left
        (prime_X_fin3 2).not_isUnit
      obtain ⟨hc_ne, hu_eq⟩ := eq_C_of_isUnit_mvPoly hu_unit
      have hFi_sw : swap02Mv3 Fi = X (0 : Fin 3) * C (u.coeff 0) := by
        rw [hu, map_mul, hu_eq]
        simp [swap02Mv3, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      intro hd
      rw [hFi_sw] at hd
      have hX2_prime : Prime (X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) := prime_X_fin3 2
      rcases hX2_prime.dvd_or_dvd hd with h0 | hC
      · rcases h0 with ⟨w, hw⟩
        have hev := congr_arg (eval ![1, 0, 0]) hw
        simp at hev
      · rcases hC with ⟨w, hw⟩
        have hev := congr_arg (eval ![0, 0, 0]) hw
        simp at hev
        exact hc_ne hev
    have hIr_sw : Irreducible (swap02Mv3 Fi) :=
      (MulEquiv.irreducible_iff swap02Mv3.toMulEquiv).mpr hFi_irred
    have hnotQ_sw : ¬ (swap02Mv3 Fi ∣ swap02Mv3 Q) := by
      rintro ⟨w, hw⟩
      exact hndvdQ ⟨swap02Mv3.symm w, by have := congr_arg swap02Mv3.symm hw; simpa using this⟩
    have hjac_sw : swap02Mv3 Fi ∣
        ((swap02Mv3 Q * pderiv 0 (swap02Mv3 P) - swap02Mv3 P * pderiv 0 (swap02Mv3 Q)) *
            pderiv 1 (swap02Mv3 Fi) -
         (swap02Mv3 Q * pderiv 1 (swap02Mv3 P) - swap02Mv3 P * pderiv 1 (swap02Mv3 Q)) *
            pderiv 0 (swap02Mv3 Fi)) := by
      have h2 := fun g ↦ swap02Mv3_pderiv 2 g
      have h1 := fun g ↦ swap02Mv3_pderiv 1 g
      simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide)
        (show (1 : Fin 3) ≠ 2 by decide)] at h2 h1
      rw [h2 P, h2 Q, h2 Fi, h1 P, h1 Q, h1 Fi]
      rcases hjac 2 1 with ⟨w, hw⟩
      refine ⟨swap02Mv3 w, ?_⟩
      have hm := congr_arg swap02Mv3 hw
      simp only [map_sub, map_mul] at hm
      exact hm
    obtain ⟨c, w, hw⟩ := hcase_not_X2 (swap02Mv3 Fi) (swap02Mv3 P) (swap02Mv3 Q)
      (swap02Mv3_isHomogeneous hFi_hom) hIr_sw
      (swap02Mv3_isHomogeneous hP_hom) (swap02Mv3_isHomogeneous hQ_hom)
      hX2_sw hnotQ_sw hjac_sw
    refine ⟨c, swap02Mv3.symm w, ?_⟩
    have hb := congr_arg swap02Mv3.symm hw
    simp only [map_sub, map_mul, AlgEquiv.symm_apply_apply] at hb
    have hCc : swap02Mv3.symm (C c) = C c := by
      rw [← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
    rw [hCc] at hb
    exact hb
  · exact hcase_not_X2 Fi P Q hFi_hom hFi_irred hP_hom hQ_hom hX2 hndvdQ (hjac 0 1)

/-- **Pillar A (Algebraic Core of Theorem 1.1)**:
If `ω : HomogOneForm m` is saturated, `F = ∏_{i : Fin k} F_i` is squarefree homogeneous of
degree `m + 2` with irreducible homogeneous factors `F_i` of degree `d_i > 0`, `ω.IsInvariantCurve F`,
and `ω.IsClosedDiv F` (`d(ω / F) = 0`), then `ω.IsLogarithmic k F_i d_i`. -/
theorem isLogarithmic_of_isClosedDiv {m : ℕ} (ω : HomogOneForm m) (hsat : ω.IsSaturated)
    (F : MvPolynomial (Fin 3) ℂ) (hF_hom : F.IsHomogeneous (m + 2))
    (hF_ne : F ≠ 0) (hF_sqf : Squarefree F)
    (hinv : ω.IsInvariantCurve F) (hcl : ω.IsClosedDiv F)
    (k : ℕ) (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_prod : F = ∏ i : Fin k, F_i i) :
    ω.IsLogarithmic k F_i d_i := by
  classical
  let Fhat : Fin k → MvPolynomial (Fin 3) ℂ := fun i ↦ ∏ j ∈ Finset.univ.erase i, F_i j
  have hF_split : ∀ i : Fin k, F = F_i i * Fhat i := fun i ↦ by
    rw [h_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hFhat_ndvd : ∀ i : Fin k, ¬ (F_i i ∣ Fhat i) := by
    intro i hd
    have hsq : F_i i * F_i i ∣ F := by
      rw [hF_split i]
      exact mul_dvd_mul_left (F_i i) hd
    exact (h_irred i).not_isUnit (hF_sqf (F_i i) hsq)
  -- Sum of degrees ∑ d_i = m + 2
  have hsum_deg : ∑ i : Fin k, d_i i = m + 2 := by
    have hprod_hom : F.IsHomogeneous (∑ i : Fin k, d_i i) := by
      rw [h_prod]
      exact IsHomogeneous.prod Finset.univ F_i d_i (fun i _ ↦ h_hom i)
    -- Two homogeneous degrees of a nonzero polynomial must be equal
    obtain ⟨e, he⟩ := support_nonempty.mpr hF_ne
    have h1 := hF_hom (mem_support_iff.mp he)
    have h2 := hprod_hom (mem_support_iff.mp he)
    omega
  -- For each i, Fhat i is homogeneous of degree m + 2 - d_i i
  have hFhat_hom : ∀ i : Fin k, (Fhat i).IsHomogeneous (m + 2 - d_i i) := by
    intro i
    have h1 : (Fhat i).IsHomogeneous (∑ j ∈ Finset.univ.erase i, d_i j) :=
      IsHomogeneous.prod (Finset.univ.erase i) F_i d_i (fun j _ ↦ h_hom j)
    have hdeg_eq : ∑ j ∈ Finset.univ.erase i, d_i j = m + 2 - d_i i := by
      have hadd := Finset.add_sum_erase Finset.univ d_i (Finset.mem_univ i)
      omega
    rwa [hdeg_eq] at h1
  -- For each i, some partial derivative ∂_r (F_i i) is not divisible by F_i i
  have hex_r : ∀ i : Fin k, ∃ r : Fin 3, ¬ (F_i i ∣ pderiv r (F_i i)) := by
    intro i
    by_contra hnot
    push Not at hnot
    -- If F_i i divides ∂_s (F_i i), since deg(∂_s F_i) = d_i - 1 < d_i, ∂_s F_i = 0!
    have hpd_zero : ∀ s : Fin 3, pderiv s (F_i i) = 0 := fun s ↦
      eq_zero_of_homog_dvd_lt (h_hom i) (isHomogeneous_pderiv_fin3 (h_hom i) s)
        (by have := h_deg_pos i; omega) (hnot s)
    have heul := prop_5_1_euler_homogeneous (F_i i) (d_i i) (h_hom i)
    simp only [hpd_zero, mul_zero, Finset.sum_const_zero] at heul
    have hdi_ne : ((d_i i : ℕ) : MvPolynomial (Fin 3) ℂ) ≠ 0 := by
      intro h0
      have hc := congr_arg (MvPolynomial.coeff 0) h0
      simp only [AddMonoidAlgebra.coeff_zero] at hc
      have h1 : (((d_i i : ℕ) : MvPolynomial (Fin 3) ℂ)).coeff 0 = (d_i i : ℂ) := by
        rw [← C_eq_coe_nat, coeff_C]; simp
      rw [h1] at hc
      exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (h_deg_pos i))) hc
    exact mul_ne_zero hdi_ne (h_irred i).ne_zero heul.symm
  -- For each i, extract the constant residue λ_i ∈ ℂ such that F_i ∣ (ω_s - λ_i Fhat_i ∂_s F_i)
  have hex_lam : ∀ i : Fin k, ∃ lam_i : ℂ, ∀ s : Fin 3,
      F_i i ∣ (ω.comp s - C lam_i * Fhat i * pderiv s (F_i i)) := by
    intro i
    obtain ⟨r, hr⟩ := hex_r i
    have hFi_prime : Prime (F_i i) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (h_irred i)
    let P := ω.comp r
    let Q := Fhat i * pderiv r (F_i i)
    have hndvdQ : ¬ (F_i i ∣ Q) := fun h ↦
      (hFi_prime.dvd_or_dvd h).elim (hFhat_ndvd i) hr
    have hQ_hom : Q.IsHomogeneous (m + 1) := by
      have hpd_hom : (pderiv r (F_i i)).IsHomogeneous (d_i i - 1) :=
        isHomogeneous_pderiv_fin3 (h_hom i) r
      have hmul := (hFhat_hom i).mul hpd_hom
      have hdi_le : d_i i ≤ m + 2 := by
        have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d_i j)) (Finset.mem_univ i)
        omega
      have hdi_pos := h_deg_pos i
      rwa [show (m + 2 - d_i i) + (d_i i - 1) = m + 1 by omega] at hmul
    have hjac := isClosedDiv_imp_jacobian_dvd (hF_split i) (h_irred i) (hFhat_ndvd i) hinv hcl r
    obtain ⟨c, hc⟩ := homog_const_of_jacobian_dvd (h_deg_pos i) (h_hom i) (h_irred i)
      (ω.comp_isHomogeneous r) hQ_hom hndvdQ hjac
    refine ⟨c, fun s ↦ ?_⟩
    -- From invariance: Q * ω_s ≡ P * Fhat i * ∂_s F_i (mod F_i i)
    have hinv_s : F_i i ∣ (Q * ω.comp s - P * Fhat i * pderiv s (F_i i)) := by
      have h1 : F ∣ (ω.comp r * pderiv s F - ω.comp s * pderiv r F) :=
        ω.isInvariantCurve_comp hinv r s
      have h2 : F_i i ∣ (ω.comp r * pderiv s F - ω.comp s * pderiv r F) :=
        dvd_trans ⟨Fhat i, hF_split i⟩ h1
      rcases h2 with ⟨T, hT⟩
      have hds : pderiv s F = Fhat i * pderiv s (F_i i) + F_i i * pderiv s (Fhat i) := by
        rw [hF_split i, Derivation.leibniz]; ring
      have hdr : pderiv r F = Fhat i * pderiv r (F_i i) + F_i i * pderiv r (Fhat i) := by
        rw [hF_split i, Derivation.leibniz]; ring
      rw [hds, hdr] at hT
      refine ⟨ω.comp r * pderiv s (Fhat i) - ω.comp s * pderiv r (Fhat i) - T, ?_⟩
      dsimp only [P, Q]; linear_combination -hT
    have hcomb : F_i i ∣ Q * (ω.comp s - C c * Fhat i * pderiv s (F_i i)) := by
      rcases hc with ⟨u, hu⟩
      rcases hinv_s with ⟨v, hv⟩
      refine ⟨v + u * Fhat i * pderiv s (F_i i), ?_⟩
      linear_combination hv + Fhat i * pderiv s (F_i i) * hu
    exact (hFi_prime.dvd_or_dvd hcomb).resolve_left hndvdQ
  choose lam hlam using hex_lam
  -- Define remainder ω̃_s = ω_s - ∑ i, C (lam i) * Fhat i * ∂_s (F_i i), show F ∣ ω̃_s, hence ω̃_s = 0!
  have hcomp_eq : ∀ s : Fin 3,
      ω.comp s = ∑ i : Fin k, C (lam i) * Fhat i * pderiv s (F_i i) := by
    intro s
    set rem := ω.comp s - ∑ i : Fin k, C (lam i) * Fhat i * pderiv s (F_i i)
    have hrem_dvd_i : ∀ i : Fin k, F_i i ∣ rem := by
      intro i
      have hsum_split : ∑ j : Fin k, C (lam j) * Fhat j * pderiv s (F_i j) =
          C (lam i) * Fhat i * pderiv s (F_i i) +
          ∑ j ∈ Finset.univ.erase i, C (lam j) * Fhat j * pderiv s (F_i j) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have herase_dvd : F_i i ∣
          ∑ j ∈ Finset.univ.erase i, C (lam j) * Fhat j * pderiv s (F_i j) := by
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hFi_dvd_Fhatj : F_i i ∣ Fhat j :=
          Finset.dvd_prod_of_mem F_i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hFi_dvd_Fhatj _) _
      have hrew : rem = (ω.comp s - C (lam i) * Fhat i * pderiv s (F_i i)) -
          ∑ j ∈ Finset.univ.erase i, C (lam j) * Fhat j * pderiv s (F_i j) := by
        dsimp only [rem]; rw [hsum_split]; ring
      rw [hrew]
      exact dvd_sub (hlam i s) herase_dvd
    -- Since F = ∏ F_i is squarefree, F_i are pairwise non-associated primes, so F ∣ rem
    have hF_dvd_rem : F ∣ rem := by
      rw [h_prod]
      have hprod_dvd : ∀ S : Finset (Fin k), (∏ i ∈ S, F_i i) ∣ rem := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha]
          rcases ih with ⟨w, hw⟩
          have hFa_ndvd_S : ¬ (F_i a ∣ ∏ j ∈ S, F_i j) := by
            intro h
            have hS_dvd : (∏ j ∈ S, F_i j) ∣ Fhat a :=
              Finset.prod_dvd_prod_of_subset S (Finset.univ.erase a) F_i (fun j hj ↦
                Finset.mem_erase.mpr ⟨fun hja ↦ ha (hja ▸ hj), Finset.mem_univ j⟩)
            exact hFhat_ndvd a (dvd_trans h hS_dvd)
          have hFa_prime : Prime (F_i a) :=
            UniqueFactorizationMonoid.irreducible_iff_prime.mp (h_irred a)
          have hFa_dvd_w : F_i a ∣ w :=
            (hFa_prime.dvd_or_dvd (hw ▸ hrem_dvd_i a)).resolve_left hFa_ndvd_S
          rcases hFa_dvd_w with ⟨u, hu⟩
          exact ⟨u, by rw [hw, hu]; ring⟩
      exact hprod_dvd Finset.univ
    -- rem is homogeneous of degree m + 1, while F is homogeneous of degree m + 2 > m + 1 ⇒ rem = 0
    have hrem_hom : rem.IsHomogeneous (m + 1) := by
      refine (ω.comp_isHomogeneous s).sub (IsHomogeneous.sum _ _ _ fun i _ ↦ ?_)
      have hpd_hom : (pderiv s (F_i i)).IsHomogeneous (d_i i - 1) :=
        isHomogeneous_pderiv_fin3 (h_hom i) s
      have h1 := ((isHomogeneous_C _ (lam i)).mul (hFhat_hom i)).mul hpd_hom
      have hdi_le : d_i i ≤ m + 2 := by
        have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d_i j)) (Finset.mem_univ i)
        omega
      have hdi_pos := h_deg_pos i
      rwa [show 0 + (m + 2 - d_i i) + (d_i i - 1) = m + 1 by omega] at h1
    have hrem0 : rem = 0 :=
      eq_zero_of_homog_dvd_lt hF_hom hrem_hom (by omega) hF_dvd_rem
    exact sub_eq_zero.mp hrem0
  refine ⟨lam, ?_, ?_, hcomp_eq 0, hcomp_eq 1, hcomp_eq 2⟩
  · -- ∀ i, lam i ≠ 0 (from saturation)
    intro i hlam0
    have hdvd_s : ∀ s : Fin 3, F_i i ∣ ω.comp s := by
      intro s
      rw [hcomp_eq s]
      refine Finset.dvd_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; rw [hlam0, map_zero, zero_mul, zero_mul]; exact dvd_zero _
      · have hFi_dvd_Fhatj : F_i i ∣ Fhat j :=
          Finset.dvd_prod_of_mem F_i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hFi_dvd_Fhatj _) _
    exact (h_irred i).not_isUnit (hsat (F_i i) (hdvd_s 0) (hdvd_s 1) (hdvd_s 2))
  · -- ∑ i, lam i * d_i i = 0 (from Euler's identity)
    have heul : C (∑ i : Fin k, lam i * (d_i i : ℂ)) * F = 0 := by
      have h0 := ω.euler
      change X 0 * ω.comp 0 + X 1 * ω.comp 1 + X 2 * ω.comp 2 = 0 at h0
      rw [hcomp_eq 0, hcomp_eq 1, hcomp_eq 2] at h0
      have hsum : X 0 * (∑ i : Fin k, C (lam i) * Fhat i * pderiv 0 (F_i i)) +
          X 1 * (∑ i : Fin k, C (lam i) * Fhat i * pderiv 1 (F_i i)) +
          X 2 * (∑ i : Fin k, C (lam i) * Fhat i * pderiv 2 (F_i i)) =
          ∑ i : Fin k, C (lam i) * Fhat i * (∑ s : Fin 3, X s * pderiv s (F_i i)) := by
        simp only [Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum] at h0
      have hF_sum : ∑ i : Fin k, C (lam i) * Fhat i * (∑ s : Fin 3, X s * pderiv s (F_i i)) =
          C (∑ i : Fin k, lam i * (d_i i : ℂ)) * F := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [prop_5_1_euler_homogeneous (F_i i) (d_i i) (h_hom i), map_mul, C_eq_coe_nat,
          hF_split i]
        ring
      rwa [hF_sum] at h0
    have hC0 : C (∑ i : Fin k, lam i * (d_i i : ℂ)) = 0 :=
      (mul_eq_zero.mp heul).resolve_right hF_ne
    exact C_injective _ _ (by rwa [map_zero])

end LogarithmicRigidity
