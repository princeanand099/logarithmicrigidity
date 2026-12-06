/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.ProjectiveBezoutCore

namespace LogarithmicRigidity

/-! ## 3. Irreducible Conics Are Smooth (`m = 1`) -/

/-- Every irreducible homogeneous quadratic `F ∈ ℂ[X, Y, Z]` defines a smooth projective curve. -/
theorem irreducible_conic_isSmooth {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous 2) (hF_irr : Irreducible F) :
    IsSmoothProjectiveCurve F := by
  intro p hp
  by_contra hsing
  push Not at hsing
  obtain ⟨hFx, hFy, hFz⟩ := hsing
  obtain ⟨M, hMdet, hMcol⟩ := exists_gl3_col2 p hp
  let G := linAlgHom3 M F
  have hG_hom : G.IsHomogeneous 2 := isHomogeneous_linAlgHom3 M hF
  have hG_irr : Irreducible G := by
    refine ⟨fun hu ↦ hF_irr.not_isUnit ?_, fun u v huv ↦ ?_⟩
    · have h1 := hu.map (linAlgHom3 M⁻¹)
      rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M hMdet,
        linAlgHom3_one] at h1
      exact h1
    · have h1 := congr_arg (linAlgHom3 M⁻¹) huv
      rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M hMdet,
        linAlgHom3_one, AlgHom.id_apply, map_mul] at h1
      rcases hF_irr.isUnit_or_isUnit h1 with hu | hv
      · left
        have := hu.map (linAlgHom3 M)
        rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.nonsing_inv_mul M hMdet,
          linAlgHom3_one] at this
        exact this
      · right
        have := hv.map (linAlgHom3 M)
        rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.nonsing_inv_mul M hMdet,
          linAlgHom3_one] at this
        exact this
  have hMe2 : M.mulVec ![0, 0, 1] = p := by
    funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hMcol i]
  have hG_sing : ∀ j : Fin 3, MvPolynomial.eval ![0, 0, 1] (MvPolynomial.pderiv j G) = 0 := by
    intro j
    rw [pderiv_linAlgHom3, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul, eval_linAlgHom3, hMe2]
    fin_cases i <;> simp [hFx, hFy, hFz]
  let a := G.coeff (Finsupp.single 0 2)
  let b := G.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let c := G.coeff (Finsupp.single 1 2)
  have hG_eq : G = MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c * MvPolynomial.X 1 ^ 2 := by
    have hZ0 : G.coeff (Finsupp.single 2 2) = 0 := by
      have h := hG_sing 2
      have hev : MvPolynomial.eval ![0, 0, 1] (MvPolynomial.pderiv 2 G) =
          2 * G.coeff (Finsupp.single 2 2) := by
        rw [MvPolynomial.eval_eq']
        have hpd_hom : (MvPolynomial.pderiv 2 G).IsHomogeneous 1 := by
          intro e he; rw [MvPolynomial.coeff_pderiv] at he
          have hne : G.coeff (e + Finsupp.single 2 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
          have hd := hG_hom hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hd ⊢
          simp [Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff] at hd ⊢
          omega
        by_cases hmem : Finsupp.single (2 : Fin 3) 1 ∈ (MvPolynomial.pderiv 2 G).support
        · rw [Finset.sum_eq_single (Finsupp.single 2 1)]
          · rw [Fin.prod_univ_three, MvPolynomial.coeff_pderiv]
            have hadd : Finsupp.single (2 : Fin 3) 1 + Finsupp.single 2 1 = Finsupp.single 2 2 := by
              ext i; fin_cases i <;> simp
            rw [hadd]; simp; ring
          · intro e he hne
            have hdeg : e 0 + e 1 + e 2 = 1 := by
              have hw := hpd_hom (MvPolynomial.mem_support_iff.mp he)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
            have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
              by_contra h0; push Not at h0; apply hne
              ext i; fin_cases i <;> (simp [h0.1, h0.2]; try omega)
            rw [Fin.prod_univ_three]; rcases hex with h0 | h0 <;> simp [zero_pow h0]
          · intro hnot; exact absurd hmem hnot
        · have hc0 := MvPolynomial.notMem_support_iff.mp hmem
          rw [MvPolynomial.coeff_pderiv] at hc0
          have hadd : Finsupp.single (2 : Fin 3) 1 + Finsupp.single 2 1 = Finsupp.single 2 2 := by
            ext i; fin_cases i <;> simp
          rw [hadd] at hc0
          have hgz : G.coeff (Finsupp.single 2 2) = 0 := by
            have : (2 : ℂ) * G.coeff (Finsupp.single 2 2) = 0 := by
              simpa [mul_comm] using hc0
            exact (mul_eq_zero.mp this).resolve_left (by norm_num)
          rw [hgz, mul_zero]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hdeg : e 0 + e 1 + e 2 = 1 := by
            have hw := hpd_hom (MvPolynomial.mem_support_iff.mp he)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
          have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
            by_contra h0; push Not at h0; apply hmem
            have heq : e = Finsupp.single 2 1 := by
              ext i; fin_cases i <;> (simp [h0.1, h0.2]; try omega)
            rwa [← heq]
          rw [Fin.prod_univ_three]; rcases hex with h0 | h0 <;> simp [zero_pow h0]
      rw [hev] at h; exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hXZ0 : G.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = 0 := by
      have h := hG_sing 0
      have hpd_hom : (MvPolynomial.pderiv 0 G).IsHomogeneous 1 := by
        intro e he; rw [MvPolynomial.coeff_pderiv] at he
        have hne : G.coeff (e + Finsupp.single 0 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
        have hd := hG_hom hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hd ⊢
        simp [Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff] at hd ⊢; omega
      have hev : MvPolynomial.eval ![0, 0, 1] (MvPolynomial.pderiv 0 G) =
          (MvPolynomial.pderiv 0 G).coeff (Finsupp.single 2 1) := by
        rw [MvPolynomial.eval_eq']
        by_cases hmem : Finsupp.single (2 : Fin 3) 1 ∈ (MvPolynomial.pderiv 0 G).support
        · rw [Finset.sum_eq_single (Finsupp.single 2 1)]
          · simp [Fin.prod_univ_three]
          · intro e he hne
            have hdeg : e 0 + e 1 + e 2 = 1 := by
              have hw := hpd_hom (MvPolynomial.mem_support_iff.mp he)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
            have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
              by_contra h0; push Not at h0; apply hne
              ext i; fin_cases i <;> (simp [h0.1, h0.2]; try omega)
            rw [Fin.prod_univ_three]; rcases hex with h0 | h0 <;> simp [zero_pow h0]
          · intro hnot; exact absurd hmem hnot
        · rw [MvPolynomial.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hdeg : e 0 + e 1 + e 2 = 1 := by
            have hw := hpd_hom (MvPolynomial.mem_support_iff.mp he)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
          have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
            by_contra h0; push Not at h0; apply hmem
            have heq : e = Finsupp.single 2 1 := by
              ext i; fin_cases i <;> (simp [h0.1, h0.2]; try omega)
            rwa [← heq]
          rw [Fin.prod_univ_three]; rcases hex with h0 | h0 <;> simp [zero_pow h0]
      rw [hev, MvPolynomial.coeff_pderiv] at h
      simpa [add_comm] using h
    have hYZ0 : G.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) = 0 := by
      have h := hG_sing 1
      have hpd_hom : (MvPolynomial.pderiv 1 G).IsHomogeneous 1 := by
        intro e he; rw [MvPolynomial.coeff_pderiv] at he
        have hne : G.coeff (e + Finsupp.single 1 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
        have hd := hG_hom hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hd ⊢
        simp [Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff] at hd ⊢; omega
      have hev : MvPolynomial.eval ![0, 0, 1] (MvPolynomial.pderiv 1 G) =
          (MvPolynomial.pderiv 1 G).coeff (Finsupp.single 2 1) := by
        rw [MvPolynomial.eval_eq']
        by_cases hmem : Finsupp.single (2 : Fin 3) 1 ∈ (MvPolynomial.pderiv 1 G).support
        · rw [Finset.sum_eq_single (Finsupp.single 2 1)]
          · simp [Fin.prod_univ_three]
          · intro e he hne
            have hdeg : e 0 + e 1 + e 2 = 1 := by
              have hw := hpd_hom (MvPolynomial.mem_support_iff.mp he)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
            have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
              by_contra h0; push Not at h0; apply hne
              ext i; fin_cases i <;> (simp [h0.1, h0.2]; try omega)
            rw [Fin.prod_univ_three]; rcases hex with h0 | h0 <;> simp [zero_pow h0]
          · intro hnot; exact absurd hmem hnot
        · rw [MvPolynomial.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hdeg : e 0 + e 1 + e 2 = 1 := by
            have hw := hpd_hom (MvPolynomial.mem_support_iff.mp he)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
          have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
            by_contra h0; push Not at h0; apply hmem
            have heq : e = Finsupp.single 2 1 := by
              ext i; fin_cases i <;> (simp [h0.1, h0.2]; try omega)
            rwa [← heq]
          rw [Fin.prod_univ_three]; rcases hex with h0 | h0 <;> simp [zero_pow h0]
      rw [hev, MvPolynomial.coeff_pderiv] at h
      simpa [add_comm] using h
    apply MvPolynomial.funext; intro u
    rw [MvPolynomial.eval_eq']
    have hsub : G.support ⊆
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2} := by
      intro e he
      have hdeg : e 0 + e 1 + e 2 = 2 := by
        have hw := hG_hom (MvPolynomial.mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
      have hne := MvPolynomial.mem_support_iff.mp he
      have hcases : (e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 0) ∨ (e 0 = 1 ∧ e 1 = 1 ∧ e 2 = 0) ∨
          (e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 0) ∨ (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 1) ∨
          (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 1) ∨ (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 2) := by omega
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · have : e = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [h0, h1, h2]
        simp [this]
      · have : e = Finsupp.single 0 1 + Finsupp.single 1 1 := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        simp [this]
      · have : e = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [h0, h1, h2]
        simp [this]
      · exfalso; apply hne
        have : e = Finsupp.single 0 1 + Finsupp.single 2 1 := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [this]; exact hXZ0
      · exfalso; apply hne
        have : e = Finsupp.single 1 1 + Finsupp.single 2 1 := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [this]; exact hYZ0
      · exfalso; apply hne
        have : e = Finsupp.single 2 2 := by ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [this]; exact hZ0
    rw [Finset.sum_subset hsub (fun e _ hnot ↦ by simp [MvPolynomial.notMem_support_iff.mp hnot])]
    have hd1 : Finsupp.single (0 : Fin 3) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro h; have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
    have hd2 : Finsupp.single (0 : Fin 3) 2 ≠ Finsupp.single 1 2 := by
      intro h; have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
    have hd3 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 2 := by
      intro h; have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
    rw [Finset.sum_insert (by simp [hd1, hd2]), Finset.sum_insert (by simp [hd3]),
      Finset.sum_singleton]
    simp only [Fin.prod_univ_three, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, a, b, c]
    simp; ring
  have hnot_unit_lin : ∀ (α β : ℂ), (α ≠ 0 ∨ β ≠ 0) →
      ¬ IsUnit (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 :
        MvPolynomial (Fin 3) ℂ) := by
    intro α β _ hu
    have h0 := hu.map (MvPolynomial.eval (0 : Fin 3 → ℂ))
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply,
      mul_zero, add_zero] at h0
    exact zero_ne_one (isUnit_zero_iff.mp h0)
  by_cases ha : a = 0
  · have hfac : G = MvPolynomial.X 1 * (MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1) := by rw [hG_eq, ha, map_zero, zero_mul, zero_add]; ring
    have hbc : b ≠ 0 ∨ c ≠ 0 := by
      by_contra h0; push Not at h0
      exact hG_irr.ne_zero (by rw [hfac, h0.1, h0.2]; simp)
    rcases hG_irr.isUnit_or_isUnit hfac with h1 | h2
    · exact hnot_unit_lin 0 1 (Or.inr one_ne_zero) (by simpa using h1)
    · exact hnot_unit_lin b c hbc h2
  · let Q : Polynomial ℂ :=
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    have hQ_deg : Q.degree ≠ 0 := by
      intro h0
      have hnd := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      have hc2 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < 2)
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ 2 by decide,
        show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, add_zero] at hc2
      exact ha hc2
    obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root Q hQ_deg
    have hr₁_eq : a * r₁ ^ 2 + b * r₁ + c = 0 := by simpa [Q, Polynomial.IsRoot] using hr₁
    let r₂ : ℂ := -(b / a) - r₁
    have hsum : a * (r₁ + r₂) = -b := by dsimp [r₂]; field_simp [ha]; ring
    have hprod : a * r₁ * r₂ = c := by
      dsimp [r₂]; field_simp [ha]; linear_combination -hr₁_eq
    have hfac : G = (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C (-a * r₁) * MvPolynomial.X 1) *
        (MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C (-r₂) * MvPolynomial.X 1) := by
      rw [hG_eq]
      apply MvPolynomial.funext; intro u
      simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      linear_combination (u 0 * u 1) * hsum + u 1 ^ 2 * (-hprod)
    rcases hG_irr.isUnit_or_isUnit hfac with h1 | h2
    · exact hnot_unit_lin a (-a * r₁) (Or.inl ha) h1
    · exact hnot_unit_lin 1 (-r₂) (Or.inl one_ne_zero) h2

/-! ## 4. Smooth Projective Curve Implies `(F_X, F_Y, F_Z)` Is a Regular Sequence -/

/-- UFD coprime cancellation: if `a, b` share no irreducible factor in a UFD, then
`a ∣ x * b → a ∣ x`. -/
lemma ufd_dvd_of_dvd_mul_right {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {a b x : R} (ha : a ≠ 0)
    (hcop : ∀ g : R, Irreducible g → g ∣ a → ¬ g ∣ b)
    (hdvd : a ∣ x * b) : a ∣ x := by
  induction a using WfDvdMonoid.induction_on_irreducible generalizing x with
  | zero => exact absurd rfl ha
  | unit u hu => exact hu.dvd
  | mul q p hq0 hp ih =>
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    have hp_dvd : p ∣ x * b := dvd_trans (dvd_mul_right p q) hdvd
    have hnp : ¬ p ∣ b := hcop p hp (dvd_mul_right p q)
    have hpx : p ∣ x := (hp_prime.dvd_or_dvd hp_dvd).resolve_right hnp
    rcases hpx with ⟨x', rfl⟩
    have hq_dvd : q ∣ x' * b := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, mul_left_cancel₀ hp.ne_zero ?_⟩
      calc p * (x' * b) = (p * x') * b := by ring
        _ = (p * q) * k := hk
        _ = p * (q * k) := by ring
    have hq_cop : ∀ g : R, Irreducible g → g ∣ q → ¬ g ∣ b := fun g hg hgq ↦
      hcop g hg (dvd_mul_of_dvd_right hgq p)
    rcases ih hq0 hq_cop hq_dvd with ⟨w, hw⟩
    exact ⟨w, by rw [hw]; ring⟩

/-- Homogenization of `f ∈ ℂ[y, z]` of degree `≤ k` into `ℂ[X, Y, Z]` with homogenizing
variable `X 0`. -/
noncomputable def homogX0 (k : ℕ) (f : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ e ∈ f.support,
    MvPolynomial.monomial
      (Finsupp.single 0 (k - (e 0 + e 1)) + Finsupp.single 1 (e 0) + Finsupp.single 2 (e 1))
      (f.coeff e)

lemma homogX0_isHomogeneous {k : ℕ} {f : MvPolynomial (Fin 2) ℂ} (hf : f.totalDegree ≤ k) :
    (homogX0 k f).IsHomogeneous k := by
  unfold homogX0
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ k := by
    have h := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx),
    Fin.sum_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
    add_zero, zero_add]
  omega

lemma evalX0One_homogX0 {k : ℕ} {f : MvPolynomial (Fin 2) ℂ} :
    MvPolynomial.aeval ![1, MvPolynomial.X 0, MvPolynomial.X 1] (homogX0 k f) = f := by
  unfold homogX0
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero, zero_add]
  have hne02 : (0 : Fin 3) ≠ 2 := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hne20 : (2 : Fin 3) ≠ 0 := by decide
  have hne21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [hne02, hne12, hne20, hne21, ↓reduceIte, add_zero, zero_add, one_pow, one_mul]
  rw [← MvPolynomial.monomial_zero', MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow,
    MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
  have heq : (0 : Fin 2 →₀ ℕ) + (e 0 • Finsupp.single (0 : Fin 2) 1 + e 1 • Finsupp.single 1 1) = e := by
    ext i; fin_cases i <;> simp
  rw [heq]; congr 1; ring

/-- Two homogeneous polynomials of the same degree in `ℂ[X, Y, Z]` that agree at `X 0 = 1`
are equal. -/
lemma eq_of_isHomogeneous_evalX0One_eq {d : ℕ} {P Q : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (heq : MvPolynomial.aeval ![(1 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 0, MvPolynomial.X 1] P =
           MvPolynomial.aeval ![(1 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 0, MvPolynomial.X 1] Q) :
    P = Q := by
  have hev_nz : ∀ x y z : ℂ, x ≠ 0 → MvPolynomial.eval ![x, y, z] (P - Q) = 0 := by
    intro x y z hx
    have hscale : (![x, y, z] : Fin 3 → ℂ) = x • ![1, y / x, z / x] := by
      funext i; fin_cases i <;> simp <;> field_simp [hx]
    rw [map_sub, hscale, eval_smul_of_isHomogeneous hP, eval_smul_of_isHomogeneous hQ]
    have h1 : MvPolynomial.eval ![1, y / x, z / x] P = MvPolynomial.eval ![1, y / x, z / x] Q := by
      have hc := congr_arg (MvPolynomial.eval ![y / x, z / x]) heq
      rw [mvEval_aeval_eq, mvEval_aeval_eq] at hc
      have harg : (fun i ↦ MvPolynomial.eval ![y / x, z / x]
          (![1, MvPolynomial.X 0, MvPolynomial.X 1] i : MvPolynomial (Fin 2) ℂ)) =
          ![1, y / x, z / x] := by funext i; fin_cases i <;> simp
      simpa [harg] using hc
    rw [h1, sub_self]
  apply sub_eq_zero.mp
  apply MvPolynomial.funext; intro u
  rw [map_zero]
  by_cases hu0 : u 0 ≠ 0
  · have hu : ![u 0, u 1, u 2] = u := by funext i; fin_cases i <;> rfl
    rw [← hu]; exact hev_nz (u 0) (u 1) (u 2) hu0
  · push Not at hu0
    let R : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (u 1), Polynomial.C (u 2)] (P - Q)
    have hR_eval : ∀ x : ℂ, R.eval x = MvPolynomial.eval ![x, u 1, u 2] (P - Q) := by
      intro x; simp only [R]; rw [polyEval_mvEval₂_eq]; have harg : (fun i ↦ Polynomial.eval x (![Polynomial.X, Polynomial.C (u 1), Polynomial.C (u 2)] i)) = ![x, u 1, u 2] := by funext i; fin_cases i <;> simp
      rw [harg]
    have hR0 : R = 0 := by
      by_contra hne
      obtain ⟨x, -, hx⟩ := Set.Infinite.exists_notMem_finite
        (Set.infinite_univ (α := ℂ))
        ((Finset.finite_toSet R.roots.toFinset).union (Set.finite_singleton (0 : ℂ)))
      have hx0 : x ≠ 0 := fun h ↦ hx (Or.inr h)
      have hroot : R.IsRoot x := by rw [Polynomial.IsRoot, hR_eval]; exact hev_nz x (u 1) (u 2) hx0
      exact hx (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)))
    have hu : ![u 0, u 1, u 2] = u := by funext i; fin_cases i <;> rfl
    rw [← hu, ← hR_eval, hR0, Polynomial.eval_zero]

/-- A smooth projective curve `F` of degree `d ≥ 2` has `(F_X, F_Y, F_Z)` forming a
regular sequence of length 3 in `ℂ[X, Y, Z]`. -/
theorem isSmoothProjectiveCurve_isRegularSeq3 {d : ℕ} (hd : 2 ≤ d)
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hsm : IsSmoothProjectiveCurve F) :
    IsRegularSeq3 (MvPolynomial.pderiv 0 F) (MvPolynomial.pderiv 1 F) (MvPolynomial.pderiv 2 F) := by
  set a := MvPolynomial.pderiv 0 F
  set b := MvPolynomial.pderiv 1 F
  set c := MvPolynomial.pderiv 2 F
  have hpd_hom : ∀ i : Fin 3, (MvPolynomial.pderiv i F).IsHomogeneous (d - 1) := fun i e he ↦ by
    rw [MvPolynomial.coeff_pderiv] at he
    have hne : F.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have hw := hF hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hw ⊢
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Pi.one_apply, smul_eq_mul, mul_one] at hw ⊢
    fin_cases i <;> simp at hw ⊢ <;> omega
  have ha_hom : a.IsHomogeneous (d - 1) := hpd_hom 0
  have hb_hom : b.IsHomogeneous (d - 1) := hpd_hom 1
  have hc_hom : c.IsHomogeneous (d - 1) := hpd_hom 2
  have ha0 : a ≠ 0 := by
    intro h0
    by_cases hb0 : b = 0
    · by_cases hc0 : c = 0
      · rcases hsm ![1, 0, 0] (by intro h; have := congr_fun h 0; simp at this) with h | h | h <;>
          simp [a, b, c, h0, hb0, hc0] at h
      · obtain ⟨x, y, hxy, hcy⟩ := exists_nonzero_root_homog2 (by omega : 1 ≤ d - 1)
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0] c) (by
            have h1 : ∀ P : MvPolynomial (Fin 3) ℂ, P.IsHomogeneous (d - 1) →
                (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℂ)] P).IsHomogeneous (d - 1) := by
              intro P hP
              rw [P.as_sum]; simp only [map_sum]
              refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
              have hdeg : e 0 + e 1 + e 2 = d - 1 := by
                have hw := hP (MvPolynomial.mem_support_iff.mp he)
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
              simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
              rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
                Fin.prod_univ_three]
              by_cases he2 : e 2 = 0
              · simp only [he2, pow_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.head_cons]
                have h2 := ((MvPolynomial.isHomogeneous_C _ (P.coeff e)).mul
                  ((MvPolynomial.isHomogeneous_X _ (0 : Fin 2)).pow (e 0))).mul
                  ((MvPolynomial.isHomogeneous_X _ (1 : Fin 2)).pow (e 1))
                have hsum : 0 + 1 * e 0 + 1 * e 1 = d - 1 := by omega
                rw [← mul_assoc]; rwa [hsum] at h2
              · simp [zero_pow he2, MvPolynomial.isHomogeneous_zero]
            exact h1 c hc_hom)
        have hp0 : (![x, y, 0] : Fin 3 → ℂ) ≠ 0 := by
          intro h; rcases hxy with hx | hy
          · exact hx (by simpa using congr_fun h 0)
          · exact hy (by simpa using congr_fun h 1)
        have hcp : MvPolynomial.eval ![x, y, 0] c = 0 := by
          have harg : (fun i ↦ MvPolynomial.eval ![x, y] (![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℂ)] i)) = ![x, y, 0] := by funext i; fin_cases i <;> simp
          rw [← harg, ← mvEval_aeval_eq]; exact hcy
        rcases hsm ![x, y, 0] hp0 with h | h | h
        · simp [a, h0] at h
        · simp [b, hb0] at h
        · exact h hcp
    · by_cases hc0 : c = 0
      · obtain ⟨p, hp0, hbp, _⟩ := exists_common_projective_root (by omega) (by omega)
          hb_hom hb_hom hb0 hb0
        rcases hsm p hp0 with h | h | h
        · simp [a, h0] at h
        · exact h hbp
        · simp [c, hc0] at h
      · obtain ⟨p, hp0, hbp, hcp⟩ := exists_common_projective_root (by omega) (by omega)
          hb_hom hc_hom hb0 hc0
        rcases hsm p hp0 with h | h | h
        · simp [a, h0] at h
        · exact h hbp
        · exact h hcp
  have hb0 : b ≠ 0 := by
    intro h0
    by_cases hc0 : c = 0
    · obtain ⟨p, hp0, hap, _⟩ := exists_common_projective_root (by omega) (by omega)
        ha_hom ha_hom ha0 ha0
      rcases hsm p hp0 with h | h | h
      · exact h hap
      · simp [b, h0] at h
      · simp [c, hc0] at h
    · obtain ⟨p, hp0, hap, hcp⟩ := exists_common_projective_root (by omega) (by omega)
        ha_hom hc_hom ha0 hc0
      rcases hsm p hp0 with h | h | h
      · exact h hap
      · simp [b, h0] at h
      · exact h hcp
  have hc0 : c ≠ 0 := by
    intro h0
    obtain ⟨p, hp0, hap, hbp⟩ := exists_common_projective_root (by omega) (by omega)
      ha_hom hb_hom ha0 hb0
    rcases hsm p hp0 with h | h | h
    · exact h hap
    · exact h hbp
    · simp [c, h0] at h
  have hab_cop : ∀ g : MvPolynomial (Fin 3) ℂ, Irreducible g → g ∣ a → ¬ g ∣ b := by
    intro g hgirr hga hgb
    obtain ⟨k, hg_hom⟩ := isHomogeneous_of_dvd_homogeneous ha_hom ha0 hga
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hg_hom
      have hgC : g = MvPolynomial.C (g.coeff 0) := by
        ext e; rw [MvPolynomial.coeff_C]
        split_ifs with he
        · subst he; rfl
        · by_contra hne
          have hdeg : e 0 + e 1 + e 2 = 0 := by
            have hw := hg_hom hne
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
          apply he; ext i; fin_cases i <;> simp <;> omega
      have hgc0 : g.coeff 0 ≠ 0 := fun h ↦ hgirr.ne_zero (by rw [hgC, h, map_zero])
      exact hgirr.not_isUnit (by rw [hgC]; exact (isUnit_iff_ne_zero.mpr hgc0).map MvPolynomial.C)
    obtain ⟨p, hp0, hgp, hcp⟩ := exists_common_projective_root hk_pos (by omega)
      hg_hom hc_hom hgirr.ne_zero hc0
    rcases hga with ⟨q1, hq1⟩
    rcases hgb with ⟨q2, hq2⟩
    have hap : MvPolynomial.eval p a = 0 := by rw [hq1, map_mul, hgp, zero_mul]
    have hbp : MvPolynomial.eval p b = 0 := by rw [hq2, map_mul, hgp, zero_mul]
    rcases hsm p hp0 with h | h | h
    · exact h hap
    · exact h hbp
    · exact h hcp
  refine ⟨fun x hx ↦ (mul_eq_zero.mp hx).resolve_right ha0,
    fun x y hxy ↦ ?_, fun x y z hxyz ↦ ?_⟩
  · have hdvd : a ∣ x := ufd_dvd_of_dvd_mul_right ha0 hab_cop ⟨y, by linear_combination hxy⟩
    rcases hdvd with ⟨w, rfl⟩
    exact ⟨w, mul_comm _ _⟩
  · -- Part 3: `x * c = y * a + z * b → x ∈ (a, b)`.
    have hAB : a * b ≠ 0 := mul_ne_zero ha0 hb0
    have ⟨q, hq⟩ : ∃ q : Fin 3 → ℂ, MvPolynomial.eval q (a * b) ≠ 0 := by
      by_contra h0; push Not at h0
      exact hAB (MvPolynomial.funext fun q ↦ by rw [h0 q, map_zero])
    rw [map_mul] at hq
    have haq : MvPolynomial.eval q a ≠ 0 := left_ne_zero_of_mul hq
    have hbq : MvPolynomial.eval q b ≠ 0 := right_ne_zero_of_mul hq
    have hq0 : q ≠ 0 := by
      intro h0; subst h0
      have hsc := eval_smul_of_isHomogeneous ha_hom 0 0
      rw [zero_smul, zero_pow (by omega : d - 1 ≠ 0), zero_mul] at hsc
      exact haq hsc
    obtain ⟨M₁, hM₁det, hM₁col⟩ := exists_gl3_col2 q hq0
    let a₁ := linAlgHom3 M₁ a
    let b₁ := linAlgHom3 M₁ b
    have ha₁_hom : a₁.IsHomogeneous (d - 1) := isHomogeneous_linAlgHom3 M₁ ha_hom
    have hb₁_hom : b₁.IsHomogeneous (d - 1) := isHomogeneous_linAlgHom3 M₁ hb_hom
    have hM₁e2 : M₁.mulVec ![0, 0, 1] = q := by
      funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM₁col i]
    have ha₁_001 : MvPolynomial.eval ![0, 0, 1] a₁ ≠ 0 := by
      rw [eval_linAlgHom3, hM₁e2]; exact haq
    have hb₁_001 : MvPolynomial.eval ![0, 0, 1] b₁ ≠ 0 := by
      rw [eval_linAlgHom3, hM₁e2]; exact hbq
    have hb₁_ne : b₁ ≠ 0 := fun h ↦ hb₁_001 (by rw [h, map_zero])
    have hab₁_cop : ∀ g : MvPolynomial (Fin 3) ℂ, Irreducible g → g ∣ b₁ → ¬ g ∣ a₁ := by
      intro g hgirr hgb hga
      let g' := linAlgHom3 M₁⁻¹ g
      have hg'_irr : Irreducible g' := by
        refine ⟨fun hu ↦ hgirr.not_isUnit ?_, fun u v huv ↦ ?_⟩
        · have h1 := hu.map (linAlgHom3 M₁)
          rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.nonsing_inv_mul M₁ hM₁det,
            linAlgHom3_one] at h1
          exact h1
        · have h1 := congr_arg (linAlgHom3 M₁) huv
          rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.nonsing_inv_mul M₁ hM₁det,
            linAlgHom3_one, AlgHom.id_apply, map_mul] at h1
          rcases hgirr.isUnit_or_isUnit h1 with hu | hv
          · left
            have := hu.map (linAlgHom3 M₁⁻¹)
            rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M₁ hM₁det,
              linAlgHom3_one] at this
            exact this
          · right
            have := hv.map (linAlgHom3 M₁⁻¹)
            rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M₁ hM₁det,
              linAlgHom3_one] at this
            exact this
      have hg'a : g' ∣ a := by
        rcases hga with ⟨w, hw⟩
        refine ⟨linAlgHom3 M₁⁻¹ w, ?_⟩
        have h1 := congr_arg (linAlgHom3 M₁⁻¹) hw
        rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M₁ hM₁det,
          linAlgHom3_one, AlgHom.id_apply, map_mul] at h1
        exact h1
      have hg'b : g' ∣ b := by
        rcases hgb with ⟨w, hw⟩
        refine ⟨linAlgHom3 M₁⁻¹ w, ?_⟩
        have h1 := congr_arg (linAlgHom3 M₁⁻¹) hw
        rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M₁ hM₁det,
          linAlgHom3_one, AlgHom.id_apply, map_mul] at h1
        exact h1
      exact hab_cop g' hg'_irr hg'a hg'b
    let Res : MvPolynomial (Fin 2) ℂ :=
      (sylvesterMat (d - 1) (d - 1) (toPolyZ a₁) (toPolyZ b₁)).det
    have hRes_ne : Res ≠ 0 := by
      intro hRes0
      let K := FractionRing (MvPolynomial (Fin 2) ℂ)
      let ι := algebraMap (MvPolynomial (Fin 2) ℂ) K
      let aK := (toPolyZ a₁).map ι
      let bK := (toPolyZ b₁).map ι
      have hdetK : (sylvesterMat (d - 1) (d - 1) aK bK).det = 0 := by
        dsimp only [Res] at hRes0; rw [← sylvesterMat_map]; erw [← RingHom.map_det]; rw [hRes0, map_zero]
      have haK_le : aK.natDegree ≤ d - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk; simp [aK, Polynomial.coeff_map, (toPolyZ_coeff_isHomogeneous ha₁_hom k).2 hk]
      have hbK_le : bK.natDegree ≤ d - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk; simp [bK, Polynomial.coeff_map, (toPolyZ_coeff_isHomogeneous hb₁_hom k).2 hk]
      obtain ⟨U, V, hUV, hU_deg, _, hrelK⟩ :=
        sylvester_kernel_gives_relation (by omega) (by omega) haK_le hbK_le hdetK
      have hclear : ∀ P : Polynomial K,
          ∃ (D : MvPolynomial (Fin 2) ℂ) (P' : Polynomial (MvPolynomial (Fin 2) ℂ)),
          D ≠ 0 ∧ P'.map ι = Polynomial.C (ι D) * P ∧ (∀ k, P.coeff k = 0 → P'.coeff k = 0) := by
        intro P
        have hcoeff : ∀ k ∈ Finset.range (P.natDegree + 1),
            ∃ (num den : MvPolynomial (Fin 2) ℂ), den ≠ 0 ∧ ι den * P.coeff k = ι num := by
          intro k _
          obtain ⟨⟨num, den⟩, hnd⟩ :=
            IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) ℂ)) (P.coeff k)
          exact ⟨num, den.1, nonZeroDivisors.ne_zero den.2, by linear_combination hnd⟩
        choose num den hden_ne hden_eq using hcoeff
        let D : MvPolynomial (Fin 2) ℂ :=
          ∏ k ∈ Finset.range (P.natDegree + 1),
            if hk : k ∈ Finset.range (P.natDegree + 1) then den k hk else 1
        have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk ↦ by simp [hk, hden_ne k hk]
        let P' : Polynomial (MvPolynomial (Fin 2) ℂ) :=
          ∑ k ∈ Finset.range (P.natDegree + 1),
            if hk : k ∈ Finset.range (P.natDegree + 1) then
              Polynomial.C (num k hk * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase k,
                if hj : j ∈ Finset.range (P.natDegree + 1) then den j hj else 1) * Polynomial.X ^ k
            else 0
        refine ⟨D, P', hD_ne, ?_, ?_⟩
        · ext k
          rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
          simp only [P', Polynomial.finsetSum_coeff]
          by_cases hk : k ∈ Finset.range (P.natDegree + 1)
          · rw [Finset.sum_eq_single k]
            · simp only [hk, ↓reduceDIte]
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              simp only [↓reduceIte, mul_one, map_mul]
              have hD_split : D = den k hk * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase k,
                  if hj : j ∈ Finset.range (P.natDegree + 1) then den j hj else 1 := by
                dsimp only [D]
                rw [← Finset.mul_prod_erase _ _ hk]
                simp [hk]
              rw [hD_split, map_mul]
              linear_combination (ι (∏ j ∈ (Finset.range (P.natDegree + 1)).erase k,
                if hj : j ∈ Finset.range (P.natDegree + 1) then den j hj else 1)) * (hden_eq k hk).symm
            · intro j hj hjk
              simp only [hj, ↓reduceDIte, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, show k ≠ j by exact Ne.symm hjk, ↓reduceIte, mul_zero]
            · intro hnot; exact absurd hk hnot
          · have hgt : P.natDegree < k := by rw [Finset.mem_range] at hk; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
            have h0 : P'.coeff k = 0 := by
              simp only [P', Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              simp only [hj, ↓reduceDIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              rw [Finset.mem_range] at hj
              simp [show k ≠ j by omega]
            simp only [P', Polynomial.finsetSum_coeff] at h0
            rw [h0, map_zero]
        · intro k hk0
          simp only [P', Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [hj, ↓reduceDIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs with hkj
          · subst hkj
            have h1 := hden_eq k hj
            rw [hk0, mul_zero] at h1
            have hnum0 : num k hj = 0 :=
              IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) K (by rw [← h1, map_zero])
            simp [hnum0]
          · ring
      obtain ⟨D₁, U', hD₁, hU'_map, hU'_zero⟩ := hclear U
      obtain ⟨D₂, V', hD₂, hV'_map, _⟩ := hclear V
      let U'' := Polynomial.C D₂ * U'
      let V'' := Polynomial.C D₁ * V'
      have hrel_poly : U'' * toPolyZ a₁ + V'' * toPolyZ b₁ = 0 := by
        apply Polynomial.map_injective ι (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) K)
        simp only [U'', V'', Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_zero, hU'_map, hV'_map]
        change Polynomial.C (ι D₂) * (Polynomial.C (ι D₁) * U) * aK +
          Polynomial.C (ι D₁) * (Polynomial.C (ι D₂) * V) * bK = 0
        linear_combination Polynomial.C (ι D₁) * Polynomial.C (ι D₂) * hrelK
      have hrel3 : fromPolyZ U'' * a₁ + fromPolyZ V'' * b₁ = 0 := by
        have h := congr_arg fromPolyZ hrel_poly
        simp only [map_add, map_mul, map_zero, fromPolyZ_toPolyZ] at h
        exact h
      have hU''_ne : U'' ≠ 0 := by
        have hU_ne : U ≠ 0 := by
          intro h0; rw [h0, zero_mul, zero_add] at hrelK
          have hbK0 : bK ≠ 0 := fun hb0' ↦ by
            have hc := congr_arg (fun p : Polynomial K ↦ p.coeff (d - 1)) hb0'
            simp only [bK, Polynomial.coeff_map, Polynomial.coeff_zero, toPolyZ_coeff_top hb₁_hom] at hc
            have h0' : MvPolynomial.C (MvPolynomial.eval ![0, 0, 1] b₁) = 0 :=
              IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) K (by rw [map_zero]; exact hc)
            exact hb₁_001 (MvPolynomial.C_eq_zero.mp h0')
          exact hUV.elim (· h0) (fun hV ↦ (mul_ne_zero hV hbK0) hrelK)
        intro h0
        have hm := congr_arg (Polynomial.map ι) h0
        simp only [U'', Polynomial.map_mul, Polynomial.map_C, Polynomial.map_zero, hU'_map] at hm
        have hD12 : Polynomial.C (ι D₂) * Polynomial.C (ι D₁) ≠ 0 := by
          rw [← map_mul]; exact Polynomial.C_ne_zero.mpr (by
            intro hc; exact mul_ne_zero hD₂ hD₁
              (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) K (by rw [map_mul, hc, map_zero])))
        exact (mul_ne_zero hD12 hU_ne) (by linear_combination hm)
      have hb₁_dvd : b₁ ∣ fromPolyZ U'' :=
        ufd_dvd_of_dvd_mul_right hb₁_ne hab₁_cop ⟨-(fromPolyZ V''), by linear_combination hrel3⟩
      rcases hb₁_dvd with ⟨W, hW⟩
      have hUW : U'' = toPolyZ b₁ * toPolyZ W := by
        have h := congr_arg toPolyZ hW
        rw [toPolyZ_fromPolyZ, map_mul] at h
        exact h
      have hW_ne : toPolyZ W ≠ 0 := fun h0 ↦ hU''_ne (by rw [hUW, h0, mul_zero])
      have htb_ne : toPolyZ b₁ ≠ 0 := fun h0 ↦ hU''_ne (by rw [hUW, h0, zero_mul])
      have htb_deg : (toPolyZ b₁).natDegree = d - 1 := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          exact fun k hk ↦ (toPolyZ_coeff_isHomogeneous hb₁_hom k).2 hk
        · rw [toPolyZ_coeff_top hb₁_hom]; exact MvPolynomial.C_ne_zero.mpr hb₁_001
      have hdeg_mul : U''.natDegree = (toPolyZ b₁).natDegree + (toPolyZ W).natDegree := by
        rw [hUW]; exact Polynomial.natDegree_mul htb_ne hW_ne
      have hU''_lt : U''.natDegree < d - 1 := by
        by_contra hge
        have hle' : d - 1 ≤ U''.natDegree := by omega
        have hc : U''.coeff U''.natDegree = 0 := by
          have h1 : U''.coeff U''.natDegree = D₂ * U'.coeff U''.natDegree := Polynomial.coeff_C_mul _
          rw [h1, hU'_zero _ (hU_deg _ hle'), mul_zero]
        exact (Polynomial.leadingCoeff_ne_zero.mpr hU''_ne) hc
      omega
    -- Pick `u ∈ ℂ²` with `eval u Res ≠ 0`, rotate `u` to `(0, 1)`.
    have ⟨u, hu⟩ : ∃ u : Fin 2 → ℂ, MvPolynomial.eval u Res ≠ 0 := by
      by_contra h0; push Not at h0
      exact hRes_ne (MvPolynomial.funext fun u ↦ by rw [h0 u, map_zero])
    have hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h0; push Not at h0
      have hRes_hom : Res.IsHomogeneous ((d - 1) * (d - 1)) :=
        sylvester_det_isHomogeneous ha₁_hom hb₁_hom
      have hu0 : u = 0 := by funext i; fin_cases i <;> simp [h0.1, h0.2]
      rw [hu0] at hu
      have hsc := eval_smul_of_isHomogeneous hRes_hom 0 0
      rw [zero_smul, zero_pow (Nat.mul_ne_zero (by omega) (by omega) : (d - 1) * (d - 1) ≠ 0), zero_mul] at hsc
      exact hu hsc
    have hM₂_ex : ∃ M₂ : Matrix (Fin 3) (Fin 3) ℂ,
        IsUnit M₂.det ∧
        (∀ y z : ℂ, M₂.mulVec ![0, y, z] = ![y * u 0, y * u 1, z]) := by
      by_cases hu1 : u 1 ≠ 0
      · refine ⟨Matrix.of ![![1, u 0, 0], ![0, u 1, 0], ![0, 0, 1]], ?_, fun y z ↦ ?_⟩
        · rw [Matrix.det_fin_three]; simp [hu1]
        · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
      · have hu0 : u 0 ≠ 0 := hu_nz.resolve_right hu1
        refine ⟨Matrix.of ![![0, u 0, 0], ![1, u 1, 0], ![0, 0, 1]], ?_, fun y z ↦ ?_⟩
        · rw [Matrix.det_fin_three]; simp [hu0]
        · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    obtain ⟨M₂, hM₂det, hM₂vec⟩ := hM₂_ex
    let M := M₁ * M₂
    have hMdet : IsUnit M.det := by rw [Matrix.det_mul]; exact hM₁det.mul hM₂det
    let a₂ := linAlgHom3 M a
    let b₂ := linAlgHom3 M b
    let c₂ := linAlgHom3 M c
    let x₂ := linAlgHom3 M x
    let y₂ := linAlgHom3 M y
    let z₂ := linAlgHom3 M z
    have ha₂_hom : a₂.IsHomogeneous (d - 1) := isHomogeneous_linAlgHom3 M ha_hom
    have hb₂_hom : b₂.IsHomogeneous (d - 1) := isHomogeneous_linAlgHom3 M hb_hom
    have hc₂_hom : c₂.IsHomogeneous (d - 1) := isHomogeneous_linAlgHom3 M hc_hom
    have hxyz₂ : x₂ * c₂ = y₂ * a₂ + z₂ * b₂ := by
      have h := congr_arg (linAlgHom3 M) hxyz
      simpa only [map_mul, map_add] using h
    -- `a₂(0, y, z) = 0 ∧ b₂(0, y, z) = 0 → y = 0 ∧ z = 0`.
    have hno_root_X0 : ∀ y z : ℂ,
        MvPolynomial.eval ![0, y, z] a₂ = 0 → MvPolynomial.eval ![0, y, z] b₂ = 0 →
        y = 0 ∧ z = 0 := by
      intro y z ha2 hb2
      have ha1' : MvPolynomial.eval ![y * u 0, y * u 1, z] a₁ = 0 := by
        rw [← hM₂vec y z, ← eval_linAlgHom3, ← AlgHom.comp_apply, linAlgHom3_comp]
        exact ha2
      have hb1' : MvPolynomial.eval ![y * u 0, y * u 1, z] b₁ = 0 := by
        rw [← hM₂vec y z, ← eval_linAlgHom3, ← AlgHom.comp_apply, linAlgHom3_comp]
        exact hb2
      by_cases hy : y = 0
      · subst hy
        simp only [zero_mul] at ha1'
        by_contra hz
        have hz0 : z ≠ 0 := fun h ↦ hz ⟨rfl, h⟩
        have hsc : (![0, 0, z] : Fin 3 → ℂ) = z • ![0, 0, 1] := by funext i; fin_cases i <;> simp
        rw [hsc, eval_smul_of_isHomogeneous ha₁_hom] at ha1'
        exact ha₁_001 ((mul_eq_zero.mp ha1').resolve_left (pow_ne_zero _ hz0))
      · exfalso
        let r := z / y
        have hsc : (![y * u 0, y * u 1, z] : Fin 3 → ℂ) = y • ![u 0, u 1, r] := by
          funext i; fin_cases i <;> simp [r] <;> field_simp [hy]
        rw [hsc, eval_smul_of_isHomogeneous ha₁_hom] at ha1'
        rw [hsc, eval_smul_of_isHomogeneous hb₁_hom] at hb1'
        have har : ((toPolyZ a₁).map (MvPolynomial.eval u)).eval r = 0 := by
          have hu' : ![u 0, u 1] = u := by funext i; fin_cases i <;> rfl
          rw [← hu', toPolyZ_eval]
          exact (mul_eq_zero.mp ha1').resolve_left (pow_ne_zero _ hy)
        have hbr : ((toPolyZ b₁).map (MvPolynomial.eval u)).eval r = 0 := by
          have hu' : ![u 0, u 1] = u := by funext i; fin_cases i <;> rfl
          rw [← hu', toPolyZ_eval]
          exact (mul_eq_zero.mp hb1').resolve_left (pow_ne_zero _ hy)
        have haZ_le : ((toPolyZ a₁).map (MvPolynomial.eval u)).natDegree ≤ d - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk; simp [Polynomial.coeff_map, (toPolyZ_coeff_isHomogeneous ha₁_hom k).2 hk]
        have hbZ_le : ((toPolyZ b₁).map (MvPolynomial.eval u)).natDegree ≤ d - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk; simp [Polynomial.coeff_map, (toPolyZ_coeff_isHomogeneous hb₁_hom k).2 hk]
        have hdet0 := sylvester_det_eq_zero_of_common_root (by omega) (by omega) haZ_le hbZ_le r har hbr
        rw [← sylvesterMat_map] at hdet0; erw [← RingHom.map_det] at hdet0
        exact hu hdet0
    -- Step B: `X 0` is a non-zerodivisor mod `(a₂, b₂)`.
    let ev0 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]
    let liftYZ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 2]
    have hev0_eval : ∀ (P : MvPolynomial (Fin 3) ℂ) (y z : ℂ),
        MvPolynomial.eval ![y, z] (ev0 P) = MvPolynomial.eval ![0, y, z] P := by
      intro P y z
      dsimp only [ev0]; rw [mvEval_aeval_eq]
      have harg : (fun i ↦ MvPolynomial.eval ![y, z] (![(0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 0, MvPolynomial.X 1] i)) = ![0, y, z] := by funext i; fin_cases i <;> simp
      rw [harg]
    have hev0_lift : ∀ q : MvPolynomial (Fin 2) ℂ, ev0 (liftYZ q) = q := by
      intro q
      apply MvPolynomial.funext; intro v
      rw [← (show ![v 0, v 1] = v from by funext i; fin_cases i <;> rfl), hev0_eval]
      dsimp only [liftYZ]; rw [mvEval_aeval_eq]
      have harg : (fun i ↦ MvPolynomial.eval ![0, v 0, v 1] (![MvPolynomial.X 1, MvPolynomial.X 2] i : MvPolynomial (Fin 3) ℂ)) = ![v 0, v 1] := by funext i; fin_cases i <;> simp
      rw [harg]
    have hev0_dvd_X0 : ∀ P : MvPolynomial (Fin 3) ℂ, ev0 P = 0 → MvPolynomial.X 0 ∣ P := by
      intro P hP0
      refine ⟨∑ e ∈ P.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (P.coeff e), ?_⟩
      conv_lhs => rw [P.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he0 : 1 ≤ e 0 := by
        by_contra h0
        have he0' : e 0 = 0 := by omega
        have hc := congr_arg (fun q : MvPolynomial (Fin 2) ℂ ↦
          q.coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2))) hP0
        rw [AddMonoidAlgebra.coeff_zero] at hc
        have hev_c : (ev0 P).coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2)) = P.coeff e := by
          conv_lhs => rw [P.as_sum, map_sum]
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
          · simp only [ev0, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
            rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
              Fin.prod_univ_three]
            simp only [he0', pow_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [← MvPolynomial.monomial_zero', MvPolynomial.X, MvPolynomial.X,
              MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
            have hadd : (0 : Fin 2 →₀ ℕ) + (e 1 • Finsupp.single 0 1 + e 2 • Finsupp.single 1 1) =
                Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2) := by
              ext i; fin_cases i <;> simp
            rw [hadd]; simp
          · intro e' _ hne
            simp only [ev0, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
            rw [Finsupp.prod_of_support_subset e' (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
              Fin.prod_univ_three]
            by_cases he'0 : e' 0 = 0
            · simp only [he'0, pow_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              rw [← MvPolynomial.monomial_zero', MvPolynomial.X, MvPolynomial.X,
                MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
                MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
              have hne' : (0 : Fin 2 →₀ ℕ) + (e' 1 • Finsupp.single 0 1 + e' 2 • Finsupp.single 1 1) ≠
                  Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2) := by
                intro hEq; apply hne
                have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
                have h2 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
                simp at h1 h2
                ext i; fin_cases i <;> simp [he0', he'0, h1, h2]
              rw [if_neg hne']
            · simp [zero_pow he'0]
          · intro hnot; exact absurd he hnot
        rw [hev_c] at hc
        exact (MvPolynomial.mem_support_iff.mp he) hc
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      congr 2; apply Finsupp.ext; intro i; fin_cases i <;> simp <;> omega
    have ha0_hom : (ev0 a₂).IsHomogeneous (d - 1) := by
      rw [a₂.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
      have hdeg : e 0 + e 1 + e 2 = d - 1 := by
        have hw := ha₂_hom (MvPolynomial.mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw
      simp only [ev0, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]
      by_cases he0 : e 0 = 0
      · simp only [he0, pow_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have h1 := ((MvPolynomial.isHomogeneous_C _ (a₂.coeff e)).mul
          ((MvPolynomial.isHomogeneous_X _ (0 : Fin 2)).pow (e 1))).mul
          ((MvPolynomial.isHomogeneous_X _ (1 : Fin 2)).pow (e 2))
        have hsum : 0 + 1 * e 1 + 1 * e 2 = d - 1 := by omega
        rwa [hsum, mul_assoc] at h1
      · simp [zero_pow he0, MvPolynomial.isHomogeneous_zero]
    have ha0_ne : ev0 a₂ ≠ 0 := by
      intro h0
      have h1 := hev0_eval a₂ 0 1
      rw [h0, map_zero] at h1
      have h2 : MvPolynomial.eval ![0, 0, 1] a₂ = MvPolynomial.eval ![0, 0, 1] a₁ := by
        dsimp only [a₂, a₁, M]
        rw [eval_linAlgHom3, eval_linAlgHom3, ← Matrix.mulVec_mulVec, hM₂vec 0 1]
        simp
      rw [h2] at h1; exact ha₁_001 h1.symm
    have ha0b0_cop : ∀ g : MvPolynomial (Fin 2) ℂ, Irreducible g → g ∣ ev0 a₂ → ¬ g ∣ ev0 b₂ := by
      intro g hgirr hga hgb
      obtain ⟨k, hg_hom⟩ := isHomogeneous_of_dvd_homogeneous ha0_hom ha0_ne hga
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hg_hom
        have hgC : g = MvPolynomial.C (g.coeff 0) := by
          ext e; rw [MvPolynomial.coeff_C]
          split_ifs with he
          · subst he; rfl
          · by_contra hne
            have hdeg : e 0 + e 1 = 0 := by
              have hw := hg_hom hne
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hw
            apply he; ext i; fin_cases i <;> simp <;> omega
        have hgc0 : g.coeff 0 ≠ 0 := fun h ↦ hgirr.ne_zero (by rw [hgC, h, map_zero])
        exact hgirr.not_isUnit (by rw [hgC]; exact (isUnit_iff_ne_zero.mpr hgc0).map MvPolynomial.C)
      obtain ⟨y₀, z₀, hyz, hgy⟩ := exists_nonzero_root_homog2 hk_pos g hg_hom
      rcases hga with ⟨q1, hq1⟩
      rcases hgb with ⟨q2, hq2⟩
      have ha2 : MvPolynomial.eval ![0, y₀, z₀] a₂ = 0 := by
        rw [← hev0_eval, hq1, map_mul, hgy, zero_mul]
      have hb2 : MvPolynomial.eval ![0, y₀, z₀] b₂ = 0 := by
        rw [← hev0_eval, hq2, map_mul, hgy, zero_mul]
      have h00 := hno_root_X0 y₀ z₀ ha2 hb2
      exact hyz.elim (· h00.1) (· h00.2)
    have hX0_nzd : ∀ u v w : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.X 0 * u = v * a₂ + w * b₂ →
        ∃ v' w' : MvPolynomial (Fin 3) ℂ, u = v' * a₂ + w' * b₂ := by
      intro u v w hEq
      have h0 := congr_arg ev0 hEq
      simp only [map_mul, map_add] at h0
      have hX0z : ev0 (MvPolynomial.X 0) = 0 := by simp [ev0]
      rw [hX0z, zero_mul] at h0
      have hdvd : ev0 a₂ ∣ ev0 w :=
        ufd_dvd_of_dvd_mul_right ha0_ne ha0b0_cop ⟨-(ev0 v), by linear_combination -h0⟩
      rcases hdvd with ⟨q₀, hq₀⟩
      have hv0 : ev0 v = -(q₀ * ev0 b₂) := by
        have h1 : (ev0 v + q₀ * ev0 b₂) * ev0 a₂ = 0 := by
          linear_combination -h0 - (ev0 b₂) * hq₀
        have h2 := (mul_eq_zero.mp h1).resolve_right ha0_ne
        linear_combination h2
      let q := liftYZ q₀
      have hw_dvd : MvPolynomial.X 0 ∣ (w - q * a₂) :=
        hev0_dvd_X0 _ (by simp [q, hev0_lift, hq₀, mul_comm])
      have hv_dvd : MvPolynomial.X 0 ∣ (v + q * b₂) :=
        hev0_dvd_X0 _ (by simp [q, hev0_lift, hv0])
      rcases hw_dvd with ⟨w', hw'⟩
      rcases hv_dvd with ⟨v', hv'⟩
      refine ⟨v', w', ?_⟩
      apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 3))
      calc MvPolynomial.X 0 * u = v * a₂ + w * b₂ := hEq
        _ = (v + q * b₂) * a₂ + (w - q * a₂) * b₂ := by ring
        _ = (MvPolynomial.X 0 * v') * a₂ + (MvPolynomial.X 0 * w') * b₂ := by rw [hv', hw']
        _ = MvPolynomial.X 0 * (v' * a₂ + w' * b₂) := by ring
    -- Step C: Weak Nullstellensatz at `X 0 = 1` + homogenization to `X 0 ^ N ∈ (a₂, b₂, c₂)`.
    let ev1 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval ![1, MvPolynomial.X 0, MvPolynomial.X 1]
    let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {ev1 a₂, ev1 b₂, ev1 c₂}
    have hzero_empty : MvPolynomial.zeroLocus ℂ I = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      change ∀ f ∈ I, MvPolynomial.eval v f = 0 at hv
      have ha1 : MvPolynomial.eval ![1, v 0, v 1] a₂ = 0 := by
        have h := hv (ev1 a₂) (Ideal.subset_span (by simp : ev1 a₂ ∈ ({ev1 a₂, ev1 b₂, ev1 c₂} : Set _)))
        dsimp only [ev1] at h; rw [mvEval_aeval_eq] at h
        have harg : (fun i ↦ MvPolynomial.eval v
            (![1, MvPolynomial.X 0, MvPolynomial.X 1] i : MvPolynomial (Fin 2) ℂ)) =
            ![1, v 0, v 1] := by funext i; fin_cases i <;> simp
        simpa [harg] using h
      have hb1 : MvPolynomial.eval ![1, v 0, v 1] b₂ = 0 := by
        have h := hv (ev1 b₂) (Ideal.subset_span (by simp : ev1 b₂ ∈ ({ev1 a₂, ev1 b₂, ev1 c₂} : Set _)))
        dsimp only [ev1] at h; rw [mvEval_aeval_eq] at h
        have harg : (fun i ↦ MvPolynomial.eval v
            (![1, MvPolynomial.X 0, MvPolynomial.X 1] i : MvPolynomial (Fin 2) ℂ)) =
            ![1, v 0, v 1] := by funext i; fin_cases i <;> simp
        simpa [harg] using h
      have hc1 : MvPolynomial.eval ![1, v 0, v 1] c₂ = 0 := by
        have h := hv (ev1 c₂) (Ideal.subset_span (by simp : ev1 c₂ ∈ ({ev1 a₂, ev1 b₂, ev1 c₂} : Set _)))
        dsimp only [ev1] at h; rw [mvEval_aeval_eq] at h
        have harg : (fun i ↦ MvPolynomial.eval v
            (![1, MvPolynomial.X 0, MvPolynomial.X 1] i : MvPolynomial (Fin 2) ℂ)) =
            ![1, v 0, v 1] := by funext i; fin_cases i <;> simp
        simpa [harg] using h
      have hp_ne : M.mulVec ![1, v 0, v 1] ≠ 0 := by
        intro h0
        have := congr_arg (M⁻¹.mulVec) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact (one_ne_zero (α := ℂ)) (by simpa using congr_fun this 0)
      rw [eval_linAlgHom3] at ha1 hb1 hc1
      rcases hsm (M.mulVec ![1, v 0, v 1]) hp_ne with h | h | h
      · exact h ha1
      · exact h hb1
      · exact h hc1
    have h1_mem : (1 : MvPolynomial (Fin 2) ℂ) ∈ I := by
      have hrad : (1 : MvPolynomial (Fin 2) ℂ) ∈ I.radical := by
        have hrad_eq : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) = I.radical :=
          MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
        rw [← hrad_eq, hzero_empty]
        intro v hv; exact False.elim hv
      rcases hrad with ⟨n, hn⟩
      simpa using hn
    rw [Ideal.mem_span_insert] at h1_mem
    rcases h1_mem with ⟨p, t₁, ht₁, h1_eq⟩
    rw [Ideal.mem_span_insert] at ht₁
    rcases ht₁ with ⟨q, t₂, ht₂, ht₁_eq⟩
    rw [Ideal.mem_span_singleton] at ht₂
    rcases ht₂ with ⟨r, rfl⟩
    have hbez : p * ev1 a₂ + q * ev1 b₂ + r * ev1 c₂ = 1 := by
      linear_combination h1_eq.symm - ht₁_eq
    let N' := max (max p.totalDegree q.totalDegree) r.totalDegree
    let P := homogX0 N' p
    let Q := homogX0 N' q
    let R := homogX0 N' r
    have hP_hom : P.IsHomogeneous N' := homogX0_isHomogeneous (le_trans (le_max_left _ _) (le_max_left _ _))
    have hQ_hom : Q.IsHomogeneous N' := homogX0_isHomogeneous (le_trans (le_max_right _ _) (le_max_left _ _))
    have hR_hom : R.IsHomogeneous N' := homogX0_isHomogeneous (le_max_right _ _)
    have hH_hom : (P * a₂ + Q * b₂ + R * c₂).IsHomogeneous (N' + (d - 1)) :=
      ((hP_hom.mul ha₂_hom).add (hQ_hom.mul hb₂_hom)).add (hR_hom.mul hc₂_hom)
    have hX0N_hom : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ^ (N' + (d - 1))).IsHomogeneous
        (N' + (d - 1)) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow (N' + (d - 1))
    have hX0N_eq : P * a₂ + Q * b₂ + R * c₂ = MvPolynomial.X 0 ^ (N' + (d - 1)) := by
      refine eq_of_isHomogeneous_evalX0One_eq hH_hom hX0N_hom ?_
      change ev1 (P * a₂ + Q * b₂ + R * c₂) = ev1 (MvPolynomial.X 0 ^ (N' + (d - 1)))
      simp only [map_add, map_mul, map_pow, P, Q, R, ev1, evalX0One_homogX0, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, one_pow]
      exact hbez
    have hXN_x : ∃ u₂ v₂ : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.X 0 ^ (N' + (d - 1)) * x₂ = u₂ * a₂ + v₂ * b₂ :=
      ⟨x₂ * P + R * y₂, x₂ * Q + R * z₂, by linear_combination -x₂ * hX0N_eq + R * hxyz₂⟩
    have hcancel_pow : ∀ (k : ℕ) (u₂ v₂ : MvPolynomial (Fin 3) ℂ),
        MvPolynomial.X 0 ^ k * x₂ = u₂ * a₂ + v₂ * b₂ →
        ∃ u' v' : MvPolynomial (Fin 3) ℂ, x₂ = u' * a₂ + v' * b₂ := by
      intro k
      induction k with
      | zero => intro u₂ v₂ h; exact ⟨u₂, v₂, by simpa using h⟩
      | succ m ih =>
        intro u₂ v₂ h
        rw [pow_succ', mul_assoc] at h
        obtain ⟨u', v', huv'⟩ := hX0_nzd _ u₂ v₂ h
        exact ih u' v' huv'
    obtain ⟨u₂, v₂, hx₂⟩ := hcancel_pow (N' + (d - 1)) _ _ hXN_x.choose_spec.choose_spec
    refine ⟨linAlgHom3 M⁻¹ u₂, linAlgHom3 M⁻¹ v₂, ?_⟩
    have hback := congr_arg (linAlgHom3 M⁻¹) hx₂
    simp only [x₂, a₂, b₂, map_add, map_mul, ← AlgHom.comp_apply, linAlgHom3_comp,
      Matrix.mul_nonsing_inv M hMdet, linAlgHom3_one, AlgHom.id_apply] at hback
    exact hback

end LogarithmicRigidity
