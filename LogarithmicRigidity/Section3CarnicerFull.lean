/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section3CarnicerBridge

/-!
# Section 3 Full Proof: Constant Poincaré Residue & Theorem 1.1 (Zero Custom Axioms)

Completes the unconditional, zero-custom-axiom proof of **Theorem 1.1**
(`theorem_1_1_logarithmic_rigidity_full`).
-/

namespace LogarithmicRigidity

/-! ## 5. Constant Poincaré Residue & Theorem 1.1 -/

private lemma not_dvd_X2_homogC3 {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) :
    ¬ (MvPolynomial.X (2 : Fin 3) ∣ homogC3 p.totalDegree p) := by
  rintro ⟨Q, hQ⟩
  by_cases hdeg0 : p.totalDegree = 0
  · have hQ_hom : ∃ k, Q.IsHomogeneous k :=
      isHomogeneous_of_dvd_homogeneous (homogC3_isHomogeneous p.totalDegree p le_rfl)
        (dvd_of_mul_left_eq _ hQ.symm)
    rcases hQ_hom with ⟨k, hk⟩
    have hne : homogC3 p.totalDegree p ≠ 0 := fun h0 ↦
      hp (by rw [← dehomogZ_homogC3 p.totalDegree p, h0, map_zero])
    have hmul : (MvPolynomial.X (2 : Fin 3) * Q).IsHomogeneous (1 + k) :=
      (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).mul hk
    rw [← hQ] at hmul
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
    have h1 := homogC3_isHomogeneous p.totalDegree p le_rfl (MvPolynomial.mem_support_iff.mp he)
    have h2 := hmul (MvPolynomial.mem_support_iff.mp he)
    omega
  · have hQ_hom : Q.IsHomogeneous (p.totalDegree - 1) := by
      have h1 : ∃ k, Q.IsHomogeneous k :=
        isHomogeneous_of_dvd_homogeneous (homogC3_isHomogeneous p.totalDegree p le_rfl)
          (dvd_of_mul_left_eq _ hQ.symm)
      rcases h1 with ⟨k, hk⟩
      have hne : homogC3 p.totalDegree p ≠ 0 := fun h0 ↦
        hp (by rw [← dehomogZ_homogC3 p.totalDegree p, h0, map_zero])
      have hmul : (MvPolynomial.X (2 : Fin 3) * Q).IsHomogeneous (1 + k) :=
        (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).mul hk
      rw [← hQ] at hmul
      obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
      have h1' := homogC3_isHomogeneous p.totalDegree p le_rfl (MvPolynomial.mem_support_iff.mp he)
      have h2' := hmul (MvPolynomial.mem_support_iff.mp he)
      have hkd : k = p.totalDegree - 1 := by omega
      rwa [← hkd]
    have hde : dehomogZ Q = p := by
      have h1 := congr_arg dehomogZ hQ
      rw [dehomogZ_homogC3, map_mul, show dehomogZ (MvPolynomial.X (2 : Fin 3)) = 1 by simp [dehomogZ],
        one_mul] at h1
      exact h1.symm
    have hle := dehomogZ_totalDegree_le hQ_hom
    rw [hde] at hle
    omega

private lemma pderiv_chartLinearSubst (M : Matrix (Fin 3) (Fin 3) ℂ)
    (j : Fin 2) (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.pderiv j (MvPolynomial.aeval (chartLinearSubst M) P) =
      ∑ i : Fin 3, MvPolynomial.C (M i j.castSucc) *
        MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p k ih =>
    have hpd_cs : ∀ i : Fin 3, MvPolynomial.pderiv j (chartLinearSubst M i) =
        MvPolynomial.C (M i j.castSucc) := fun i ↦ by
      unfold chartLinearSubst
      fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, ih, hpd_cs,
      MvPolynomial.pderiv_X, Pi.single_apply]
    rw [Finset.sum_mul]
    have h2 : ∑ i : Fin 3, MvPolynomial.C (M i j.castSucc) *
        (MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv i p) * chartLinearSubst M k +
         MvPolynomial.aeval (chartLinearSubst M) p * MvPolynomial.aeval (chartLinearSubst M) (if i = k then 1 else 0)) =
      (∑ i : Fin 3, MvPolynomial.C (M i j.castSucc) *
        MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv i p)) * chartLinearSubst M k +
      MvPolynomial.aeval (chartLinearSubst M) p * MvPolynomial.C (M k j.castSucc) := by
      rw [Finset.sum_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.sum_eq_single k]
        · simp; ring
        · intro i _ hik; simp [hik]
        · intro h; exact absurd (Finset.mem_univ k) h
    have h3 : ∀ i : Fin 3, MvPolynomial.aeval (chartLinearSubst M)
        (MvPolynomial.pderiv i p * MvPolynomial.X k + p * (if i = k then 1 else 0)) =
        MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv i p) * chartLinearSubst M k +
        MvPolynomial.aeval (chartLinearSubst M) p * MvPolynomial.aeval (chartLinearSubst M) (if i = k then 1 else 0) :=
      fun i ↦ by simp only [map_add, map_mul, MvPolynomial.aeval_X]
    simp_rw [h3]
    rw [h2]; ring

private lemma dehomogZ_squarefree_of_homog {d : ℕ} {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) :
    Squarefree (dehomogZ F) := by
  intro q hq
  -- Factor `F = X 2 ^ e * F'` with `¬ X 2 ∣ F'`; since `F` is squarefree, `e ≤ 1` and `dehomogZ F = dehomogZ F'`.
  by_cases hX2 : MvPolynomial.X (2 : Fin 3) ∣ F
  · rcases hX2 with ⟨F', hF'⟩
    have hF'_hom : F'.IsHomogeneous (d - 1) := by
      have h1 : ∃ k, F'.IsHomogeneous k :=
        isHomogeneous_of_dvd_homogeneous hF (dvd_of_mul_left_eq _ hF'.symm)
      rcases h1 with ⟨k, hk⟩
      have hF'0 : F' ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hF'
        exact (hsq.ne_zero) hF'
      have hmul : (MvPolynomial.X (2 : Fin 3) * F').IsHomogeneous (1 + k) :=
        (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).mul hk
      rw [← hF'] at hmul
      obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hsq.ne_zero
      have h1' := hF (MvPolynomial.mem_support_iff.mp he)
      have h2' := hmul (MvPolynomial.mem_support_iff.mp he)
      have hkd : k = d - 1 := by omega
      rwa [← hkd]
    have hndX2 : ¬ (MvPolynomial.X (2 : Fin 3) ∣ F') := by
      intro hd; rcases hd with ⟨Q, hQ⟩
      have hsqX2 : MvPolynomial.X (2 : Fin 3) * MvPolynomial.X 2 ∣ F :=
        ⟨Q, by rw [hF', hQ]; ring⟩
      exact (prime_mvPoly_X (2 : Fin 3)).not_isUnit (hsq _ hsqX2)
    have hF'_sq : Squarefree F' := fun r hr ↦ hsq r (dvd_trans hr ⟨MvPolynomial.X 2, by rw [hF', mul_comm]⟩)
    have hde_eq : dehomogZ F = dehomogZ F' := by
      rw [hF', map_mul, show dehomogZ (MvPolynomial.X (2 : Fin 3)) = 1 by simp [dehomogZ], one_mul]
    rw [hde_eq] at hq
    -- Now reduce to `¬ X 2 ∣ F'`.
    rcases hq with ⟨r, hr⟩
    by_cases hq0 : q = 0
    · rw [hq0, zero_mul, zero_mul] at hr
      have h0 : dehomogZ F' = 0 := hr
      have hdeg := dehomogZ_totalDegree_eq_of_not_dvd_X2 hF'_hom hndX2
      rw [h0, MvPolynomial.totalDegree_zero] at hdeg
      have hF'_ne : F' ≠ 0 := hF'_sq.ne_zero
      -- If `d - 1 = 0`, `F'` is a nonzero constant, so `dehomogZ F' ≠ 0`.
      have hconst : F' = MvPolynomial.C (F'.coeff 0) := by
        ext e
        by_cases he : e = 0
        · subst he; simp
        · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm he)]
          by_contra hc
          have h1 := hF'_hom hc
          rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
          simp only [Fin.sum_univ_three, Pi.one_apply, smul_eq_mul, mul_one] at h1
          have h0e : e = 0 := by ext i; fin_cases i <;> simp <;> omega
          exact he h0e
      rw [hconst, show dehomogZ (MvPolynomial.C (F'.coeff 0)) = MvPolynomial.C (F'.coeff 0) by simp [dehomogZ]] at h0
      have hc0 : F'.coeff 0 = 0 := by simpa using congr_arg (fun q ↦ q.coeff 0) h0
      rw [hconst, hc0, map_zero] at hF'_ne; exact absurd rfl hF'_ne
    · by_contra hnu
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq0
      have hp_ne : p ≠ 0 := hp_irr.ne_zero
      -- Homogenize `p` to `P` of degree `p.totalDegree`; `P * P ∣ F'`, contradiction!
      let P : MvPolynomial (Fin 3) ℂ := homogC3 p.totalDegree p
      have hP_hom : P.IsHomogeneous p.totalDegree := homogC3_isHomogeneous p.totalDegree p le_rfl
      have hP_de : dehomogZ P = p := dehomogZ_homogC3 p.totalDegree p
      have hP_ndX2 : ¬ (MvPolynomial.X (2 : Fin 3) ∣ P) := not_dvd_X2_homogC3 hp_ne
      have hP2_dvd : P * P ∣ F' := by
        refine dehomogZ_dvd_iff_of_homog (hP_hom.mul hP_hom) hF'_hom ?_ ?_
        · intro hd
          exact ((prime_mvPoly_X (2 : Fin 3)).dvd_or_dvd hd).elim hP_ndX2 hP_ndX2
        · rw [map_mul, hP_de]
          exact dvd_trans (mul_dvd_mul hp_dvd hp_dvd) ⟨r, hr⟩
      have hP_unit : IsUnit P := hF'_sq P hP2_dvd
      have hp_unit : IsUnit p := by rw [← hP_de]; exact hP_unit.map dehomogZ.toRingHom
      exact hp_irr.not_isUnit hp_unit
  · rcases hq with ⟨r, hr⟩
    by_cases hq0 : q = 0
    · rw [hq0, zero_mul, zero_mul] at hr
      have h0 : dehomogZ F = 0 := hr
      have hdeg := dehomogZ_totalDegree_eq_of_not_dvd_X2 hF hX2
      rw [h0, MvPolynomial.totalDegree_zero] at hdeg
      have hconst : F = MvPolynomial.C (F.coeff 0) := by
        ext e
        by_cases he : e = 0
        · subst he; simp
        · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm he)]
          by_contra hc
          have h1 := hF hc
          rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
          simp only [Fin.sum_univ_three, Pi.one_apply, smul_eq_mul, mul_one] at h1
          exact he (by ext i; fin_cases i <;> simp <;> omega)
      rw [hconst, show dehomogZ (MvPolynomial.C (F.coeff 0)) = MvPolynomial.C (F.coeff 0) by simp [dehomogZ]] at h0
      have hc0 : F.coeff 0 = 0 := by simpa using congr_arg (fun q ↦ q.coeff 0) h0
      exact absurd (by rw [hconst, hc0, map_zero]) hsq.ne_zero
    · by_contra hnu
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq0
      let P : MvPolynomial (Fin 3) ℂ := homogC3 p.totalDegree p
      have hP_hom : P.IsHomogeneous p.totalDegree := homogC3_isHomogeneous p.totalDegree p le_rfl
      have hP_de : dehomogZ P = p := dehomogZ_homogC3 p.totalDegree p
      have hP_ndX2 : ¬ (MvPolynomial.X (2 : Fin 3) ∣ P) := not_dvd_X2_homogC3 hp_irr.ne_zero
      have hP2_dvd : P * P ∣ F := by
        refine dehomogZ_dvd_iff_of_homog (hP_hom.mul hP_hom) hF ?_ ?_
        · intro hd
          exact ((prime_mvPoly_X (2 : Fin 3)).dvd_or_dvd hd).elim hP_ndX2 hP_ndX2
        · rw [map_mul, hP_de]
          exact dvd_trans (mul_dvd_mul hp_dvd hp_dvd) ⟨r, hr⟩
      have hP_unit : IsUnit P := hsq P hP2_dvd
      have hp_unit : IsUnit p := by rw [← hP_de]; exact hP_unit.map dehomogZ.toRingHom
      exact hp_irr.not_isUnit hp_unit

/-- Helper: chart-`M` invariance of `fM = aeval (chartLinearSubst M) F` under `(aM, bM)`. -/
private lemma chart_invariant_of_isInvariantCurve {m : ℕ} (ω : HomogOneForm m)
    {F : MvPolynomial (Fin 3) ℂ} (hF_hom : F.IsHomogeneous (m + 2))
    (hinv : ω.IsInvariantCurve F) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    let aM : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (M 0 0) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
      MvPolynomial.C (M 1 0) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
      MvPolynomial.C (M 2 0) * MvPolynomial.aeval (chartLinearSubst M) ω.C
    let bM : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (M 0 1) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
      MvPolynomial.C (M 1 1) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
      MvPolynomial.C (M 2 1) * MvPolynomial.aeval (chartLinearSubst M) ω.C
    let fM : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) F
    fM ∣ (aM * MvPolynomial.pderiv 1 fM - bM * MvPolynomial.pderiv 0 fM) := by
  intro aM bM fM
  have hpd0 : MvPolynomial.pderiv 0 fM =
      MvPolynomial.C (M 0 0) * MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 0 F) +
      MvPolynomial.C (M 1 0) * MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 1 F) +
      MvPolynomial.C (M 2 0) * MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 2 F) := by
    have h1 := pderiv_chartLinearSubst M 0 F
    simpa [fM, Fin.sum_univ_three] using h1
  have hpd1 : MvPolynomial.pderiv 1 fM =
      MvPolynomial.C (M 0 1) * MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 0 F) +
      MvPolynomial.C (M 1 1) * MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 1 F) +
      MvPolynomial.C (M 2 1) * MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 2 F) := by
    have h1 := pderiv_chartLinearSubst M 1 F
    simpa [fM, Fin.sum_univ_three] using h1
  rcases hinv.1 with ⟨Q12, hQ12⟩
  rcases hinv.2.1 with ⟨Q20, hQ20⟩
  rcases hinv.2.2 with ⟨Q01, hQ01⟩
  have h01 := congr_arg (MvPolynomial.aeval (chartLinearSubst M)) hQ01
  have h12 := congr_arg (MvPolynomial.aeval (chartLinearSubst M)) hQ12
  have h20 := congr_arg (MvPolynomial.aeval (chartLinearSubst M)) hQ20
  simp only [map_sub, map_mul] at h01 h12 h20
  refine ⟨MvPolynomial.C (M 0 0 * M 1 1 - M 1 0 * M 0 1) * MvPolynomial.aeval (chartLinearSubst M) Q01 +
    MvPolynomial.C (M 1 0 * M 2 1 - M 2 0 * M 1 1) * MvPolynomial.aeval (chartLinearSubst M) Q12 +
    MvPolynomial.C (M 2 0 * M 0 1 - M 0 0 * M 2 1) * MvPolynomial.aeval (chartLinearSubst M) Q20, ?_⟩
  rw [hpd0, hpd1]
  have hc01 : MvPolynomial.C (M 0 0 * M 1 1 - M 1 0 * M 0 1) =
      MvPolynomial.C (M 0 0) * MvPolynomial.C (M 1 1) - MvPolynomial.C (M 1 0) * MvPolynomial.C (M 0 1) := by
    simp only [map_sub, map_mul]
  have hc12 : MvPolynomial.C (M 1 0 * M 2 1 - M 2 0 * M 1 1) =
      MvPolynomial.C (M 1 0) * MvPolynomial.C (M 2 1) - MvPolynomial.C (M 2 0) * MvPolynomial.C (M 1 1) := by
    simp only [map_sub, map_mul]
  have hc20 : MvPolynomial.C (M 2 0 * M 0 1 - M 0 0 * M 2 1) =
      MvPolynomial.C (M 2 0) * MvPolynomial.C (M 0 1) - MvPolynomial.C (M 0 0) * MvPolynomial.C (M 2 1) := by
    simp only [map_sub, map_mul]
  rw [hc01, hc12, hc20]
  dsimp only [aM, bM]
  linear_combination
    (MvPolynomial.C (M 0 0) * MvPolynomial.C (M 1 1) - MvPolynomial.C (M 1 0) * MvPolynomial.C (M 0 1)) * h01 +
    (MvPolynomial.C (M 1 0) * MvPolynomial.C (M 2 1) - MvPolynomial.C (M 2 0) * MvPolynomial.C (M 1 1)) * h12 +
    (MvPolynomial.C (M 2 0) * MvPolynomial.C (M 0 1) - MvPolynomial.C (M 0 0) * MvPolynomial.C (M 2 1)) * h20


private lemma transcendental_gen_of_var1 {K : Type*} [Field K] [Algebra ℂ K]
    (π : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] K)
    {g : MvPolynomial (Fin 2) ℂ} (hg0 : g ≠ 0)
    (hπ_zero_iff : ∀ P : MvPolynomial (Fin 2) ℂ, π P = 0 ↔ g ∣ P)
    (hv1 : ∃ e ∈ g.support, 0 < e 1) :
    Function.Injective (Polynomial.aeval (π (MvPolynomial.X 0)) : Polynomial ℂ →ₐ[ℂ] K) := by
  set u : K := π (MvPolynomial.X 0)
  intro p q hpq
  by_contra hne
  have hsub : Polynomial.aeval u (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have hπ_sub : π (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (p - q)) = 0 := by
    have hcomp : π (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (p - q)) =
        Polynomial.aeval u (p - q) := by
      induction (p - q) using Polynomial.induction_on with
      | C a => simp only [Polynomial.aeval_C, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      | add a b iha ihb => simp [map_add, iha, ihb]
      | monomial n a _ => simp [u]
    rwa [hcomp]
  have hd : g ∣ Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (p - q) :=
    (hπ_zero_iff _).mp hπ_sub
  rcases hd with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr
    apply hne; apply sub_eq_zero.mp
    ext n
    have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 n)) hr
    simp only [map_zero] at hc
    have haev : (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (p - q)).coeff
        (Finsupp.single 0 n) = (p - q).coeff n := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum]
      by_cases hn : n < (p - q).natDegree + 1
      · rw [Finset.sum_eq_single n]
        · rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
        · intro i _ hin
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          have hne' : Finsupp.single (0 : Fin 2) i ≠ Finsupp.single 0 n := fun h ↦
            hin (by have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 0) h; simpa using this)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne' : Finsupp.single (0 : Fin 2) i ≠ Finsupp.single 0 n := fun h ↦ by
          have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 0) h; simp at this; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
    rwa [haev] at hc
  have hY_g : 1 ≤ (mv2ToPolyY g).natDegree := by
    rcases hv1 with ⟨e, he, he1⟩
    have hce : g.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    by_contra hle
    have hdeg0 : (mv2ToPolyY g).natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hg_eq : g = polyToMv2 ((mv2ToPolyY g).coeff 0) := by
      have hrec := mv2ToPolyY_eval₂ g
      rw [hC, Polynomial.map_C, Polynomial.aeval_C] at hrec
      simpa using hrec.symm
    apply hce
    rw [hg_eq, polyToMv2, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    have hne' : Finsupp.single (0 : Fin 2) k ≠ e := fun h ↦ by
      have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 1) h; simp at this; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
  have hY_rhs : (mv2ToPolyY (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (p - q))).natDegree = 0 := by
    have h1 : mv2ToPolyY (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (p - q)) =
        Polynomial.C (p - q) := by
      induction (p - q) using Polynomial.induction_on with
      | C a => simp [mv2ToPolyY]
      | add a b iha ihb => simp [map_add, iha, ihb]
      | monomial n a _ => simp [mv2ToPolyY, Polynomial.C_mul, Polynomial.C_pow]
    rw [h1, Polynomial.natDegree_C]
  have hY_mul := congr_arg mv2ToPolyY hr
  rw [map_mul] at hY_mul
  have hYg_ne : mv2ToPolyY g ≠ 0 := fun h0 ↦ hg0 (mv2ToPolyY_injective (by simpa using h0))
  have hYr_ne : mv2ToPolyY r ≠ 0 := fun h0 ↦ hr0 (mv2ToPolyY_injective (by simpa using h0))
  have hdeg_mul : (mv2ToPolyY g * mv2ToPolyY r).natDegree =
      (mv2ToPolyY g).natDegree + (mv2ToPolyY r).natDegree :=
    Polynomial.natDegree_mul hYg_ne hYr_ne
  rw [← hY_mul, hY_rhs] at hdeg_mul
  omega

private lemma aeval_smul_of_isHomogeneous {K : Type*} [CommRing K] [Algebra ℂ K]
    {d : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) (μ : K) (w : Fin 3 → K) :
    MvPolynomial.aeval (μ • w) P = μ ^ d * MvPolynomial.aeval w P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : e 0 + e 1 + e 2 = d := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
    simpa [Fin.sum_univ_three] using h1
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← hdeg, pow_add, pow_add]; ring

set_option maxHeartbeats 800000 in
/-- **Constant Poincaré Residue (when `¬ X 2 ∣ G`)**:
For an irreducible homogeneous factor `G` (not divisible by `X 2`) of a reduced non-dicritical
invariant curve `F = G * H` of degree `m + 2` for a degree-`m` foliation `ω`, the Poincaré
residue of `ω` along `G` is a constant `lam ∈ ℂ`. -/
private theorem constant_residue_of_nonDicritical_not_dvd_X2 {m : ℕ} (ω : HomogOneForm m)
    {F G H : MvPolynomial (Fin 3) ℂ} {dG dH : ℕ}
    (hF_hom : F.IsHomogeneous (m + 2))
    (hnd : ω.IsNonDicriticalCurve F)
    (hG_irr : Irreducible G) (hG_hom : G.IsHomogeneous dG) (hdG : 0 < dG)
    (hH_hom : H.IsHomogeneous dH) (hprod : F = G * H)
    (hndX2 : ¬ (MvPolynomial.X (2 : Fin 3) ∣ G)) :
    ∃ lam : ℂ, ∀ s : Fin 3,
      G ∣ (ω.comp s - MvPolynomial.C lam * H * MvPolynomial.pderiv s G) := by
  classical
  have hF_sqf : Squarefree F := hnd.2.1
  have hG_ne : G ≠ 0 := hG_irr.ne_zero
  have hG_nd_H : ¬ (G ∣ H) := by
    rintro ⟨Q, hQ⟩
    exact hG_irr.not_isUnit (hF_sqf G ⟨Q, by rw [hprod, hQ]; ring⟩)
  have hd_sum : dG + dH = m + 2 := by
    have h1 := hG_hom.mul hH_hom
    rw [← hprod] at h1
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF_sqf.ne_zero
    have h2 := hF_hom (MvPolynomial.mem_support_iff.mp he)
    have h3 := h1 (MvPolynomial.mem_support_iff.mp he)
    omega
  -- Dehomogenize at `Z = 1`.
  let g : MvPolynomial (Fin 2) ℂ := dehomogZ G
  let h : MvPolynomial (Fin 2) ℂ := dehomogZ H
  have hg_irr : Irreducible g := dehomogZ_irreducible hG_hom hdG hG_irr hndX2
  have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
  have hg_deg : g.totalDegree = dG := dehomogZ_totalDegree_eq_of_not_dvd_X2 hG_hom hndX2
  have : (Ideal.span ({g} : Set (MvPolynomial (Fin 2) ℂ))).IsPrime :=
    (Ideal.span_singleton_prime hg_irr.ne_zero).mpr hg_prime
  let R := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span ({g} : Set (MvPolynomial (Fin 2) ℂ))
  let K := FractionRing R
  let mkR : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] R := Ideal.Quotient.mkₐ ℂ _
  let toK : R →ₐ[ℂ] K := (Algebra.ofId R K).restrictScalars ℂ
  let π : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] K := toK.comp mkR
  have hπ_zero_iff : ∀ P : MvPolynomial (Fin 2) ℂ, π P = 0 ↔ g ∣ P := fun P ↦ by
    constructor
    · intro h0
      have h1 : mkR P = 0 := by
        have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
        exact hinj (by simpa [π, toK] using h0)
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    · intro hd
      have h1 : mkR P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
      simp [π, h1]
  have hsurj_frac : ∀ z : K, ∃ a b : MvPolynomial (Fin 2) ℂ, π b ≠ 0 ∧ z = π a / π b := by
    intro z
    obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors R) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective s.1
    have hπb : π b ≠ 0 := by
      intro h0
      have hb0 : Ideal.Quotient.mk (Ideal.span ({g} : Set (MvPolynomial (Fin 2) ℂ))) b = 0 := by
        have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
        exact hinj (by
          change algebraMap R K (Ideal.Quotient.mk _ b) = algebraMap R K 0
          rw [map_zero]; exact h0)
      rw [hb] at hb0
      exact nonZeroDivisors.ne_zero s.2 hb0
    refine ⟨a, b, hπb, ?_⟩
    have hz' : z * π b = π a := by
      change z * algebraMap R K (Ideal.Quotient.mk _ b) = algebraMap R K (Ideal.Quotient.mk _ a)
      rw [hb]; exact hz
    exact eq_div_of_mul_eq hπb hz'
  set u : K := π (MvPolynomial.X 0)
  set v : K := π (MvPolynomial.X 1)
  have hπ_eq_aeval : ∀ P : MvPolynomial (Fin 2) ℂ, π P = MvPolynomial.aeval ![u, v] P := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
    | mul_X p j ih => rw [map_mul, map_mul, ih]; fin_cases j <;> simp [u, v]
  have hπ_dehomogZ : ∀ P : MvPolynomial (Fin 3) ℂ,
      π (dehomogZ P) = MvPolynomial.aeval ![u, v, (1 : K)] P := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [show dehomogZ (MvPolynomial.C c) = MvPolynomial.C c by simp [dehomogZ]]
      simp only [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
    | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
    | mul_X p j ih =>
      rw [map_mul, map_mul, map_mul, ih]
      fin_cases j <;> simp [dehomogZ, u, v]
  have hπh_ne : π h ≠ 0 := fun h0 ↦
    hG_nd_H (dehomogZ_dvd_iff_of_homog hG_hom hH_hom hndX2 ((hπ_zero_iff h).mp h0))
  -- At least one partial derivative of `g` is nonzero mod `g`.
  have hex_pd : ∃ s₀ : Fin 2, π (MvPolynomial.pderiv s₀ g) ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hpd_zero : ∀ j : Fin 2, g ∣ MvPolynomial.pderiv j g → MvPolynomial.pderiv j g = 0 := by
      intro j hd
      by_contra hne
      rcases hd with ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun hz ↦ hne (by rw [hq, hz, mul_zero])
      have hdeg_lt : (MvPolynomial.pderiv j g).totalDegree < g.totalDegree := by
        rw [MvPolynomial.totalDegree]
        refine (Finset.sup_lt_iff (by omega : 0 < g.totalDegree)).mpr fun e he ↦ ?_
        have hce : (MvPolynomial.pderiv j g).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        rw [MvPolynomial.coeff_pderiv] at hce
        have hc1 : g.coeff (e + Finsupp.single j 1) ≠ 0 := fun hz ↦ hce (by rw [hz, zero_mul])
        have hle : (e + Finsupp.single j 1).sum (fun _ n ↦ n) ≤ g.totalDegree :=
          Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n)
            (MvPolynomial.mem_support_iff.mpr hc1)
        have hadd : (e + Finsupp.single j 1).sum (fun _ n ↦ n) = e.sum (fun _ n ↦ n) + 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          fin_cases j <;> simp [Fin.sum_univ_two] <;> omega
        omega
      have hdeg_ge : g.totalDegree ≤ (g * q).totalDegree := by
        have h1 := MvPolynomial.totalDegree_mul_of_isDomain hg_irr.ne_zero hq0
        omega
      rw [← hq] at hdeg_ge; omega
    have hpd0 : MvPolynomial.pderiv 0 g = 0 := hpd_zero 0 ((hπ_zero_iff _).mp (hboth 0))
    have hpd1 : MvPolynomial.pderiv 1 g = 0 := hpd_zero 1 ((hπ_zero_iff _).mp (hboth 1))
    have hdeg0 : g.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he ↦ ?_)
      have hce : g.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      have he0 : e 0 = 0 := by
        by_contra hne0
        have h1 := congr_arg (fun q ↦ q.coeff (e - Finsupp.single 0 1)) hpd0
        simp only [MvPolynomial.coeff_pderiv, map_zero] at h1
        have hsub : e - Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1 = e := by
          ext i; fin_cases i <;> simp <;> omega
        have hsub0 : ((e - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) + 1 = e 0 := by simp; omega
        rw [hsub, ← Nat.cast_one, ← Nat.cast_add, hsub0] at h1
        exact (mul_ne_zero hce (Nat.cast_ne_zero.mpr hne0)) h1
      have he1 : e 1 = 0 := by
        by_contra hne1
        have h1 := congr_arg (fun q ↦ q.coeff (e - Finsupp.single 1 1)) hpd1
        simp only [MvPolynomial.coeff_pderiv, map_zero] at h1
        have hsub : e - Finsupp.single (1 : Fin 2) 1 + Finsupp.single 1 1 = e := by
          ext i; fin_cases i <;> simp <;> omega
        have hsub1 : ((e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) + 1 = e 1 := by simp; omega
        rw [hsub, ← Nat.cast_one, ← Nat.cast_add, hsub1] at h1
        exact (mul_ne_zero hce (Nat.cast_ne_zero.mpr hne1)) h1
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, he0, he1]
    omega
  obtain ⟨s₀, hs₀_ne⟩ := hex_pd
  -- Invariance of `G` under `ω`.
  have hG_inv : ∀ i j : Fin 3,
      G ∣ (ω.comp i * MvPolynomial.pderiv j G - ω.comp j * MvPolynomial.pderiv i G) := by
    have hG_prime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hG_irr
    have hstep : ∀ i j : Fin 3,
        F ∣ (ω.comp i * MvPolynomial.pderiv j F - ω.comp j * MvPolynomial.pderiv i F) →
        G ∣ (ω.comp i * MvPolynomial.pderiv j G - ω.comp j * MvPolynomial.pderiv i G) := by
      intro i j hFij
      have hGij : G ∣ (ω.comp i * MvPolynomial.pderiv j F - ω.comp j * MvPolynomial.pderiv i F) :=
        dvd_trans ⟨H, hprod⟩ hFij
      have hid : ω.comp i * MvPolynomial.pderiv j F - ω.comp j * MvPolynomial.pderiv i F =
          H * (ω.comp i * MvPolynomial.pderiv j G - ω.comp j * MvPolynomial.pderiv i G) +
          G * (ω.comp i * MvPolynomial.pderiv j H - ω.comp j * MvPolynomial.pderiv i H) := by
        rw [hprod, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [hid] at hGij
      have hGH : G ∣ H * (ω.comp i * MvPolynomial.pderiv j G - ω.comp j * MvPolynomial.pderiv i G) :=
        (dvd_add_left (dvd_mul_right G _)).mp hGij
      exact (hG_prime.dvd_or_dvd hGH).resolve_left hG_nd_H
    intro i j
    match i, j with
    | 0, 0 => simp
    | 0, 1 => exact hstep 0 1 hnd.2.2.1.2.2
    | 0, 2 => rcases hstep 2 0 hnd.2.2.1.2.1 with ⟨q, hq⟩; exact ⟨-q, by linear_combination -hq⟩
    | 1, 0 => rcases hstep 0 1 hnd.2.2.1.2.2 with ⟨q, hq⟩; exact ⟨-q, by linear_combination -hq⟩
    | 1, 1 => simp
    | 1, 2 => exact hstep 1 2 hnd.2.2.1.1
    | 2, 0 => exact hstep 2 0 hnd.2.2.1.2.1
    | 2, 1 => rcases hstep 1 2 hnd.2.2.1.1 with ⟨q, hq⟩; exact ⟨-q, by linear_combination -hq⟩
    | 2, 2 => simp
  -- Define the Poincaré residue `ρ : K`.
  let ρ : K := π (dehomogZ (ω.comp s₀.castSucc)) / (π h * π (MvPolynomial.pderiv s₀ g))
  have hρ_all : ∀ s : Fin 3,
      π (dehomogZ (ω.comp s)) = ρ * π h * π (dehomogZ (MvPolynomial.pderiv s G)) := by
    intro s
    have hpd_s0 : dehomogZ (MvPolynomial.pderiv s₀.castSucc G) = MvPolynomial.pderiv s₀ g := by
      fin_cases s₀
      · exact dehomogZ_pderiv0 G
      · exact dehomogZ_pderiv1 G
    have h0 : π (dehomogZ (ω.comp s * MvPolynomial.pderiv s₀.castSucc G -
        ω.comp s₀.castSucc * MvPolynomial.pderiv s G)) = 0 := by
      rw [hπ_zero_iff]
      rcases hG_inv s s₀.castSucc with ⟨q, hq⟩
      exact ⟨dehomogZ q, by rw [hq, map_mul]⟩
    simp only [map_sub, map_mul, hpd_s0] at h0
    have hmul_eq : π (dehomogZ (ω.comp s)) * π (MvPolynomial.pderiv s₀ g) =
        π (dehomogZ (ω.comp s₀.castSucc)) * π (dehomogZ (MvPolynomial.pderiv s G)) :=
      sub_eq_zero.mp h0
    have hden : π h * π (MvPolynomial.pderiv s₀ g) ≠ 0 := mul_ne_zero hπh_ne hs₀_ne
    dsimp only [ρ]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination π h * hmul_eq
  -- Choose a transcendental generator `t ∈ {u, v}` over which `K` is algebraic.
  have htrans : ∃ t : K,
      Function.Injective (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K) ∧
      (∀ z : K, ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧
        Polynomial.eval₂ (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K).toRingHom z P = 0) := by
    by_cases hv1 : ∃ e ∈ g.support, 0 < e 1
    · have hu_inj := transcendental_gen_of_var1 π hg_irr.ne_zero hπ_zero_iff hv1
      exact ⟨u, hu_inj, curve_field_algebraic_over_gen π hsurj_frac g hg_irr.ne_zero
        ((hπ_zero_iff g).mpr dvd_rfl) hv1 hu_inj⟩
    · push Not at hv1
      have hv0 : ∃ e ∈ g.support, 0 < e 0 := by
        by_contra h0; push Not at h0
        have hdeg0 : g.totalDegree = 0 := by
          rw [MvPolynomial.totalDegree]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he ↦ ?_)
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          have h1 := hv1 e he; have h2 := h0 e he; omega
        omega
      let π' : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] K := π.comp swapMv2.toAlgHom
      let g' : MvPolynomial (Fin 2) ℂ := swapMv2 g
      have hπ'_X0 : π' (MvPolynomial.X 0) = v := by simp [π', swapMv2, v]
      have hsw_inv : ∀ P : MvPolynomial (Fin 2) ℂ, swapMv2 (swapMv2 P) = P := fun P ↦ by
        simp only [swapMv2, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
        rw [show (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap 0 1) = id by
          funext i; fin_cases i <;> decide, MvPolynomial.rename_id, AlgHom.id_apply]
      have hπ'_zero_iff : ∀ P : MvPolynomial (Fin 2) ℂ, π' P = 0 ↔ g' ∣ P := fun P ↦ by
        rw [show π' P = π (swapMv2 P) from rfl, hπ_zero_iff]
        constructor
        · rintro ⟨q, hq⟩; exact ⟨swapMv2 q, by rw [← hsw_inv P, hq, map_mul]⟩
        · rintro ⟨q, hq⟩; exact ⟨swapMv2 q, by rw [hq, map_mul, hsw_inv]⟩
      have hsurj' : ∀ z : K, ∃ a b : MvPolynomial (Fin 2) ℂ, π' b ≠ 0 ∧ z = π' a / π' b := by
        intro z
        obtain ⟨a, b, hb, rfl⟩ := hsurj_frac z
        exact ⟨swapMv2 a, swapMv2 b, by simpa [π', hsw_inv] using hb, by simp [π', hsw_inv]⟩
      have hg'_ne : g' ≠ 0 := fun h0 ↦ hg_irr.ne_zero (by dsimp only [g'] at h0; rw [← hsw_inv g, h0, map_zero])
      have hg'_var1 : ∃ e ∈ g'.support, 0 < e 1 := by
        rcases hv0 with ⟨e, he, he0⟩
        let e' : Fin 2 →₀ ℕ := Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e
        refine ⟨e', ?_, ?_⟩
        · rw [MvPolynomial.mem_support_iff] at he ⊢
          have hc : g'.coeff e' = g.coeff e := by
            change (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) g).coeff
              (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e) = g.coeff e
            exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective g e
          rwa [hc]
        · have h1 : e' 1 = e 0 := by
            dsimp only [e']
            rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]; rfl
          omega
      have hv_inj : Function.Injective (Polynomial.aeval (π' (MvPolynomial.X 0)) : Polynomial ℂ →ₐ[ℂ] K) :=
        transcendental_gen_of_var1 π' hg'_ne hπ'_zero_iff hg'_var1
      refine ⟨v, hπ'_X0 ▸ hv_inj, ?_⟩
      simpa only [hπ'_X0] using curve_field_algebraic_over_gen π' hsurj' g' hg'_ne
        ((hπ'_zero_iff g').mpr dvd_rfl) hg'_var1 hv_inj
  obtain ⟨t, ht_inj, hK_alg⟩ := htrans
  -- **Core Valuation Theorem**: `ρ ∈ V` for EVERY valuation subring `V ⊇ ℂ` of `K`.
  have hρ_mem : ∀ V : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ V) → ρ ∈ V := by
    intro V hC
    by_cases hV_top : V = ⊤
    · rw [hV_top]; exact ValuationSubring.mem_top ρ
    have hres : ∀ z ∈ V, ∃ c : ℂ, InMaxIdeal V (z - algebraMap ℂ K c) :=
      valuationSubring_complex_residue_field hC hV_top ht_inj hK_alg
    -- Scale `w = ![u, v, 1]` into `V^3` with at least one coordinate equal to `1`.
    have hscale : ∃ (lam₀ : K) (w' : Fin 3 → K),
        lam₀ ≠ 0 ∧ w' = lam₀ • ![u, v, (1 : K)] ∧
        (∀ i : Fin 3, w' i ∈ V) ∧ (∃ i₀ : Fin 3, w' i₀ = 1) := by
      by_cases huV : u ∈ V
      · by_cases hvV : v ∈ V
        · refine ⟨1, ![u, v, 1], one_ne_zero, (one_smul _ _).symm, fun i ↦ ?_, ⟨2, rfl⟩⟩
          match i with
          | 0 => exact huV
          | 1 => exact hvV
          | 2 => exact one_mem V
        · have hv0 : v ≠ 0 := fun h0 ↦ hvV (h0 ▸ zero_mem V)
          have hvinv : v⁻¹ ∈ V := (V.mem_or_inv_mem v).resolve_left hvV
          refine ⟨v⁻¹, ![v⁻¹ * u, 1, v⁻¹], inv_ne_zero hv0, ?_, fun i ↦ ?_, ⟨1, rfl⟩⟩
          · funext i; match i with
            | 0 => rfl
            | 1 => exact (inv_mul_cancel₀ hv0).symm
            | 2 => exact (mul_one v⁻¹).symm
          · match i with
            | 0 => exact mul_mem hvinv huV
            | 1 => exact one_mem V
            | 2 => exact hvinv
      · have hu0 : u ≠ 0 := fun h0 ↦ huV (h0 ▸ zero_mem V)
        have huinv : u⁻¹ ∈ V := (V.mem_or_inv_mem u).resolve_left huV
        by_cases hvuV : u⁻¹ * v ∈ V
        · refine ⟨u⁻¹, ![1, u⁻¹ * v, u⁻¹], inv_ne_zero hu0, ?_, fun i ↦ ?_, ⟨0, rfl⟩⟩
          · funext i; match i with
            | 0 => exact (inv_mul_cancel₀ hu0).symm
            | 1 => rfl
            | 2 => exact (mul_one u⁻¹).symm
          · match i with
            | 0 => exact one_mem V
            | 1 => exact hvuV
            | 2 => exact huinv
        · have hv0 : v ≠ 0 := fun h0 ↦ hvuV (by rw [h0, mul_zero]; exact zero_mem V)
          have huvV : v⁻¹ * u ∈ V := by
            have h1 := (V.mem_or_inv_mem (u⁻¹ * v)).resolve_left hvuV
            rwa [mul_inv_rev, inv_inv] at h1
          have hvinv : v⁻¹ ∈ V := by
            have h1 : v⁻¹ = (v⁻¹ * u) * u⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hu0, mul_one]
            rw [h1]; exact mul_mem huvV huinv
          refine ⟨v⁻¹, ![v⁻¹ * u, 1, v⁻¹], inv_ne_zero hv0, ?_, fun i ↦ ?_, ⟨1, rfl⟩⟩
          · funext i; match i with
            | 0 => rfl
            | 1 => exact (inv_mul_cancel₀ hv0).symm
            | 2 => exact (mul_one v⁻¹).symm
          · match i with
            | 0 => exact huvV
            | 1 => exact one_mem V
            | 2 => exact hvinv
    obtain ⟨lam₀, w', hlam₀_ne, hw'_eq, hw'_V, i₀, hi₀_one⟩ := hscale
    -- Residue center `p : Fin 3 → ℂ` with `w' i - p i ∈ m_V`.
    have hex_p : ∀ i : Fin 3, ∃ c : ℂ, InMaxIdeal V (w' i - algebraMap ℂ K c) :=
      fun i ↦ hres (w' i) (hw'_V i)
    choose p hp_max using hex_p
    have hp_ne : p ≠ 0 := by
      intro hp0
      have h1 := hp_max i₀
      rw [hi₀_one, hp0, Pi.zero_apply, map_zero, sub_zero] at h1
      exact h1.2 one_ne_zero (by rw [inv_one]; exact one_mem V)
    -- `aeval w' G = 0`, hence `eval p G = 0`, hence `eval p F = 0`.
    have hGp : MvPolynomial.eval p G = 0 := by
      have hwG : MvPolynomial.aeval w' G = 0 := by
        rw [hw'_eq, aeval_smul_of_isHomogeneous hG_hom, ← hπ_dehomogZ G]
        rw [(hπ_zero_iff g).mpr dvd_rfl, mul_zero]
      have hdiff : InMaxIdeal V (MvPolynomial.aeval w' G - algebraMap ℂ K (MvPolynomial.eval p G)) := by
        -- Prove by induction on any `P : MvPolynomial (Fin 3) ℂ`!
        have hind : ∀ P : MvPolynomial (Fin 3) ℂ,
            InMaxIdeal V (MvPolynomial.aeval w' P - algebraMap ℂ K (MvPolynomial.eval p P)) := by
          intro P
          induction P using MvPolynomial.induction_on with
          | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C, sub_self, inMaxIdeal_zero]
          | add a b iha ihb =>
            rw [map_add, map_add, map_add,
              show MvPolynomial.aeval w' a + MvPolynomial.aeval w' b -
                (algebraMap ℂ K (MvPolynomial.eval p a) + algebraMap ℂ K (MvPolynomial.eval p b)) =
                (MvPolynomial.aeval w' a - algebraMap ℂ K (MvPolynomial.eval p a)) +
                (MvPolynomial.aeval w' b - algebraMap ℂ K (MvPolynomial.eval p b)) by ring]
            exact inMaxIdeal_add iha ihb
          | mul_X a j iha =>
            rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X,
              show MvPolynomial.aeval w' a * w' j -
                algebraMap ℂ K (MvPolynomial.eval p a) * algebraMap ℂ K (p j) =
                (MvPolynomial.aeval w' a - algebraMap ℂ K (MvPolynomial.eval p a)) * w' j +
                algebraMap ℂ K (MvPolynomial.eval p a) * (w' j - algebraMap ℂ K (p j)) by ring]
            exact inMaxIdeal_add (inMaxIdeal_mul_right iha (hw'_V j))
              (inMaxIdeal_mul_left (hC _) (hp_max j))
        exact hind G
      rw [hwG, zero_sub] at hdiff
      have hneg := inMaxIdeal_neg hdiff
      rw [neg_neg] at hneg
      by_contra hne
      exact not_inMaxIdeal_algebraMap hC hne hneg
    have hFp : MvPolynomial.eval p F = 0 := by rw [hprod, map_mul, hGp, zero_mul]
    -- Obtain invertible chart matrix `M` at `p` with non-dicritical germ `(ω.chartA M, ω.chartB M)`.
    obtain ⟨M, hMdet, hMcol, hMnd⟩ := exists_nonDicritical_chart_at ω hnd hp_ne hFp
    -- Local coordinates `z = M⁻¹ *ᵥ w'`, `x = z 0 / z 2`, `y = z 1 / z 2`.
    let MinvK : Matrix (Fin 3) (Fin 3) K := M⁻¹.map (algebraMap ℂ K)
    let MK : Matrix (Fin 3) (Fin 3) K := M.map (algebraMap ℂ K)
    have hMK_mul : MK * MinvK = 1 := by
      dsimp only [MK, MinvK]
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet), Matrix.map_one (algebraMap ℂ K) (map_zero _) (map_one _)]
    have hMinvK_mul : MinvK * MK = 1 := by
      dsimp only [MK, MinvK]
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet), Matrix.map_one (algebraMap ℂ K) (map_zero _) (map_one _)]
    let z : Fin 3 → K := Matrix.mulVec MinvK w'
    have hMinv_p : Matrix.mulVec MinvK (fun i ↦ algebraMap ℂ K (p i)) = ![0, 0, (1 : K)] := by
      have hp_eq : (fun i ↦ algebraMap ℂ K (p i)) = Matrix.mulVec MK ![0, 0, (1 : K)] := by
        funext i; simp [MK, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hMcol i]
      rw [hp_eq, Matrix.mulVec_mulVec, hMinvK_mul, Matrix.one_mulVec]
    have hz_diff : ∀ j : Fin 3, InMaxIdeal V (z j - (![0, 0, (1 : K)] j)) := by
      intro j
      have h1 : z j - (![0, 0, (1 : K)] j) =
          ∑ i : Fin 3, algebraMap ℂ K (M⁻¹ j i) * (w' i - algebraMap ℂ K (p i)) := by
        rw [← congr_fun hMinv_p j]
        simp only [z, MinvK, Matrix.mulVec, dotProduct, Matrix.map_apply]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
      rw [h1]
      exact inMaxIdeal_sum _ _ fun i _ ↦ inMaxIdeal_mul_left (hC _) (hp_max i)
    have hz0_max : InMaxIdeal V (z 0) := by simpa using hz_diff 0
    have hz1_max : InMaxIdeal V (z 1) := by simpa using hz_diff 1
    have hz2_sub : InMaxIdeal V (z 2 - 1) := by simpa using hz_diff 2
    have hz2_V : z 2 ∈ V := by
      have : z 2 = (z 2 - 1) + 1 := by ring
      rw [this]; exact add_mem hz2_sub.1 (one_mem V)
    have hz2_not_max : ¬ InMaxIdeal V (z 2) := by
      intro h2
      have h1 : InMaxIdeal V (1 : K) := by
        have : (1 : K) = z 2 - (z 2 - 1) := by ring
        rw [this]; exact inMaxIdeal_sub h2 hz2_sub
      exact h1.2 one_ne_zero (by rw [inv_one]; exact one_mem V)
    have hz2_ne : z 2 ≠ 0 := fun h0 ↦ hz2_not_max (h0 ▸ inMaxIdeal_zero V)
    have hz2_inv_V : (z 2)⁻¹ ∈ V := (inv_mem_of_not_inMaxIdeal hz2_V hz2_not_max).2
    let x : K := z 0 / z 2
    let y : K := z 1 / z 2
    have hx_max : InMaxIdeal V x := inMaxIdeal_mul_right hz0_max hz2_inv_V
    have hy_max : InMaxIdeal V y := inMaxIdeal_mul_right hz1_max hz2_inv_V
    -- Scaling identity: `MK *ᵥ ![x, y, 1] = μ • ![u, v, 1]` with `μ = (z 2)⁻¹ * lam₀ ≠ 0`.
    let μ : K := (z 2)⁻¹ * lam₀
    have hμ_ne : μ ≠ 0 := mul_ne_zero (inv_ne_zero hz2_ne) hlam₀_ne
    have hMxy : Matrix.mulVec MK ![x, y, 1] = μ • ![u, v, (1 : K)] := by
      have hxy_eq : ![x, y, (1 : K)] = (z 2)⁻¹ • z := by
        funext i
        match i with
        | 0 => change z 0 / z 2 = (z 2)⁻¹ * z 0; rw [div_eq_mul_inv, mul_comm]
        | 1 => change z 1 / z 2 = (z 2)⁻¹ * z 1; rw [div_eq_mul_inv, mul_comm]
        | 2 => change (1 : K) = (z 2)⁻¹ * z 2; exact (inv_mul_cancel₀ hz2_ne).symm
      rw [hxy_eq, Matrix.mulVec_smul]
      have hMz : Matrix.mulVec MK z = w' := by
        dsimp only [z]; rw [Matrix.mulVec_mulVec, hMK_mul, Matrix.one_mulVec]
      rw [hMz, hw'_eq, smul_smul]
    -- `(x, y) ≠ (0, 0)` because `u` or `v` is transcendental over `ℂ`.
    have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hboth; push Not at hboth
      rcases hboth with ⟨hx0, hy0⟩
      rw [hx0, hy0] at hMxy
      have h2 := congr_fun hMxy 2
      have h0 := congr_fun hMxy 0
      have h1 := congr_fun hMxy 1
      simp only [MK, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, zero_add, mul_one, Pi.smul_apply, smul_eq_mul, hMcol] at h0 h1 h2
      have hp2_ne : p 2 ≠ 0 := fun hz ↦ hμ_ne (by rw [hz, map_zero] at h2; exact h2.symm)
      have hu_C : u = algebraMap ℂ K (p 0 / p 2) := by
        rw [map_div₀, h2]; exact eq_div_of_mul_eq hμ_ne (by linear_combination -h0)
      have hv_C : v = algebraMap ℂ K (p 1 / p 2) := by
        rw [map_div₀, h2]; exact eq_div_of_mul_eq hμ_ne (by linear_combination -h1)
      -- Contradiction: `aeval t` cannot be injective when both `u, v ∈ ℂ` (every `z ∈ K` is in `ℂ`!).
      have hsub_C : ∀ P : MvPolynomial (Fin 2) ℂ, ∃ c : ℂ, π P = algebraMap ℂ K c := fun P ↦ by
        refine ⟨MvPolynomial.eval ![p 0 / p 2, p 1 / p 2] P, ?_⟩
        rw [hπ_eq_aeval]
        induction P using MvPolynomial.induction_on with
        | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]
        | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
        | mul_X a j ih => rw [map_mul, map_mul, map_mul, ih]; fin_cases j <;> simp [hu_C, hv_C]
      obtain ⟨a, b, hb, ht_eq⟩ := hsurj_frac t
      obtain ⟨ca, hca⟩ := hsub_C a
      obtain ⟨cb, hcb⟩ := hsub_C b
      have hcb_ne : cb ≠ 0 := fun h0 ↦ hb (by rw [hcb, h0, map_zero])
      have ht_C : t = algebraMap ℂ K (ca / cb) := by rw [ht_eq, hca, hcb, map_div₀]
      have hpoly : Polynomial.aeval t (Polynomial.X - Polynomial.C (ca / cb)) =
          Polynomial.aeval t (0 : Polynomial ℂ) := by simp [ht_C]
      exact Polynomial.X_sub_C_ne_zero (ca / cb) (ht_inj hpoly)
    -- Define the chart-`M` polynomials `aM, bM, fM, gM, hM`.
    let aM : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (M 0 0) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
      MvPolynomial.C (M 1 0) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
      MvPolynomial.C (M 2 0) * MvPolynomial.aeval (chartLinearSubst M) ω.C
    let bM : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (M 0 1) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
      MvPolynomial.C (M 1 1) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
      MvPolynomial.C (M 2 1) * MvPolynomial.aeval (chartLinearSubst M) ω.C
    let fM : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) F
    let gM : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) G
    let hM : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) H
    have hchartA_eq : ω.chartA M = mvPolyToPowerSeries aM := rfl
    have hchartB_eq : ω.chartB M = mvPolyToPowerSeries bM := rfl
    have hfM_eq : fM = gM * hM := by dsimp only [fM, gM, hM]; rw [hprod, map_mul]
    -- Evaluation of `aeval (chartLinearSubst M) P` at `![x, y]` equals `aeval (μ • ![u, v, 1]) P`!
    have haeval_chart : ∀ P : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.aeval ![x, y] (MvPolynomial.aeval (chartLinearSubst M) P) =
          MvPolynomial.aeval (μ • ![u, v, (1 : K)]) P := by
      intro P
      rw [← hMxy]
      induction P using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
      | mul_X a j ih =>
        rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ih]
        congr 1
        simp [chartLinearSubst, MK, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hgM_xy : MvPolynomial.aeval ![x, y] gM = 0 := by
      rw [show gM = MvPolynomial.aeval (chartLinearSubst M) G from rfl, haeval_chart,
        aeval_smul_of_isHomogeneous hG_hom, ← hπ_dehomogZ G, (hπ_zero_iff g).mpr dvd_rfl, mul_zero]
    have hfM_xy : MvPolynomial.aeval ![x, y] fM = 0 := by rw [hfM_eq, map_mul, hgM_xy, zero_mul]
    -- Homogeneity cancellation: `aM(x, y) = ρ * (fM)_x(x, y)` and `bM(x, y) = ρ * (fM)_y(x, y)`!
    have hρ_aM : MvPolynomial.aeval ![x, y] aM =
        ρ * MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 0 fM) := by
      have hpd_fM : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 0 fM) =
          MvPolynomial.aeval ![x, y] hM * MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 0 gM) := by
        rw [hfM_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          hgM_xy, zero_mul, zero_add]
      rw [hpd_fM]
      have hpd_gM : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 0 gM) =
          μ ^ (dG - 1) * (algebraMap ℂ K (M 0 0) * π (dehomogZ (MvPolynomial.pderiv 0 G)) +
            algebraMap ℂ K (M 1 0) * π (dehomogZ (MvPolynomial.pderiv 1 G)) +
            algebraMap ℂ K (M 2 0) * π (dehomogZ (MvPolynomial.pderiv 2 G))) := by
        dsimp only [gM]
        rw [pderiv_chartLinearSubst M 0 G, Fin.sum_univ_three]
        simp only [map_add, map_mul, MvPolynomial.aeval_C, haeval_chart,
          show (0 : Fin 2).castSucc = 0 from rfl]
        rw [aeval_smul_of_isHomogeneous (hG_hom.pderiv (i := 0)),
          aeval_smul_of_isHomogeneous (hG_hom.pderiv (i := 1)),
          aeval_smul_of_isHomogeneous (hG_hom.pderiv (i := 2)),
          ← hπ_dehomogZ, ← hπ_dehomogZ, ← hπ_dehomogZ]
        ring
      have hhM_ev : MvPolynomial.aeval ![x, y] hM = μ ^ dH * π h := by
        dsimp only [hM]; rw [haeval_chart, aeval_smul_of_isHomogeneous hH_hom, ← hπ_dehomogZ H]
      have haM_ev : MvPolynomial.aeval ![x, y] aM =
          μ ^ (m + 1) * (algebraMap ℂ K (M 0 0) * π (dehomogZ ω.A) +
            algebraMap ℂ K (M 1 0) * π (dehomogZ ω.B) +
            algebraMap ℂ K (M 2 0) * π (dehomogZ ω.C)) := by
        dsimp only [aM]
        simp only [map_add, map_mul, MvPolynomial.aeval_C, haeval_chart]
        rw [aeval_smul_of_isHomogeneous ω.homA, aeval_smul_of_isHomogeneous ω.homB,
          aeval_smul_of_isHomogeneous ω.homC, ← hπ_dehomogZ, ← hπ_dehomogZ, ← hπ_dehomogZ]
        ring
      rw [haM_ev, hhM_ev, hpd_gM,
        show ω.A = ω.comp 0 from rfl, show ω.B = ω.comp 1 from rfl, show ω.C = ω.comp 2 from rfl,
        hρ_all 0, hρ_all 1, hρ_all 2]
      have hpow : μ ^ dH * μ ^ (dG - 1) = μ ^ (m + 1) := by
        rw [← pow_add, show dH + (dG - 1) = m + 1 by omega]
      linear_combination -(ρ * π h * (algebraMap ℂ K (M 0 0) * π (dehomogZ (MvPolynomial.pderiv 0 G)) +
        algebraMap ℂ K (M 1 0) * π (dehomogZ (MvPolynomial.pderiv 1 G)) +
        algebraMap ℂ K (M 2 0) * π (dehomogZ (MvPolynomial.pderiv 2 G)))) * hpow
    have hρ_bM : MvPolynomial.aeval ![x, y] bM =
        ρ * MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 fM) := by
      have hpd_fM : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 fM) =
          MvPolynomial.aeval ![x, y] hM * MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 gM) := by
        rw [hfM_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          hgM_xy, zero_mul, zero_add]
      rw [hpd_fM]
      have hpd_gM : MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 gM) =
          μ ^ (dG - 1) * (algebraMap ℂ K (M 0 1) * π (dehomogZ (MvPolynomial.pderiv 0 G)) +
            algebraMap ℂ K (M 1 1) * π (dehomogZ (MvPolynomial.pderiv 1 G)) +
            algebraMap ℂ K (M 2 1) * π (dehomogZ (MvPolynomial.pderiv 2 G))) := by
        dsimp only [gM]
        rw [pderiv_chartLinearSubst M 1 G, Fin.sum_univ_three]
        simp only [map_add, map_mul, MvPolynomial.aeval_C, haeval_chart,
          show (1 : Fin 2).castSucc = 1 from rfl]
        rw [aeval_smul_of_isHomogeneous (hG_hom.pderiv (i := 0)),
          aeval_smul_of_isHomogeneous (hG_hom.pderiv (i := 1)),
          aeval_smul_of_isHomogeneous (hG_hom.pderiv (i := 2)),
          ← hπ_dehomogZ, ← hπ_dehomogZ, ← hπ_dehomogZ]
        ring
      have hhM_ev : MvPolynomial.aeval ![x, y] hM = μ ^ dH * π h := by
        dsimp only [hM]; rw [haeval_chart, aeval_smul_of_isHomogeneous hH_hom, ← hπ_dehomogZ H]
      have hbM_ev : MvPolynomial.aeval ![x, y] bM =
          μ ^ (m + 1) * (algebraMap ℂ K (M 0 1) * π (dehomogZ ω.A) +
            algebraMap ℂ K (M 1 1) * π (dehomogZ ω.B) +
            algebraMap ℂ K (M 2 1) * π (dehomogZ ω.C)) := by
        dsimp only [bM]
        simp only [map_add, map_mul, MvPolynomial.aeval_C, haeval_chart]
        rw [aeval_smul_of_isHomogeneous ω.homA, aeval_smul_of_isHomogeneous ω.homB,
          aeval_smul_of_isHomogeneous ω.homC, ← hπ_dehomogZ, ← hπ_dehomogZ, ← hπ_dehomogZ]
        ring
      rw [hbM_ev, hhM_ev, hpd_gM,
        show ω.A = ω.comp 0 from rfl, show ω.B = ω.comp 1 from rfl, show ω.C = ω.comp 2 from rfl,
        hρ_all 0, hρ_all 1, hρ_all 2]
      have hpow : μ ^ dH * μ ^ (dG - 1) = μ ^ (m + 1) := by
        rw [← pow_add, show dH + (dG - 1) = m + 1 by omega]
      linear_combination -(ρ * π h * (algebraMap ℂ K (M 0 1) * π (dehomogZ (MvPolynomial.pderiv 0 G)) +
        algebraMap ℂ K (M 1 1) * π (dehomogZ (MvPolynomial.pderiv 1 G)) +
        algebraMap ℂ K (M 2 1) * π (dehomogZ (MvPolynomial.pderiv 2 G)))) * hpow
    -- `fM` is squarefree and invariant under `(aM, bM)`.
    have hfM_sqf : Squarefree fM := by
      have hfM_de : fM = dehomogZ (linAlgHom3 M F) := by
        have haux : ∀ P : MvPolynomial (Fin 3) ℂ,
            MvPolynomial.aeval (chartLinearSubst M) P = dehomogZ (linAlgHom3 M P) := fun P ↦ by
          induction P using MvPolynomial.induction_on with
          | C c => simp [linAlgHom3, dehomogZ]
          | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
          | mul_X a j ih =>
            rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X]
            congr 1
            simp [chartLinearSubst, linAlgHom3, linSubst3, dehomogZ]
        exact haux F
      rw [hfM_de]
      have hlin_sqf : Squarefree (linAlgHom3 M F) := by
        have hinv : ∀ Q, linAlgHom3 M⁻¹ (linAlgHom3 M Q) = Q := fun Q ↦ by
          rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet),
            linAlgHom3_one, AlgHom.id_apply]
        intro q ⟨r, hr⟩
        have h1 := congr_arg (linAlgHom3 M⁻¹) hr
        rw [hinv, map_mul, map_mul] at h1
        have hu := hF_sqf (linAlgHom3 M⁻¹ q) ⟨linAlgHom3 M⁻¹ r, h1⟩
        have hinv' : linAlgHom3 M (linAlgHom3 M⁻¹ q) = q := by
          rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet),
            linAlgHom3_one, AlgHom.id_apply]
        simpa [hinv'] using hu.map (linAlgHom3 M).toRingHom
      exact dehomogZ_squarefree_of_homog (isHomogeneous_linAlgHom3 M hF_hom) hlin_sqf
    have hfM_inv : fM ∣ (aM * MvPolynomial.pderiv 1 fM - bM * MvPolynomial.pderiv 0 fM) :=
      chart_invariant_of_isInvariantCurve ω hF_hom hnd.2.2.1 M
    -- Helper: given `(x', y', A', B', f')` with `x' ≠ 0`, `x', y' ∈ m_V`, `f'` squarefree & invariant,
    -- `A'(x', y') = ρ f'_x(x', y')`, `B'(x', y') = ρ f'_y(x', y')`, conclude `ρ ∈ V` via `residue_mem_valuationSubring`.
    have hfinish : ∀ (x' y' : K) (A' B' f' : MvPolynomial (Fin 2) ℂ),
        InMaxIdeal V x' → InMaxIdeal V y' → x' ≠ 0 →
        IsNonDicriticalGerm (mvPolyToPowerSeries A') (mvPolyToPowerSeries B') →
        Squarefree f' →
        MvPolynomial.aeval ![x', y'] f' = 0 →
        f' ∣ (A' * MvPolynomial.pderiv 1 f' - B' * MvPolynomial.pderiv 0 f') →
        MvPolynomial.aeval ![x', y'] A' = ρ * MvPolynomial.aeval ![x', y'] (MvPolynomial.pderiv 0 f') →
        MvPolynomial.aeval ![x', y'] B' = ρ * MvPolynomial.aeval ![x', y'] (MvPolynomial.pderiv 1 f') →
        ρ ∈ V := by
      intro x' y' A' B' f' hx' hy' hx'0 hnd' hsq' hf'0 hinv' hρA' hρB'
      have hf'_ne : f' ≠ 0 := hsq'.ne_zero
      -- Peel `MvPolynomial.X 0` into `eX0 = true` if `X 0 ∣ f'`.
      by_cases hX0_dvd : MvPolynomial.X (0 : Fin 2) ∣ f'
      · rcases hX0_dvd with ⟨f₁, hf₁⟩
        have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf'_ne (by rw [hf₁, h0, mul_zero])
        have hf₁_sqf : Squarefree f₁ := fun q hq ↦
          hsq' q (dvd_trans hq ⟨MvPolynomial.X 0, by rw [hf₁, mul_comm]⟩)
        have hndX0_f₁ : ¬ (MvPolynomial.X (0 : Fin 2) ∣ f₁) := by
          rintro ⟨q, hq⟩
          exact (prime_mvPoly_X (0 : Fin 2)).not_isUnit (hsq' _ ⟨q, by rw [hf₁, hq]; ring⟩)
        have hndX0_ps : ¬ ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f₁) := fun hd ↦ by
          apply hndX0_f₁
          have h0 := (X0_dvd_iff (mvPolyToPowerSeries f₁)).mp hd
          refine ⟨∑ e ∈ f₁.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (f₁.coeff e), ?_⟩
          conv_lhs => rw [f₁.as_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have he0 : 1 ≤ e 0 := by
            by_contra hlt; have he00 : e 0 = 0 := by omega
            have hfmt : e = Finsupp.single 1 (e 1) := by ext i; fin_cases i <;> simp [he00]
            exact MvPolynomial.mem_support_iff.mp he (by rw [hfmt]; exact h0 (e 1))
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
            show Finsupp.single (0 : Fin 2) 1 + (e - Finsupp.single 0 1) = e by
              ext i; fin_cases i <;> simp <;> omega]
        have hf₁_xy : MvPolynomial.aeval ![x', y'] f₁ = 0 := by
          rw [hf₁, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hf'0
          exact (mul_eq_zero.mp hf'0).resolve_left hx'0
        have hX0_B' : MvPolynomial.X (0 : Fin 2) ∣ B' := by
          have h1 : MvPolynomial.X (0 : Fin 2) ∣
              (A' * MvPolynomial.pderiv 1 f' - B' * MvPolynomial.pderiv 0 f') :=
            dvd_trans ⟨f₁, hf₁⟩ hinv'
          have hid : A' * MvPolynomial.pderiv 1 f' - B' * MvPolynomial.pderiv 0 f' =
              MvPolynomial.X 0 * (A' * MvPolynomial.pderiv 1 f₁ - B' * MvPolynomial.pderiv 0 f₁) -
              B' * f₁ := by
            rw [hf₁, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            ring
          rw [hid] at h1
          have h2 : MvPolynomial.X (0 : Fin 2) ∣ B' * f₁ := (dvd_sub_right (dvd_mul_right _ _)).mp h1
          exact ((prime_mvPoly_X (0 : Fin 2)).dvd_or_dvd h2).resolve_right hndX0_f₁
        have hf₁_cc : f₁.coeff 0 = 0 := by
          have h1 := aeval_mem_and_sub_coeff_zero_inMaxIdeal hC hx' hy' f₁
          rw [hf₁_xy, zero_sub] at h1
          have h2 := inMaxIdeal_neg h1.2
          rw [neg_neg] at h2
          by_contra hne; exact not_inMaxIdeal_algebraMap hC hne h2
        have hyord_pos : 1 ≤ yOrder (mvPolyToPowerSeries f₁) := by
          have hreg := isYRegular_yOrder hndX0_ps
          by_contra hlt
          have h0 : yOrder (mvPolyToPowerSeries f₁) = 0 := by omega
          rw [h0] at hreg
          have hne := hreg.2
          rw [coeff_sliceX, Finsupp.single_zero, Finsupp.single_zero, zero_add] at hne
          exact hne hf₁_cc
        have hsq_ps : Squarefree (mvPolyToPowerSeries (eDivPoly true false * f₁)) := by
          have h1 : Squarefree (mvPolyToPowerSeries f₁) :=
            squarefree_mvPolyToPowerSeries_of_not_dvd_X0 hf₁_ne hf₁_sqf hndX0_ps
          have hX0_prime_ps : Prime (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) := by
            refine ⟨fun h0 ↦ (one_ne_zero (α := ℂ)) (by
                have := congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h0
                rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_same, map_zero] at this
                exact this),
              fun hu ↦ zero_ne_one (isUnit_zero_iff.mp (by
                have := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu; simp at this)),
              fun a b hab ↦ ?_⟩
            by_contra hnor; push Not at hnor
            exact hnor.2 (by simpa using X0_pow_dvd_mul_of_not_dvd (k := 1) hnor.1 (by simpa using hab))
          have hX0_ps : mvPolyToPSAlgHom (MvPolynomial.X (0 : Fin 2)) = MvPowerSeries.X 0 := by
            ext e
            change (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ).coeff e = _
            simp [MvPolynomial.X, MvPowerSeries.X, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial, eq_comm]
          have hed : eDivPoly true false = MvPolynomial.X 0 := by simp [eDivPoly]
          rw [hed, show mvPolyToPowerSeries (MvPolynomial.X 0 * f₁) =
            MvPowerSeries.X 0 * mvPolyToPowerSeries f₁ from by
              change mvPolyToPSAlgHom (MvPolynomial.X 0 * f₁) = _
              rw [map_mul, hX0_ps]; rfl]
          intro q ⟨r, hr⟩
          by_cases hqX0 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ∣ q
          · rcases hqX0 with ⟨q', rfl⟩
            have h2 : mvPolyToPowerSeries f₁ = MvPowerSeries.X 0 * (q' * q' * r) :=
              mul_left_cancel₀ hX0_prime_ps.ne_zero (by linear_combination hr)
            exact absurd ⟨q' * q' * r, h2⟩ hndX0_ps
          · have hX0_r : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ∣ r := by
              have h2 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ∣ q * (q * r) :=
                ⟨mvPolyToPowerSeries f₁, by linear_combination -hr⟩
              exact (hX0_prime_ps.dvd_or_dvd ((hX0_prime_ps.dvd_or_dvd h2).resolve_left hqX0)).resolve_left hqX0
            rcases hX0_r with ⟨r', rfl⟩
            have h2 : mvPolyToPowerSeries f₁ = q * q * r' :=
              mul_left_cancel₀ hX0_prime_ps.ne_zero (by linear_combination hr)
            exact h1 q ⟨r', h2⟩
        have hed : eDivPoly true false = MvPolynomial.X 0 := by simp [eDivPoly]
        have hinv_ps : mvPolyToPowerSeries (eDivPoly true false * f₁) ∣
            mvPolyToPowerSeries A' * psDeriv 1 (mvPolyToPowerSeries (eDivPoly true false * f₁)) -
            mvPolyToPowerSeries B' * psDeriv 0 (mvPolyToPowerSeries (eDivPoly true false * f₁)) := by
          rw [hed, ← hf₁, psDeriv_mvPolyToPowerSeries, psDeriv_mvPolyToPowerSeries]
          rcases hinv' with ⟨q, hq⟩
          refine ⟨mvPolyToPowerSeries q, ?_⟩
          have h1 := congr_arg mvPolyToPSAlgHom hq
          change mvPolyToPSAlgHom A' * mvPolyToPSAlgHom (MvPolynomial.pderiv 1 f') -
            mvPolyToPSAlgHom B' * mvPolyToPSAlgHom (MvPolynomial.pderiv 0 f') =
            mvPolyToPSAlgHom f' * mvPolyToPSAlgHom q
          simpa only [map_sub, map_mul] using h1
        have hρA₁ : MvPolynomial.aeval ![x', y'] A' =
            ρ * MvPolynomial.aeval ![x', y'] (eDivPoly true false * MvPolynomial.pderiv 0 f₁) := by
          rw [hρA', hf₁, hed, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            MvPolynomial.pderiv_X_self, mul_one, map_add, hf₁_xy, add_zero]
        have hρB₁ : MvPolynomial.aeval ![x', y'] B' =
            ρ * MvPolynomial.aeval ![x', y'] (eDivPoly true false * MvPolynomial.pderiv 1 f₁) := by
          rw [hρB', hf₁, hed, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero]
        exact residue_mem_valuationSubring hC hres (yOrder (mvPolyToPowerSeries f₁)) hyord_pos
          x' y' ρ A' B' f₁ true false hx' hy' hx'0 (fun h ↦ by cases h) hnd'
          (fun _ ↦ hX0_B') (fun h ↦ by cases h) hsq_ps hndX0_ps rfl hf₁_xy hinv_ps hρA₁ hρB₁
      · -- `¬ X 0 ∣ f'`: apply `residue_mem_valuationSubring` with `eX0 = false, eX1 = false`!
        have hndX0_ps : ¬ ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f') := fun hd ↦ by
          apply hX0_dvd
          have h0 := (X0_dvd_iff (mvPolyToPowerSeries f')).mp hd
          refine ⟨∑ e ∈ f'.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (f'.coeff e), ?_⟩
          conv_lhs => rw [f'.as_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have he0 : 1 ≤ e 0 := by
            by_contra hlt; have he00 : e 0 = 0 := by omega
            have hfmt : e = Finsupp.single 1 (e 1) := by ext i; fin_cases i <;> simp [he00]
            exact MvPolynomial.mem_support_iff.mp he (by rw [hfmt]; exact h0 (e 1))
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
            show Finsupp.single (0 : Fin 2) 1 + (e - Finsupp.single 0 1) = e by
              ext i; fin_cases i <;> simp <;> omega]
        have hf'_cc : f'.coeff 0 = 0 := by
          have h1 := aeval_mem_and_sub_coeff_zero_inMaxIdeal hC hx' hy' f'
          rw [hf'0, zero_sub] at h1
          have h2 := inMaxIdeal_neg h1.2
          rw [neg_neg] at h2
          by_contra hne; exact not_inMaxIdeal_algebraMap hC hne h2
        have hyord_pos : 1 ≤ yOrder (mvPolyToPowerSeries f') := by
          have hreg := isYRegular_yOrder hndX0_ps
          by_contra hlt
          have h0 : yOrder (mvPolyToPowerSeries f') = 0 := by omega
          rw [h0] at hreg
          have hne := hreg.2
          rw [coeff_sliceX, Finsupp.single_zero, Finsupp.single_zero, zero_add] at hne
          exact hne hf'_cc
        have hed : eDivPoly false false = 1 := by simp [eDivPoly]
        have hsq_ps : Squarefree (mvPolyToPowerSeries (eDivPoly false false * f')) := by
          rw [hed, one_mul]
          exact squarefree_mvPolyToPowerSeries_of_not_dvd_X0 hf'_ne hsq' hndX0_ps
        have hinv_ps : mvPolyToPowerSeries (eDivPoly false false * f') ∣
            mvPolyToPowerSeries A' * psDeriv 1 (mvPolyToPowerSeries (eDivPoly false false * f')) -
            mvPolyToPowerSeries B' * psDeriv 0 (mvPolyToPowerSeries (eDivPoly false false * f')) := by
          rw [hed, one_mul, psDeriv_mvPolyToPowerSeries, psDeriv_mvPolyToPowerSeries]
          rcases hinv' with ⟨q, hq⟩
          refine ⟨mvPolyToPowerSeries q, ?_⟩
          have h1 := congr_arg mvPolyToPSAlgHom hq
          change mvPolyToPSAlgHom A' * mvPolyToPSAlgHom (MvPolynomial.pderiv 1 f') -
            mvPolyToPSAlgHom B' * mvPolyToPSAlgHom (MvPolynomial.pderiv 0 f') =
            mvPolyToPSAlgHom f' * mvPolyToPSAlgHom q
          simpa only [map_sub, map_mul] using h1
        exact residue_mem_valuationSubring hC hres (yOrder (mvPolyToPowerSeries f')) hyord_pos
          x' y' ρ A' B' f' false false hx' hy' hx'0 (fun h ↦ by cases h) hnd'
          (fun h ↦ by cases h) (fun h ↦ by cases h) hsq_ps hndX0_ps rfl hf'0 hinv_ps
          (by simpa [hed] using hρA') (by simpa [hed] using hρB')
    -- Apply `hfinish` directly if `x ≠ 0`, or after swapping `(x, y)` if `y ≠ 0`.
    rcases hxy_ne with hx0 | hy0
    · exact hfinish x y aM bM fM hx_max hy_max hx0 hMnd hfM_sqf hfM_xy hfM_inv hρ_aM hρ_bM
    · have haeval_sw : ∀ P : MvPolynomial (Fin 2) ℂ,
          MvPolynomial.aeval ![y, x] (swapMv2 P) = MvPolynomial.aeval ![x, y] P := fun P ↦ by
        induction P using MvPolynomial.induction_on with
        | C c => simp [swapMv2]
        | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
        | mul_X a j ih => rw [map_mul, map_mul, map_mul, ih]; fin_cases j <;> simp [swapMv2]
      have hnd_sw : IsNonDicriticalGerm (mvPolyToPowerSeries (swapMv2 bM))
          (mvPolyToPowerSeries (swapMv2 aM)) := by
        rw [mvPolyToPowerSeries_swapMv2, mvPolyToPowerSeries_swapMv2]
        exact isNonDicriticalGerm_swapXY hMnd
      have hsq_sw : Squarefree (swapMv2 fM) := by
        have hinv : ∀ P, swapMv2 (swapMv2 P) = P := fun P ↦ by
          simp only [swapMv2, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
          rw [show (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap 0 1) = id by
            funext i; fin_cases i <;> decide, MvPolynomial.rename_id, AlgHom.id_apply]
        intro q ⟨r, hr⟩
        have h1 := congr_arg swapMv2 hr
        rw [hinv, map_mul, map_mul] at h1
        have hu := hfM_sqf (swapMv2 q) ⟨swapMv2 r, h1⟩
        simpa [hinv] using hu.map swapMv2.toRingHom
      have hinv_sw : swapMv2 fM ∣
          (swapMv2 bM * MvPolynomial.pderiv 1 (swapMv2 fM) -
           swapMv2 aM * MvPolynomial.pderiv 0 (swapMv2 fM)) := by
        rcases hfM_inv with ⟨q, hq⟩
        refine ⟨-swapMv2 q, ?_⟩
        have h1 := congr_arg swapMv2 hq
        rw [map_sub, map_mul, map_mul, map_mul, ← swapMv2_pderiv 1, ← swapMv2_pderiv 0] at h1
        simp only [Equiv.swap_apply_right, Equiv.swap_apply_left] at h1
        linear_combination -h1
      have hρA_sw : MvPolynomial.aeval ![y, x] (swapMv2 bM) =
          ρ * MvPolynomial.aeval ![y, x] (MvPolynomial.pderiv 0 (swapMv2 fM)) := by
        rw [haeval_sw, show (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 1 from rfl, swapMv2_pderiv 1,
          haeval_sw]
        exact hρ_bM
      have hρB_sw : MvPolynomial.aeval ![y, x] (swapMv2 aM) =
          ρ * MvPolynomial.aeval ![y, x] (MvPolynomial.pderiv 1 (swapMv2 fM)) := by
        rw [haeval_sw, show (1 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0 from rfl, swapMv2_pderiv 0,
          haeval_sw]
        exact hρ_aM
      exact hfinish y x (swapMv2 bM) (swapMv2 aM) (swapMv2 fM) hy_max hx_max hy0 hnd_sw hsq_sw
        (by rw [haeval_sw]; exact hfM_xy) hinv_sw hρA_sw hρB_sw
  -- Conclude `∃ lam : ℂ, algebraMap ℂ K lam = ρ`!
  obtain ⟨lam, hlam⟩ := exists_eq_algebraMap_of_isIntegral_poly_and_inv ht_inj
    (monic_poly_of_forall_valuationSubring (t := t) hρ_mem)
    (monic_poly_of_forall_valuationSubring (t := t⁻¹) hρ_mem)
  refine ⟨lam, fun s ↦ ?_⟩
  have hhom_rhs : (ω.comp s - MvPolynomial.C lam * H * MvPolynomial.pderiv s G).IsHomogeneous (m + 1) := by
    have hωs : (ω.comp s).IsHomogeneous (m + 1) := by
      fin_cases s
      · exact ω.homA
      · exact ω.homB
      · exact ω.homC
    have hprod_hom : (MvPolynomial.C lam * H * MvPolynomial.pderiv s G).IsHomogeneous (m + 1) := by
      have h1 := ((MvPolynomial.isHomogeneous_C (Fin 3) lam).mul hH_hom).mul (hG_hom.pderiv (i := s))
      rwa [show 0 + dH + (dG - 1) = m + 1 by omega] at h1
    exact hωs.sub hprod_hom
  refine dehomogZ_dvd_iff_of_homog hG_hom hhom_rhs hndX2 ?_
  rw [← hπ_zero_iff]
  simp only [map_sub, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, hlam]
  rw [hρ_all s]; ring

private lemma isHomogeneous_swap02Mv3 {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) : (swap02Mv3 P).IsHomogeneous d := by
  intro e he
  have hsw2 : (Equiv.swap (0 : Fin 3) 2 : Fin 3 → Fin 3) ∘ Equiv.swap (0 : Fin 3) 2 = id := by
    funext i; fin_cases i <;> decide
  have he' : P.coeff (Finsupp.mapDomain (Equiv.swap (0 : Fin 3) 2) e) ≠ 0 := by
    have h1 : (swap02Mv3 P).coeff e = P.coeff (Finsupp.mapDomain (Equiv.swap (0 : Fin 3) 2) e) := by
      change (MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) P).coeff e = _
      have heeq : e = Finsupp.mapDomain (Equiv.swap (0 : Fin 3) 2)
          (Finsupp.mapDomain (Equiv.swap (0 : Fin 3) 2) e) := by
        rw [← Finsupp.mapDomain_comp, hsw2, Finsupp.mapDomain_id]
      conv_lhs => rw [heeq]
      exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 3) 2).injective P _
    rwa [← h1]
  have hdeg := hP he'
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg ⊢
  simp only [Fin.sum_univ_three, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  have h0 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 3) 2) e) 0 = e 2 := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]; rfl
  have h1 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 3) 2) e) 1 = e 1 := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]; rfl
  have h2 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 3) 2) e) 2 = e 0 := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]; rfl
  rw [h0, h1, h2] at hdeg; omega

private lemma eval_swap02Mv3 (p' : Fin 3 → ℂ) (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval p' (swap02Mv3 P) =
      MvPolynomial.eval (fun i ↦ p' (Equiv.swap (0 : Fin 3) 2 i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [swap02Mv3]
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | mul_X a j ih => rw [map_mul, map_mul, map_mul, ih]; simp [swap02Mv3]

private lemma aeval_chartLinearSubst_swap02 (M M' : Matrix (Fin 3) (Fin 3) ℂ)
    (h0 : ∀ k : Fin 3, M' 0 k = M 2 k)
    (h1 : ∀ k : Fin 3, M' 1 k = M 1 k)
    (h2 : ∀ k : Fin 3, M' 2 k = M 0 k)
    (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.aeval (chartLinearSubst M') (swap02Mv3 P) =
      MvPolynomial.aeval (chartLinearSubst M) P := by
  have hX0 : swap02Mv3 (MvPolynomial.X (0 : Fin 3)) = MvPolynomial.X 2 := by simp [swap02Mv3]
  have hX1 : swap02Mv3 (MvPolynomial.X (1 : Fin 3)) = MvPolynomial.X 1 := by
    simp [swap02Mv3, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]
  have hX2 : swap02Mv3 (MvPolynomial.X (2 : Fin 3)) = MvPolynomial.X 0 := by simp [swap02Mv3]
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show swap02Mv3 (MvPolynomial.C c) = MvPolynomial.C c by simp [swap02Mv3]]
    simp only [MvPolynomial.aeval_C]
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | mul_X a j ih =>
    rw [map_mul, map_mul, map_mul, ih]
    match j with
    | 0 => rw [hX0, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; simp only [chartLinearSubst, h2]
    | 1 => rw [hX1, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; simp only [chartLinearSubst, h1]
    | 2 => rw [hX2, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; simp only [chartLinearSubst, h0]

private lemma chartAB_swap02 {m : ℕ} (ω ω' : HomogOneForm m)
    (hA : ω'.A = swap02Mv3 ω.C) (hB : ω'.B = swap02Mv3 ω.B) (hC : ω'.C = swap02Mv3 ω.A)
    (M M' : Matrix (Fin 3) (Fin 3) ℂ)
    (h0 : ∀ k : Fin 3, M' 0 k = M 2 k)
    (h1 : ∀ k : Fin 3, M' 1 k = M 1 k)
    (h2 : ∀ k : Fin 3, M' 2 k = M 0 k) :
    ω'.chartA M' = ω.chartA M ∧ ω'.chartB M' = ω.chartB M := by
  have hcs := aeval_chartLinearSubst_swap02 M M' h0 h1 h2
  constructor
  · unfold HomogOneForm.chartA
    apply congr_arg mvPolyToPowerSeries
    rw [hA, hB, hC, hcs, hcs, hcs, h0, h1, h2]
    ring
  · unfold HomogOneForm.chartB
    apply congr_arg mvPolyToPowerSeries
    rw [hA, hB, hC, hcs, hcs, hcs, h0, h1, h2]
    ring

/-- **Constant Poincaré Residue (General Case)**:
Removes the `¬ X 2 ∣ G` restriction by applying `swap02Mv3` when `X 2 ∣ G`. -/
theorem constant_residue_of_nonDicritical {m : ℕ} (ω : HomogOneForm m)
    {F G H : MvPolynomial (Fin 3) ℂ} {dG dH : ℕ}
    (hF_hom : F.IsHomogeneous (m + 2))
    (hnd : ω.IsNonDicriticalCurve F)
    (hG_irr : Irreducible G) (hG_hom : G.IsHomogeneous dG) (hdG : 0 < dG)
    (hH_hom : H.IsHomogeneous dH) (hprod : F = G * H) :
    ∃ lam : ℂ, ∀ s : Fin 3,
      G ∣ (ω.comp s - MvPolynomial.C lam * H * MvPolynomial.pderiv s G) := by
  by_cases hX2 : MvPolynomial.X (2 : Fin 3) ∣ G
  · let P₀₂ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
    have hP_det : P₀₂.det ≠ 0 := by rw [Matrix.det_fin_three]; norm_num [P₀₂]
    let ω' : HomogOneForm m := {
      A := swap02Mv3 ω.C
      B := swap02Mv3 ω.B
      C := swap02Mv3 ω.A
      homA := isHomogeneous_swap02Mv3 ω.homC
      homB := isHomogeneous_swap02Mv3 ω.homB
      homC := isHomogeneous_swap02Mv3 ω.homA
      euler := by
        have h1 := congr_arg swap02Mv3 ω.euler
        simp only [map_add, map_mul, map_zero, swap02Mv3, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
          show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] at h1
        simp only [swap02Mv3, MvPolynomial.renameEquiv_apply]
        linear_combination h1
    }
    have hsw_inv : ∀ P : MvPolynomial (Fin 3) ℂ, swap02Mv3 (swap02Mv3 P) = P := fun P ↦ by
      simp only [swap02Mv3, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
      rw [show (Equiv.swap (0 : Fin 3) 2 ∘ Equiv.swap 0 2) = id by
        funext i; fin_cases i <;> decide, MvPolynomial.rename_id, AlgHom.id_apply]
    have hω'_comp : ∀ s : Fin 3, ω'.comp (Equiv.swap (0 : Fin 3) 2 s) = swap02Mv3 (ω.comp s) := by
      intro s; fin_cases s <;> rfl
    have hndX2' : ¬ (MvPolynomial.X (2 : Fin 3) ∣ swap02Mv3 G) := by
      intro hd
      have hX0 : MvPolynomial.X (0 : Fin 3) ∣ G := by
        rcases hd with ⟨q, hq⟩
        refine ⟨swap02Mv3 q, ?_⟩
        have h1 := congr_arg swap02Mv3 hq
        rw [hsw_inv, map_mul] at h1
        simpa [swap02Mv3] using h1
      rcases hX2 with ⟨u2, hu2⟩
      have hu2_u : IsUnit u2 :=
        (hG_irr.isUnit_or_isUnit hu2).resolve_left (prime_mvPoly_X (2 : Fin 3)).not_isUnit
      have hX0_X2 : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) ∣ MvPolynomial.X (2 : Fin 3) := by
        rcases hu2_u with ⟨u2', rfl⟩
        rcases hX0 with ⟨q, hq⟩
        exact ⟨q * (↑(u2'⁻¹) : MvPolynomial (Fin 3) ℂ), by
          rw [hu2] at hq
          have h1 := congr_arg (· * (↑(u2'⁻¹) : MvPolynomial (Fin 3) ℂ)) hq
          rw [mul_assoc, Units.mul_inv, mul_one] at h1; linear_combination h1⟩
      rcases hX0_X2 with ⟨q, hq⟩
      have h1 := congr_arg (MvPolynomial.eval (fun i : Fin 3 ↦ if i = 2 then (1 : ℂ) else 0)) hq
      simp only [map_mul, MvPolynomial.eval_X, Fin.reduceEq, ↓reduceIte, zero_mul] at h1
      exact one_ne_zero h1
    have hG'_irr : Irreducible (swap02Mv3 G) := by
      refine ⟨fun hu ↦ hG_irr.not_isUnit (by simpa [hsw_inv] using hu.map swap02Mv3.toRingHom),
        fun a b hab ↦ ?_⟩
      have h1 := congr_arg swap02Mv3 hab
      rw [hsw_inv, map_mul] at h1
      rcases hG_irr.isUnit_or_isUnit h1 with hu | hu
      · left; simpa [hsw_inv] using hu.map swap02Mv3.toRingHom
      · right; simpa [hsw_inv] using hu.map swap02Mv3.toRingHom
    have hnd' : ω'.IsNonDicriticalCurve (swap02Mv3 F) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h0; exact hnd.1 (by rw [← hsw_inv F, h0, map_zero])
      · intro q ⟨r, hr⟩
        have h1 := congr_arg swap02Mv3 hr
        rw [hsw_inv, map_mul, map_mul] at h1
        have hu := hnd.2.1 (swap02Mv3 q) ⟨swap02Mv3 r, h1⟩
        simpa [hsw_inv] using hu.map swap02Mv3.toRingHom
      · have hstep : ∀ i j : Fin 3,
            F ∣ (ω.comp i * MvPolynomial.pderiv j F - ω.comp j * MvPolynomial.pderiv i F) →
            swap02Mv3 F ∣ (ω'.comp (Equiv.swap 0 2 i) * MvPolynomial.pderiv (Equiv.swap 0 2 j) (swap02Mv3 F) -
              ω'.comp (Equiv.swap 0 2 j) * MvPolynomial.pderiv (Equiv.swap 0 2 i) (swap02Mv3 F)) := by
          intro i j ⟨q, hq⟩
          refine ⟨swap02Mv3 q, ?_⟩
          have h1 := congr_arg swap02Mv3 hq
          rw [map_sub, map_mul, map_mul, map_mul, ← swap02Mv3_pderiv, ← swap02Mv3_pderiv,
            ← hω'_comp, ← hω'_comp] at h1
          exact h1
        refine ⟨?_, ?_, ?_⟩
        · have h1 := hstep 1 0 (by
            rcases hnd.2.2.1.2.2 with ⟨q, hq⟩
            exact ⟨-q, by simp only [HomogOneForm.comp]; linear_combination -hq⟩)
          simp only [HomogOneForm.comp, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
            Equiv.swap_apply_left] at h1
          exact h1
        · have h1 := hstep 0 2 (by
            rcases hnd.2.2.1.2.1 with ⟨q, hq⟩
            exact ⟨-q, by simp only [HomogOneForm.comp]; linear_combination -hq⟩)
          simp only [HomogOneForm.comp, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
          exact h1
        · have h1 := hstep 2 1 (by
            rcases hnd.2.2.1.1 with ⟨q, hq⟩
            exact ⟨-q, by simp only [HomogOneForm.comp]; linear_combination -hq⟩)
          simp only [HomogOneForm.comp, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
            Equiv.swap_apply_right] at h1
          exact h1
      · intro p' hFp' hsing'
        let p : Fin 3 → ℂ := fun i ↦ p' (Equiv.swap (0 : Fin 3) 2 i)
        have hFp : MvPolynomial.eval p F = 0 := by rwa [← eval_swap02Mv3 p' F]
        have hp_ne : p ≠ 0 := fun h0 ↦ hsing'.1 (funext fun i ↦ by
          have := congr_fun h0 (Equiv.swap (0 : Fin 3) 2 i)
          simpa [p] using this)
        have hsing : ω.IsSingularAt p :=
          ⟨hp_ne, by rw [← eval_swap02Mv3 p']; exact hsing'.2.2.2,
            by rw [← eval_swap02Mv3 p']; exact hsing'.2.2.1,
            by rw [← eval_swap02Mv3 p']; exact hsing'.2.1⟩
        obtain ⟨M, hMdet, hMcol, hMnd⟩ := hnd.2.2.2 p hFp hsing
        obtain ⟨M', hM'_def⟩ : ∃ M' : Matrix (Fin 3) (Fin 3) ℂ, M' = P₀₂ * M := ⟨P₀₂ * M, rfl⟩
        have hM'det : IsUnit M'.det := by
          rw [hM'_def, Matrix.det_mul]; exact (isUnit_iff_ne_zero.mpr hP_det).mul hMdet
        have hM'_row0 : ∀ k : Fin 3, M' 0 k = M 2 k := fun k ↦ by
          rw [hM'_def, Matrix.mul_apply, Fin.sum_univ_three]; simp [P₀₂]
        have hM'_row1 : ∀ k : Fin 3, M' 1 k = M 1 k := fun k ↦ by
          rw [hM'_def, Matrix.mul_apply, Fin.sum_univ_three]; simp [P₀₂]
        have hM'_row2 : ∀ k : Fin 3, M' 2 k = M 0 k := fun k ↦ by
          rw [hM'_def, Matrix.mul_apply, Fin.sum_univ_three]; simp [P₀₂]
        have hM'col : ∀ i : Fin 3, M' i 2 = p' i := fun i ↦ by
          match i with
          | 0 => rw [hM'_row0, hMcol]; simp [p]
          | 1 => rw [hM'_row1, hMcol]; simp [p, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]
          | 2 => rw [hM'_row2, hMcol]; simp [p]
        have hchart := chartAB_swap02 ω ω' rfl rfl rfl M M' hM'_row0 hM'_row1 hM'_row2
        exact ⟨M', hM'det, hM'col, by rw [hchart.1, hchart.2]; exact hMnd⟩
    obtain ⟨lam, hlam⟩ := constant_residue_of_nonDicritical_not_dvd_X2 ω'
      (isHomogeneous_swap02Mv3 hF_hom) hnd' hG'_irr (isHomogeneous_swap02Mv3 hG_hom) hdG
      (isHomogeneous_swap02Mv3 hH_hom) (by rw [hprod, map_mul]) hndX2'
    refine ⟨lam, fun s ↦ ?_⟩
    rcases hlam (Equiv.swap (0 : Fin 3) 2 s) with ⟨q, hq⟩
    refine ⟨swap02Mv3 q, ?_⟩
    have h1 := congr_arg swap02Mv3 hq
    rw [hω'_comp, swap02Mv3_pderiv, map_sub, map_mul, map_mul, map_mul,
      show swap02Mv3 (MvPolynomial.C lam) = MvPolynomial.C lam by simp [swap02Mv3],
      hsw_inv, hsw_inv, hsw_inv, hsw_inv] at h1
    exact h1
  · exact constant_residue_of_nonDicritical_not_dvd_X2 ω hF_hom hnd hG_irr hG_hom hdG
      hH_hom hprod hX2

/-- **Theorem 1.1 (Logarithmic Rigidity, Full Unconditional Proof — Zero Custom Axioms)**:
Let `ω` be a saturated degree-`m` (`m ≥ 1`) holomorphic foliation on `ℂℙ²` with a reduced
non-dicritical invariant curve `F = ∏_{i : Fin k} F_i` of degree `m + 2`, where each `F_i` is
irreducible homogeneous of degree `d_i > 0`. Then:
1. `ω` is logarithmic with respect to `(F_i, d_i)` (with constant nonzero residues summing to `0`),
2. `3 ≤ k`. -/
theorem theorem_1_1_logarithmic_rigidity_full {m : ℕ} (hm : 1 ≤ m)
    (ω : HomogOneForm m) (hsat : ω.IsSaturated)
    (F : MvPolynomial (Fin 3) ℂ) (hF_hom : F.IsHomogeneous (m + 2))
    (hnd : ω.IsNonDicriticalCurve F)
    (k : ℕ) (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_prod : F = ∏ i : Fin k, F_i i) :
    ω.IsLogarithmic k F_i d_i ∧ 3 ≤ k := by
  have hF_ne : F ≠ 0 := by
    rw [h_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (h_irred i).ne_zero
  have hex_lam : ∀ i : Fin k, ∃ lam : ℂ, ∀ s : Fin 3,
      F_i i ∣ (ω.comp s - MvPolynomial.C lam * (∏ j ∈ Finset.univ.erase i, F_i j) *
        MvPolynomial.pderiv s (F_i i)) := by
    intro i
    have hH_hom : (∏ j ∈ Finset.univ.erase i, F_i j).IsHomogeneous
        (∑ j ∈ Finset.univ.erase i, d_i j) := by
      have hgen : ∀ s : Finset (Fin k),
          (∏ j ∈ s, F_i j).IsHomogeneous (∑ j ∈ s, d_i j) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 3) ℂ
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons]
          exact (h_hom a).mul ih
      exact hgen _
    have hsplit : F = F_i i * ∏ j ∈ Finset.univ.erase i, F_i j := by
      rw [h_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact constant_residue_of_nonDicritical ω hF_hom hnd (h_irred i) (h_hom i) (h_deg_pos i)
      hH_hom hsplit
  choose lam hlam using hex_lam
  have hlog : ω.IsLogarithmic k F_i d_i :=
    isLogarithmic_of_constant_residues ω hsat F hF_hom hF_ne hnd.2.1 k F_i d_i
      h_irred h_hom h_deg_pos h_prod lam hlam
  exact ⟨hlog, theorem_1_1_part2_ge_three hm ω hsat F hF_hom hnd k F_i d_i
    h_irred h_hom h_deg_pos h_prod hlog⟩

end LogarithmicRigidity
