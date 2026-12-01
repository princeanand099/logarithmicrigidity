/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import LogarithmicRigidity.SyzygyKoszul
import LogarithmicRigidity.Section5Completeness
import LogarithmicRigidity.FormalBlowupCore
import LogarithmicRigidity.ProjectiveBezout

/-!
# Section 5(1): Complete Unconditional Proof of Theorem 1.3(1)

Proves `theorem_1_3_part1_full` with **zero custom axioms** on top of Mathlib `v4.35.0`:
no saturated degree-`m` foliation (`m ≥ 1`) on `ℂℙ²` admits a smooth irreducible
non-dicritical invariant algebraic curve of degree `m + 1` (and for `m = 1`, no
irreducible conic).

Proof architecture:
1. Smoothness (`m = 1` via `irreducible_conic_isSmooth`; `m ≥ 2` by hypothesis) gives
   `IsRegularSeq3 F_X F_Y F_Z` via `isSmoothProjectiveCurve_isRegularSeq3`.
2. Euler kernel surjectivity (`prop_5_1_euler_kernel_surj`), syzygy correspondence
   (`prop_5_1_syzygy_correspondence`), and Koszul rigidity (`theorem_1_3_part1_koszul_rigidity`)
   force `ω = L dF - (m + 1) F dL` for a nonzero linear form `L`.
3. Projective Bézout (`exists_common_projective_root`) yields `p ∈ {L = 0} ∩ {F = 0} ⊆ Sing(ω)`.
4. In any local affine chart `M ∈ GL₃(ℂ)` centered at `p`, the formal curves
   `g_t = f + t ℓ^{m+1}` (`t ∈ ℂ`) form an infinite family of distinct irreducible formal
   separatrices through `p`, contradicting `ω.IsNonDicriticalAt p`.
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-- Any `g ∈ ℂ[[x, y]]` with `g(0, 0) = 0` and a nonzero linear coefficient is irreducible. -/
private lemma irreducible_of_linear_term (g : MvPowerSeries (Fin 2) ℂ)
    (hg0 : constantCoeff g = 0)
    (hlin : coeff (Finsupp.single 0 1) g ≠ 0 ∨ coeff (Finsupp.single 1 1) g ≠ 0) :
    Irreducible g := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
    rw [hg0] at h0
    exact zero_ne_one (isUnit_zero_iff.mp h0)
  · intro u v huv
    have hc0 : constantCoeff u * constantCoeff v = 0 := by
      rw [← map_mul, ← huv, hg0]
    have hcoeff1 : ∀ j : Fin 2, coeff (Finsupp.single j 1) (u * v) =
        constantCoeff u * coeff (Finsupp.single j 1) v +
        coeff (Finsupp.single j 1) u * constantCoeff v := by
      intro j
      rw [coeff_mul]
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single j 1 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f j) h; simp at this
      have ha : Finset.HasAntidiagonal.antidiagonal (Finsupp.single j 1) =
          {(0, Finsupp.single j 1), (Finsupp.single j 1, 0)} := by
        ext ⟨a, b⟩
        simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hab
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hab
          have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hab
          fin_cases j
          · simp at h0 h1
            have ha0 : a 0 = 0 ∨ a 0 = 1 := by omega
            rcases ha0 with h | h
            · left; constructor <;> ext i <;> fin_cases i <;> simp <;> omega
            · right; constructor <;> ext i <;> fin_cases i <;> simp <;> omega
          · simp at h0 h1
            have ha1 : a 1 = 0 ∨ a 1 = 1 := by omega
            rcases ha1 with h | h
            · left; constructor <;> ext i <;> fin_cases i <;> simp <;> omega
            · right; constructor <;> ext i <;> fin_cases i <;> simp <;> omega
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      rw [ha, Finset.sum_pair (by simp [hne])]
      simp only [coeff_zero_eq_constantCoeff]
    rcases mul_eq_zero.mp hc0 with hu0 | hv0
    · right
      have hv_ne : constantCoeff v ≠ 0 := by
        intro hv0
        rcases hlin with h0 | h1
        · rw [huv, hcoeff1 0, hu0, hv0] at h0; simp at h0
        · rw [huv, hcoeff1 1, hu0, hv0] at h1; simp at h1
      exact (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hv_ne)
    · left
      have hu_ne : constantCoeff u ≠ 0 := by
        intro hu0
        rcases hlin with h0 | h1
        · rw [huv, hcoeff1 0, hu0, hv0] at h0; simp at h0
        · rw [huv, hcoeff1 1, hu0, hv0] at h1; simp at h1
      exact (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hu_ne)

/-- Chain rule for `pderiv j` of `aeval (chartLinearSubst M) P`. -/
private lemma pderiv_chartLinearSubst (M : Matrix (Fin 3) (Fin 3) ℂ)
    (P : MvPolynomial (Fin 3) ℂ) (j : Fin 2) :
    MvPolynomial.pderiv j (MvPolynomial.aeval (chartLinearSubst M) P) =
      MvPolynomial.C (M 0 j.castSucc) * MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 0 P) +
      MvPolynomial.C (M 1 j.castSucc) * MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 1 P) +
      MvPolynomial.C (M 2 j.castSucc) * MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]; ring
  | mul_X a k ha =>
    simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, ha]
    have hpd : MvPolynomial.pderiv j (chartLinearSubst M k) = MvPolynomial.C (M k j.castSucc) := by
      unfold chartLinearSubst
      simp only [map_add, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C,
        add_zero]
      fin_cases j <;> simp
    rw [MvPolynomial.aeval_X, hpd]
    fin_cases k <;> simp <;> ring

set_option maxHeartbeats 800000 in
-- Combined Koszul syzygy, projective chart, and infinite separatrix proof.
/-- **Theorem 1.3(1) (Complete Unconditional Proof)**: For every `m ≥ 1`, no saturated
degree-`m` foliation on `ℂℙ²` admits a smooth irreducible non-dicritical invariant
algebraic curve of degree `m + 1` (and for `m = 1`, no irreducible conic). -/
theorem theorem_1_3_part1_full {m : ℕ} (hm : 1 ≤ m)
    (ω : HomogOneForm m) (hsat : ω.IsSaturated)
    (F : MvPolynomial (Fin 3) ℂ) (hF_hom : F.IsHomogeneous (m + 1)) (hF_irr : Irreducible F)
    (hsm_or : m = 1 ∨ IsSmoothProjectiveCurve F) :
    ¬ ω.IsNonDicriticalCurve F := by
  intro hnd
  have hsm : IsSmoothProjectiveCurve F := by
    rcases hsm_or with rfl | h
    · exact irreducible_conic_isSmooth hF_hom hF_irr
    · exact h
  have hreg : IsRegularSeq3 (MvPolynomial.pderiv 0 F) (MvPolynomial.pderiv 1 F)
      (MvPolynomial.pderiv 2 F) :=
    isSmoothProjectiveCurve_isRegularSeq3 (by omega : 2 ≤ m + 1) hF_hom hsm
  -- Step 1: Extract homogeneous degree-`m` Jacobian syzygy `(P₁, P₂, P₃)` inducing `ω`.
  obtain ⟨V₁, V₂, V₃, hVform⟩ := prop_5_1_euler_kernel_surj ω.A ω.B ω.C ω.euler
  have hsyz_corr := prop_5_1_syzygy_correspondence F (m + 1) (by omega) hF_hom hF_irr.ne_zero
  have hV_id := hsyz_corr.1 V₁ V₂ V₃
  have hA_eq : ω.A = (formOfSyzygy V₁ V₂ V₃).1 := (congr_arg Prod.fst hVform).symm
  have hB_eq : ω.B = (formOfSyzygy V₁ V₂ V₃).2.1 := (congr_arg (fun t ↦ t.2.1) hVform).symm
  have hC_eq : ω.C = (formOfSyzygy V₁ V₂ V₃).2.2 := (congr_arg (fun t ↦ t.2.2) hVform).symm
  set S := V₁ * MvPolynomial.pderiv 0 F + V₂ * MvPolynomial.pderiv 1 F + V₃ * MvPolynomial.pderiv 2 F
  have hF_dvd_X2S : F ∣ MvPolynomial.X 2 * S := by
    rcases hnd.2.2.1.2.2 with ⟨q, hq⟩
    refine ⟨q + ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * V₃, ?_⟩
    have h1 := hV_id.2.1
    rw [← hA_eq, ← hB_eq] at h1
    linear_combination -h1 + hq
  have hF_not_dvd_X2 : ¬ F ∣ MvPolynomial.X 2 := by
    rintro ⟨q, hq⟩
    have hq_hom : ∃ k, q.IsHomogeneous k :=
      isHomogeneous_of_dvd_homogeneous (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
        (MvPolynomial.X_ne_zero 2) ⟨F, by rw [mul_comm]; exact hq⟩
    rcases hq_hom with ⟨k, hqk⟩
    have hmul_hom : (F * q).IsHomogeneous (m + 1 + k) := hF_hom.mul hqk
    have heq_deg : m + 1 + k = 1 := by
      have he0 : (Finsupp.single (2 : Fin 3) 1) ∈ (F * q).support := by
        rw [← hq]; simp [MvPolynomial.X]
      have hw := hmul_hom (MvPolynomial.mem_support_iff.mp he0)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw.symm
    omega
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr
  have hF_dvd_S : F ∣ S := (hF_prime.dvd_or_dvd hF_dvd_X2S).resolve_left hF_not_dvd_X2
  rcases hF_dvd_S with ⟨K, hK⟩
  dsimp only [S] at hK
  obtain ⟨P₁, P₂, P₃, hPsyz, hPform⟩ := hsyz_corr.2.2 V₁ V₂ V₃ K (hK.trans (mul_comm F K))
  have hPform' : formOfSyzygy P₁ P₂ P₃ = (ω.A, ω.B, ω.C) := hPform.trans hVform
  -- Take degree-`m` homogeneous components `P₁', P₂', P₃'`
  let P₁' := MvPolynomial.homogeneousComponent m P₁
  let P₂' := MvPolynomial.homogeneousComponent m P₂
  let P₃' := MvPolynomial.homogeneousComponent m P₃
  have hP₁'_hom : P₁'.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m P₁
  have hP₂'_hom : P₂'.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m P₂
  have hP₃'_hom : P₃'.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m P₃
  have hpd_hom : ∀ i : Fin 3, (MvPolynomial.pderiv i F).IsHomogeneous m := fun i e he ↦ by
    rw [MvPolynomial.coeff_pderiv] at he
    have hne : F.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have hw := hF_hom hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hw ⊢
    simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw ⊢
    fin_cases i <;> simp at hw ⊢ <;> omega
  have hhc_mul_hom : ∀ (k d : ℕ) (P H : MvPolynomial (Fin 3) ℂ), H.IsHomogeneous d →
      MvPolynomial.homogeneousComponent (k + d) (P * H) =
        MvPolynomial.homogeneousComponent k P * H := by
    intro k d P H hH
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hH0 : H.coeff x.2 = 0
      · simp [hH0]
      · have hx2 : Finsupp.degree x.2 = d := by
          rw [Finsupp.degree_eq_weight_one]; exact hH hH0
        have hx1 : Finsupp.degree x.1 = k := by
          have hsum : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree e := by
            rw [← map_add, hx]
          omega
        simp [hx1]
    · symm
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hx1
      · by_cases hH0 : H.coeff x.2 = 0
        · simp [hH0]
        · exfalso
          have hx2 : Finsupp.degree x.2 = d := by
            rw [Finsupp.degree_eq_weight_one]; exact hH hH0
          have hsum : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree e := by
            rw [← map_add, hx]
          exact he (by omega)
      · rw [zero_mul]
  have hP'_syz : IsJacobianSyzygy F P₁' P₂' P₃' := by
    unfold IsJacobianSyzygy at hPsyz ⊢
    have h := congr_arg (MvPolynomial.homogeneousComponent (m + m)) hPsyz
    simp only [map_add, map_zero, hhc_mul_hom m m _ _ (hpd_hom 0),
      hhc_mul_hom m m _ _ (hpd_hom 1), hhc_mul_hom m m _ _ (hpd_hom 2)] at h
    exact h
  have hhc_self : ∀ {k : ℕ} {P : MvPolynomial (Fin 3) ℂ}, P.IsHomogeneous k →
      MvPolynomial.homogeneousComponent k P = P := by
    intro k P hP
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with he
    · rfl
    · by_contra hne
      exact he (by rw [Finsupp.degree_eq_weight_one]; exact hP (Ne.symm hne))
  have hP'_form : formOfSyzygy P₁' P₂' P₃' = (ω.A, ω.B, ω.C) := by
    unfold formOfSyzygy at hPform' ⊢
    have h1 := congr_arg (MvPolynomial.homogeneousComponent (m + 1) ∘ Prod.fst) hPform'
    have h2 := congr_arg (MvPolynomial.homogeneousComponent (m + 1) ∘ fun t ↦ t.2.1) hPform'
    have h3 := congr_arg (MvPolynomial.homogeneousComponent (m + 1) ∘ fun t ↦ t.2.2) hPform'
    simp only [Function.comp_apply, map_sub,
      hhc_mul_hom m 1 _ _ (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)),
      hhc_mul_hom m 1 _ _ (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)),
      hhc_mul_hom m 1 _ _ (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)),
      hhc_self ω.homA, hhc_self ω.homB, hhc_self ω.homC] at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  -- Step 2: Apply `theorem_1_3_part1_koszul_rigidity` to get `ω = L dF - (m + 1) F dL`.
  obtain ⟨c₀, c₁, c₂, _, _, _, hkos⟩ :=
    theorem_1_3_part1_koszul_rigidity F (m + 1) (by omega) hF_hom hreg P₁' P₂' P₃'
      (by simpa using hP₁'_hom) (by simpa using hP₂'_hom) (by simpa using hP₃'_hom) hP'_syz
  rw [hP'_form] at hkos
  let L : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C c₀ * MvPolynomial.X 0 +
    MvPolynomial.C c₁ * MvPolynomial.X 1 +
    MvPolynomial.C c₂ * MvPolynomial.X 2
  have hωA : ω.A = L * MvPolynomial.pderiv 0 F - ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * F * MvPolynomial.C c₀ :=
    congr_arg Prod.fst hkos
  have hωB : ω.B = L * MvPolynomial.pderiv 1 F - ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * F * MvPolynomial.C c₁ :=
    congr_arg (fun t ↦ t.2.1) hkos
  have hωC : ω.C = L * MvPolynomial.pderiv 2 F - ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * F * MvPolynomial.C c₂ :=
    congr_arg (fun t ↦ t.2.2) hkos
  have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra h0; push Not at h0
    have hL0 : L = 0 := by simp [L, h0.1, h0.2.1, h0.2.2]
    have hA0 : ω.A = 0 := by simp [hωA, hL0, h0.1]
    have hB0 : ω.B = 0 := by simp [hωB, hL0, h0.2.1]
    have hC0 : ω.C = 0 := by simp [hωC, hL0, h0.2.2]
    have hu : IsUnit (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) :=
      hsat (MvPolynomial.X 0) (by rw [hA0]; exact dvd_zero _)
        (by rw [hB0]; exact dvd_zero _) (by rw [hC0]; exact dvd_zero _)
    have h0' := hu.map (MvPolynomial.eval (0 : Fin 3 → ℂ))
    simp at h0'
  have hL_ne : L ≠ 0 := by
    intro h0
    rcases hc_ne with h | h | h
    · have := congr_arg (MvPolynomial.eval ![1, 0, 0]) h0; simp [L] at this; exact h this
    · have := congr_arg (MvPolynomial.eval ![0, 1, 0]) h0; simp [L] at this; exact h this
    · have := congr_arg (MvPolynomial.eval ![0, 0, 1]) h0; simp [L] at this; exact h this
  have hL_hom : L.IsHomogeneous 1 :=
    (((MvPolynomial.isHomogeneous_C _ c₀).mul (MvPolynomial.isHomogeneous_X _ (0 : Fin 3))).add
      ((MvPolynomial.isHomogeneous_C _ c₁).mul (MvPolynomial.isHomogeneous_X _ (1 : Fin 3)))).add
      ((MvPolynomial.isHomogeneous_C _ c₂).mul (MvPolynomial.isHomogeneous_X _ (2 : Fin 3)))
  -- Step 3: Pick `p ∈ {L = 0} ∩ {F = 0}` via Projective Bézout.
  obtain ⟨p, hp0, hLp, hFp⟩ :=
    exists_common_projective_root le_rfl (by omega : 1 ≤ m + 1) hL_hom hF_hom hL_ne hF_irr.ne_zero
  have hsing_p : ω.IsSingularAt p := by
    refine ⟨hp0, ?_, ?_, ?_⟩
    · rw [hωA]; simp [map_sub, map_mul, hLp, hFp]
    · rw [hωB]; simp [map_sub, map_mul, hLp, hFp]
    · rw [hωC]; simp [map_sub, map_mul, hLp, hFp]
  -- Step 4: Obtain local chart `M ∈ GL₃(ℂ)` centered at `p` where `ω` is non-dicritical.
  obtain ⟨M, hMdet, hMcol, hMnd⟩ := hnd.2.2.2 p hFp hsing_p
  let fPoly : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) F
  let lPoly : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) L
  let f : MvPowerSeries (Fin 2) ℂ := mvPolyToPowerSeries fPoly
  let ℓ : MvPowerSeries (Fin 2) ℂ := mvPolyToPowerSeries lPoly
  have hsubst0 : (fun i ↦ MvPolynomial.eval (0 : Fin 2 → ℂ) (chartLinearSubst M i)) = p := by
    funext i; simp [chartLinearSubst, hMcol i]
  have hf0 : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    change fPoly.coeff 0 = 0
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    dsimp only [fPoly]; rw [mvEval_aeval_eq]
    rw [hsubst0]; exact hFp
  have hℓ0 : constantCoeff ℓ = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    change lPoly.coeff 0 = 0
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    dsimp only [lPoly]; rw [mvEval_aeval_eq]
    rw [hsubst0]; exact hLp
  -- `ω.chartA M` and `ω.chartB M` equal `ℓ ∂_i f - (m + 1) f ∂_i ℓ`.
  have hchartA : ω.chartA M = ℓ * psDeriv 0 f - C ((m + 1 : ℕ) : ℂ) * f * psDeriv 0 ℓ := by
    rw [psDeriv_mvPolyToPowerSeries, psDeriv_mvPolyToPowerSeries]
    have hpoly : MvPolynomial.C (M 0 0) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
        MvPolynomial.C (M 1 0) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
        MvPolynomial.C (M 2 0) * MvPolynomial.aeval (chartLinearSubst M) ω.C =
        lPoly * MvPolynomial.pderiv 0 fPoly -
          MvPolynomial.C ((m + 1 : ℕ) : ℂ) * fPoly * MvPolynomial.pderiv 0 lPoly := by
      have hpdF := pderiv_chartLinearSubst M F 0
      have hpdL := pderiv_chartLinearSubst M L 0
      have hL0 : MvPolynomial.pderiv 0 L = MvPolynomial.C c₀ := by simp [L]
      have hL1 : MvPolynomial.pderiv 1 L = MvPolynomial.C c₁ := by simp [L]
      have hL2 : MvPolynomial.pderiv 2 L = MvPolynomial.C c₂ := by simp [L]
      rw [hL0, hL1, hL2] at hpdL
      rw [hωA, hωB, hωC]
      simp only [map_sub, map_mul, map_natCast, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (M 0 0) * (lPoly * _ - ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₀) +
        MvPolynomial.C (M 1 0) * (lPoly * _ - ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₁) +
        MvPolynomial.C (M 2 0) * (lPoly * _ - ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₂) = _
      have hcast : ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C ((m + 1 : ℕ) : ℂ) := by simp
      rw [hcast, hpdF, hpdL]
      simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        show (0 : Fin 2).castSucc = 0 from rfl]
      ring
    unfold HomogOneForm.chartA
    rw [hpoly]
    change mvPolyToPSAlgHom (lPoly * MvPolynomial.pderiv 0 fPoly -
      MvPolynomial.C ((m + 1 : ℕ) : ℂ) * fPoly * MvPolynomial.pderiv 0 lPoly) = _
    simp only [map_sub, map_mul]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
  have hchartB : ω.chartB M = ℓ * psDeriv 1 f - C ((m + 1 : ℕ) : ℂ) * f * psDeriv 1 ℓ := by
    rw [psDeriv_mvPolyToPowerSeries, psDeriv_mvPolyToPowerSeries]
    have hpoly : MvPolynomial.C (M 0 1) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
        MvPolynomial.C (M 1 1) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
        MvPolynomial.C (M 2 1) * MvPolynomial.aeval (chartLinearSubst M) ω.C =
        lPoly * MvPolynomial.pderiv 1 fPoly -
          MvPolynomial.C ((m + 1 : ℕ) : ℂ) * fPoly * MvPolynomial.pderiv 1 lPoly := by
      have hpdF := pderiv_chartLinearSubst M F 1
      have hpdL := pderiv_chartLinearSubst M L 1
      have hL0 : MvPolynomial.pderiv 0 L = MvPolynomial.C c₀ := by simp [L]
      have hL1 : MvPolynomial.pderiv 1 L = MvPolynomial.C c₁ := by simp [L]
      have hL2 : MvPolynomial.pderiv 2 L = MvPolynomial.C c₂ := by simp [L]
      rw [hL0, hL1, hL2] at hpdL
      rw [hωA, hωB, hωC]
      simp only [map_sub, map_mul, map_natCast, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (M 0 1) * (lPoly * _ - ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₀) +
        MvPolynomial.C (M 1 1) * (lPoly * _ - ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₁) +
        MvPolynomial.C (M 2 1) * (lPoly * _ - ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₂) = _
      have hcast : ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C ((m + 1 : ℕ) : ℂ) := by simp
      rw [hcast, hpdF, hpdL]
      simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        show (1 : Fin 2).castSucc = 1 from rfl]
      ring
    unfold HomogOneForm.chartB
    rw [hpoly]
    change mvPolyToPSAlgHom (lPoly * MvPolynomial.pderiv 1 fPoly -
      MvPolynomial.C ((m + 1 : ℕ) : ℂ) * fPoly * MvPolynomial.pderiv 1 lPoly) = _
    simp only [map_sub, map_mul]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
  -- Smoothness of `F` at `p` gives a nonzero linear term in `f`.
  have hf_lin : coeff (Finsupp.single 0 1) f ≠ 0 ∨ coeff (Finsupp.single 1 1) f ≠ 0 := by
    by_contra h0; push Not at h0
    have hev_pd : ∀ j : Fin 2,
        M 0 j.castSucc * MvPolynomial.eval p (MvPolynomial.pderiv 0 F) +
        M 1 j.castSucc * MvPolynomial.eval p (MvPolynomial.pderiv 1 F) +
        M 2 j.castSucc * MvPolynomial.eval p (MvPolynomial.pderiv 2 F) = 0 := by
      intro j
      have hc : (MvPolynomial.pderiv j fPoly).coeff 0 = 0 := by
        rw [MvPolynomial.coeff_pderiv]
        have h1 : fPoly.coeff (0 + Finsupp.single j 1) = 0 := by
          rw [zero_add]
          fin_cases j
          · exact h0.1
          · exact h0.2
        rw [h1, zero_mul]
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, pderiv_chartLinearSubst M F j] at hc
      simp only [map_add, map_mul, MvPolynomial.eval_C, mvEval_aeval_eq] at hc
      have hsubst0' : (fun i ↦ MvPolynomial.constantCoeff (chartLinearSubst M i)) = p := by
        funext i; rw [← MvPolynomial.eval_zero]; exact congr_fun hsubst0 i
      simpa [hsubst0'] using hc
    have heul : M 0 2 * MvPolynomial.eval p (MvPolynomial.pderiv 0 F) +
        M 1 2 * MvPolynomial.eval p (MvPolynomial.pderiv 1 F) +
        M 2 2 * MvPolynomial.eval p (MvPolynomial.pderiv 2 F) = 0 := by
      have h := congr_arg (MvPolynomial.eval p) (prop_5_1_euler_homogeneous F (m + 1) hF_hom)
      simp only [Fin.sum_univ_three, map_add, map_mul, map_natCast, MvPolynomial.eval_X,
        hFp, mul_zero] at h
      simpa [hMcol 0, hMcol 1, hMcol 2] using h
    let gvec : Fin 3 → ℂ := fun i ↦ MvPolynomial.eval p (MvPolynomial.pderiv i F)
    have hMT : M.transpose.mulVec gvec = 0 := by
      funext j; fin_cases j
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gvec] using hev_pd 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gvec] using hev_pd 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gvec] using heul
    have hg0 : gvec = 0 := by
      have hdetT : IsUnit M.transpose.det := by rw [Matrix.det_transpose]; exact hMdet
      have := congr_arg (M.transpose⁻¹.mulVec) hMT
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M.transpose hdetT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    rcases hsm p hp0 with h | h | h
    · exact h (congr_fun hg0 0)
    · exact h (congr_fun hg0 1)
    · exact h (congr_fun hg0 2)
  -- `ℓ = C α * X 0 + C β * X 1` with `α ≠ 0 ∨ β ≠ 0`.
  set α : ℂ := M 0 0 * c₀ + M 1 0 * c₁ + M 2 0 * c₂
  set β : ℂ := M 0 1 * c₀ + M 1 1 * c₁ + M 2 1 * c₂
  have hℓ_eq : ℓ = C α * X 0 + C β * X 1 := by
    have hlPoly_eq : lPoly = MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 := by
      apply MvPolynomial.funext; intro u
      have hLp' : M 0 2 * c₀ + M 1 2 * c₁ + M 2 2 * c₂ = 0 := by
        simp only [L, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hLp
        simpa [hMcol 0, hMcol 1, hMcol 2, mul_comm] using hLp
      simp only [lPoly, L, chartLinearSubst, map_add, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_X,
        α, β]
      linear_combination hLp'
    change mvPolyToPSAlgHom lPoly = _
    rw [hlPoly_eq]
    have hX0 : mvPolyToPSAlgHom (MvPolynomial.X 0) = X 0 := by
      ext e; change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 0)
      rw [MvPolynomial.coeff_X, coeff_X_eq]
      by_cases h : Finsupp.single (0 : Fin 2) 1 = e
      · subst h; simp
      · simp [h, Ne.symm h]
    have hX1 : mvPolyToPSAlgHom (MvPolynomial.X 1) = X 1 := by
      ext e; change (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 1)
      rw [MvPolynomial.coeff_X, coeff_X_eq]
      by_cases h : Finsupp.single (1 : Fin 2) 1 = e
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [map_add, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, AlgHom.commutes, hX0, hX1]
    rfl
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h0; push Not at h0
    let cvec : Fin 3 → ℂ := ![c₀, c₁, c₂]
    have hLp' : M 0 2 * c₀ + M 1 2 * c₁ + M 2 2 * c₂ = 0 := by
      simp only [L, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hLp
      simpa [hMcol 0, hMcol 1, hMcol 2, mul_comm] using hLp
    have hMT : M.transpose.mulVec cvec = 0 := by
      funext j; fin_cases j
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cvec, α] using h0.1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cvec, β] using h0.2
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cvec] using hLp'
    have hdetT : IsUnit M.transpose.det := by rw [Matrix.det_transpose]; exact hMdet
    have hc0' : cvec = 0 := by
      have := congr_arg (M.transpose⁻¹.mulVec) hMT
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M.transpose hdetT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    rcases hc_ne with h | h | h
    · exact h (congr_fun hc0' 0)
    · exact h (congr_fun hc0' 1)
    · exact h (congr_fun hc0' 2)
  -- Build a linear substitution `Φ : Fin 2 → ℂ[[x, y]]` sending `ℓ ↦ X 0` and `¬ X 0 ∣ subst Φ f`.
  have hΦ_ex : ∃ Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ,
      (∀ j, constantCoeff (Φ j) = 0) ∧
      subst Φ ℓ = X 0 ∧
      ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ subst Φ f) := by
    have hnot_vanish_line : ∃ t : ℂ, MvPolynomial.eval ![-β * t, α * t] fPoly ≠ 0 := by
      by_contra hvan; push Not at hvan
      -- Then `F` vanishes identically on `{L = 0}`, so `L ∣ F`, contradicting `Irreducible F`.
      let v : Fin 3 → ℂ := M.mulVec ![-β, α, 0]
      have hLv : MvPolynomial.eval v L = 0 := by
        simp only [L, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, v,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, α, β]
        ring
      have hF_span : ∀ s t : ℂ, MvPolynomial.eval (s • p + t • v) F = 0 := by
        intro s t
        have hF_s1 : ∀ r : ℂ, MvPolynomial.eval (p + r • v) F = 0 := by
          intro r
          have h1 := hvan r
          dsimp only [fPoly] at h1; rw [mvEval_aeval_eq] at h1
          have harg : (fun i ↦ MvPolynomial.eval ![-β * r, α * r] (chartLinearSubst M i)) =
              p + r • v := by
            funext i
            simp only [chartLinearSubst, v, map_add, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hMcol i]
            ring
          rw [harg] at h1; exact h1
        by_cases hs : s ≠ 0
        · have hsc : s • p + t • v = s • (p + (t / s) • v) := by
            funext i; simp; field_simp [hs]
          rw [hsc, eval_smul_of_isHomogeneous hF_hom, hF_s1 (t / s), mul_zero]
        · push Not at hs; subst hs
          let R : Polynomial ℂ :=
            MvPolynomial.eval₂ Polynomial.C
              (fun i ↦ Polynomial.C (p i) * Polynomial.X + Polynomial.C (t * v i)) F
          have hR_eval : ∀ r : ℂ, R.eval r = MvPolynomial.eval (r • p + t • v) F := by
            intro r; simp only [R]; rw [polyEval_mvEval₂_eq]
            have harg : (fun i ↦ Polynomial.eval r
                (Polynomial.C (p i) * Polynomial.X + Polynomial.C (t * v i))) =
                r • p + t • v := by funext i; simp; ring
            rw [harg]
          have hR0 : R = 0 := by
            by_contra hne
            obtain ⟨r, -, hr⟩ := Set.Infinite.exists_notMem_finite
              (Set.infinite_univ (α := ℂ))
              ((Finset.finite_toSet R.roots.toFinset).union (Set.finite_singleton (0 : ℂ)))
            have hr0 : r ≠ 0 := fun h ↦ hr (Or.inr h)
            have hroot : R.IsRoot r := by
              rw [Polynomial.IsRoot, hR_eval]
              have hsc : r • p + t • v = r • (p + (t / r) • v) := by
                funext i; simp; field_simp [hr0]
              rw [hsc, eval_smul_of_isHomogeneous hF_hom, hF_s1 (t / r), mul_zero]
            exact hr (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)))
          rw [← hR_eval 0, hR0, Polynomial.eval_zero]
      -- Any `w` with `L(w) = 0` is a linear combination of `p` and `v`.
      have hF_on_L : ∀ w : Fin 3 → ℂ, MvPolynomial.eval w L = 0 → MvPolynomial.eval w F = 0 := by
        intro w hLw
        let u := M⁻¹.mulVec w
        have hMu : M.mulVec u = w := by
          simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet]
        have hαβ_u : α * u 0 + β * u 1 = 0 := by
          have hLp' : M 0 2 * c₀ + M 1 2 * c₁ + M 2 2 * c₂ = 0 := by
            simp only [L, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hLp
            simpa [hMcol 0, hMcol 1, hMcol 2, mul_comm] using hLp
          rw [← hMu] at hLw
          simp only [L, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hLw
          dsimp only [α, β]
          linear_combination hLw - u 2 * hLp'
        have hw_comb : ∃ t : ℂ, w = u 2 • p + t • v := by
          rcases hαβ with hα | hβ
          · refine ⟨u 1 / α, ?_⟩
            rw [← hMu]; funext i
            have hu0 : u 0 = -(β * (u 1 / α)) := by field_simp [hα]; linear_combination hαβ_u
            simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, hMcol i, hu0]
            field_simp [hα]; try ring
          · refine ⟨-(u 0 / β), ?_⟩
            rw [← hMu]; funext i
            have hu1 : u 1 = α * (-(u 0 / β)) := by field_simp [hβ]; linear_combination hαβ_u
            simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, hMcol i, hu1]
            field_simp [hβ]; try ring
        rcases hw_comb with ⟨t, ht⟩
        rw [ht]
        exact hF_span (u 2) t
      -- Change coordinates so `L` becomes `X 0`, deduce `L ∣ F`, contradict `Irreducible F`.
      let ML₀ : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of ![![c₀⁻¹, -c₀⁻¹ * c₁, -c₀⁻¹ * c₂], ![0, 1, 0], ![0, 0, 1]]
      let ML₁ : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of ![![0, 1, 0], ![c₁⁻¹, 0, -c₁⁻¹ * c₂], ![0, 0, 1]]
      let ML₂ : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of ![![0, 1, 0], ![0, 0, 1], ![c₂⁻¹, 0, 0]]
      let ML : Matrix (Fin 3) (Fin 3) ℂ :=
        if c₀ ≠ 0 then ML₀ else if c₁ ≠ 0 then ML₁ else ML₂
      have hML_det : IsUnit ML.det := by
        by_cases h0 : c₀ ≠ 0
        · have hML_eq : ML = ML₀ := ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)
          rw [hML_eq, Matrix.det_fin_three]; simp [ML₀, h0]
        · by_cases h1 : c₁ ≠ 0
          · have hML_eq : ML = ML₁ := by
              change (if c₀ ≠ 0 then ML₀ else if c₁ ≠ 0 then ML₁ else ML₂) = ML₁
              rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0),
                ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
            rw [hML_eq, Matrix.det_fin_three]; simp [ML₁, h1]
          · have h2 : c₂ ≠ 0 := (hc_ne.resolve_left h0).resolve_left h1
            have hML_eq : ML = ML₂ := by
              change (if c₀ ≠ 0 then ML₀ else if c₁ ≠ 0 then ML₁ else ML₂) = ML₂
              rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0),
                ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1)]
            rw [hML_eq, Matrix.det_fin_three]; simp [ML₂, h2]
      have hML_L : linAlgHom3 ML L = MvPolynomial.X 0 := by
        apply MvPolynomial.funext; intro w
        rw [eval_linAlgHom3, MvPolynomial.eval_X]
        by_cases h0 : c₀ ≠ 0
        · have hML_eq : ML = ML₀ := ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)
          rw [hML_eq]
          simp only [ML₀, Matrix.of_apply, L, map_add, map_mul, MvPolynomial.eval_C,
            MvPolynomial.eval_X, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp [h0]; try ring
        · by_cases h1 : c₁ ≠ 0
          · have hc0 : c₀ = 0 := not_not.mp h0
            have hML_eq : ML = ML₁ := by
              change (if c₀ ≠ 0 then ML₀ else if c₁ ≠ 0 then ML₁ else ML₂) = ML₁
              rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0),
                ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
            rw [hML_eq]
            simp only [ML₁, Matrix.of_apply, L, hc0, map_add, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            field_simp [h1]; try ring
          · have hc0 : c₀ = 0 := not_not.mp h0
            have hc1 : c₁ = 0 := not_not.mp h1
            have h2 : c₂ ≠ 0 := (hc_ne.resolve_left h0).resolve_left h1
            have hML_eq : ML = ML₂ := by
              change (if c₀ ≠ 0 then ML₀ else if c₁ ≠ 0 then ML₁ else ML₂) = ML₂
              rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0),
                ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1)]
            rw [hML_eq]
            simp only [ML₂, Matrix.of_apply, L, hc0, hc1, map_add, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            field_simp [h2]; try ring
      have hF'_zero : MvPolynomial.aeval (![0, MvPolynomial.X 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) ℂ) (linAlgHom3 ML F) = 0 := by
        apply MvPolynomial.funext; intro yz
        rw [mvEval_aeval_eq, map_zero]
        have harg : (fun i ↦ MvPolynomial.eval yz
            (![0, MvPolynomial.X 0, MvPolynomial.X 1] i : MvPolynomial (Fin 2) ℂ)) =
            ![0, yz 0, yz 1] := by funext i; fin_cases i <;> simp
        rw [harg, eval_linAlgHom3]
        apply hF_on_L
        rw [← eval_linAlgHom3, hML_L]; simp
      have hX0_dvd : MvPolynomial.X 0 ∣ linAlgHom3 ML F := by
        let G := linAlgHom3 ML F
        refine ⟨∑ e ∈ G.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (G.coeff e), ?_⟩
        change G = _
        conv_lhs => rw [G.as_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he0 : 1 ≤ e 0 := by
          by_contra h0; have he0' : e 0 = 0 := by omega
          have hc := congr_arg (fun q : MvPolynomial (Fin 2) ℂ ↦
            q.coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2))) hF'_zero
          rw [MvPolynomial.coeff_zero] at hc
          have hev_c : (MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1] G).coeff
              (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2)) = G.coeff e := by
            conv_lhs => rw [G.as_sum, map_sum]
            rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
            · simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
              rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
                Fin.prod_univ_three]
              simp only [he0', pow_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              rw [← MvPolynomial.monomial_zero', MvPolynomial.X, MvPolynomial.X,
                MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
                MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
              have hadd : (0 : Fin 2 →₀ ℕ) + (e 1 • Finsupp.single 0 1 + e 2 • Finsupp.single 1 1) =
                  Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2) := by
                simp [Finsupp.smul_single]
              simp [hadd]
            · intro e' _ hne
              simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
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
                  simp at h1 h2; ext i; fin_cases i <;> simp [he0', he'0, h1, h2]
                simp [hne']
              · simp [zero_pow he'0]
            · intro hnot; exact absurd he hnot
          have hc' : (MvPolynomial.aeval ![(0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 0, MvPolynomial.X 1] G).coeff
              (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2)) = 0 := hc
          rw [hev_c] at hc'; exact (MvPolynomial.mem_support_iff.mp he) hc'
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [show Finsupp.single (0 : Fin 3) 1 + (e - Finsupp.single 0 1) = e by
          ext i; fin_cases i <;> simp <;> omega]
      rcases hX0_dvd with ⟨Q, hQ⟩
      have hLF : F = L * linAlgHom3 ML⁻¹ Q := by
        have h := congr_arg (linAlgHom3 ML⁻¹) hQ
        rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv ML hML_det,
          linAlgHom3_one, AlgHom.id_apply, map_mul] at h
        have hL_back : linAlgHom3 ML⁻¹ (MvPolynomial.X 0) = L := by
          rw [← hML_L, ← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv ML hML_det,
            linAlgHom3_one, AlgHom.id_apply]
        rw [hL_back] at h; exact h
      rcases hF_irr.isUnit_or_isUnit hLF with huL | huQ
      · have h0 := huL.map (MvPolynomial.eval (0 : Fin 3 → ℂ))
        simp [L] at h0
      · have hQ_hom : (linAlgHom3 ML⁻¹ Q).IsHomogeneous m := by
          obtain ⟨k, hk⟩ := isHomogeneous_of_dvd_homogeneous hF_hom hF_irr.ne_zero
            ⟨L, by rw [mul_comm]; exact hLF⟩
          have hmul : (L * linAlgHom3 ML⁻¹ Q).IsHomogeneous (1 + k) := hL_hom.mul hk
          have heq : 1 + k = m + 1 := by
            obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF_irr.ne_zero
            have h1 := hF_hom (MvPolynomial.mem_support_iff.mp he)
            have h2 := hmul (by rw [← hLF]; exact MvPolynomial.mem_support_iff.mp he)
            rw [h1] at h2; exact h2.symm
          have hk' : k = m := by omega
          rwa [hk'] at hk
        have h0 := huQ.map (MvPolynomial.eval (0 : Fin 3 → ℂ))
        have hz : MvPolynomial.eval (0 : Fin 3 → ℂ) (linAlgHom3 ML⁻¹ Q) = 0 := by
          have hsc := eval_smul_of_isHomogeneous hQ_hom 0 0
          simpa [zero_pow (by omega : m ≠ 0)] using hsc
        rw [hz] at h0; exact zero_ne_one (isUnit_zero_iff.mp h0)
    obtain ⟨t₀, ht₀⟩ := hnot_vanish_line
    have hC_alg : ∀ c : ℂ, algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c = C c := fun _ ↦ rfl
    by_cases hα : α ≠ 0
    · let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
        ![C α⁻¹ * X 0 + C (-β) * X 1, C α * X 1]
      have hΦ0 : ∀ j, constantCoeff (Φ j) = 0 := fun j ↦ by
        fin_cases j <;> simp [Φ, map_add, map_mul, constantCoeff_X]
      have hsubΦ := hasSubst_of_constantCoeff_zero hΦ0
      refine ⟨Φ, hΦ0, ?_, ?_⟩
      · rw [hℓ_eq, ← substAlgHom_apply hsubΦ]
        simp only [map_add, map_mul, ← hC_alg, AlgHom.commutes, substAlgHom_X, Φ,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [hC_alg]
        have h1 : (C α : MvPowerSeries (Fin 2) ℂ) * (C α⁻¹ * X 0 + C (-β) * X 1) + C β * (C α * X 1) =
            C (α * α⁻¹) * X 0 := by
          calc (C α : MvPowerSeries (Fin 2) ℂ) * (C α⁻¹ * X 0 + C (-β) * X 1) + C β * (C α * X 1)
              = (C α * C (-β) + C β * C α) * X 1 + (C α * C α⁻¹) * X 0 := by ring
            _ = C (α * (-β) + β * α) * X 1 + C (α * α⁻¹) * X 0 := by simp only [← map_mul, ← map_add]
            _ = C (α * α⁻¹) * X 0 := by ring_nf; simp
        exact h1.trans (by rw [mul_inv_cancel₀ hα, map_one, one_mul])
      · intro hX0
        let fΦ : MvPolynomial (Fin 2) ℂ :=
          MvPolynomial.aeval ![MvPolynomial.C α⁻¹ * MvPolynomial.X 0 + MvPolynomial.C (-β) * MvPolynomial.X 1,
            MvPolynomial.C α * MvPolynomial.X 1] fPoly
        have hfΦ_eq : subst Φ f = mvPolyToPowerSeries fΦ := by
          rw [subst_mvPolyToPowerSeries Φ hΦ0 fPoly]
          change MvPolynomial.aeval Φ fPoly = mvPolyToPSAlgHom fΦ
          have hcomp : mvPolyToPSAlgHom.comp
              (MvPolynomial.aeval ![MvPolynomial.C α⁻¹ * MvPolynomial.X 0 + MvPolynomial.C (-β) * MvPolynomial.X 1,
                MvPolynomial.C α * MvPolynomial.X 1]) = MvPolynomial.aeval Φ := by
            apply MvPolynomial.algHom_ext; intro i
            have hX0' : mvPolyToPSAlgHom (MvPolynomial.X 0) = X 0 := by
              ext e; change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 0)
              rw [MvPolynomial.coeff_X, coeff_X_eq]
              by_cases h : Finsupp.single (0 : Fin 2) 1 = e
              · subst h; simp
              · simp [h, Ne.symm h]
            have hX1' : mvPolyToPSAlgHom (MvPolynomial.X 1) = X 1 := by
              ext e; change (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 1)
              rw [MvPolynomial.coeff_X, coeff_X_eq]
              by_cases h : Finsupp.single (1 : Fin 2) 1 = e
              · subst h; simp
              · simp [h, Ne.symm h]
            fin_cases i <;>
              simp [Φ, map_add, map_mul, ← MvPolynomial.algebraMap_eq, hC_alg, hX0', hX1']
          exact (congr_arg (fun g : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ ↦ g fPoly) hcomp).symm
        rw [hfΦ_eq] at hX0
        have hev0 : MvPolynomial.eval ![0, t₀] fΦ = 0 := by
          rw [MvPolynomial.eval_eq']
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          by_cases he0 : e 0 = 0
          · have he_eq : e = Finsupp.single 1 (e 1) := by ext i; fin_cases i <;> simp [he0]
            have hc : fΦ.coeff e = 0 := by
              rw [he_eq]; exact (X0_dvd_iff (mvPolyToPowerSeries fΦ)).mp hX0 (e 1)
            rw [hc, zero_mul]
          · rw [Fin.prod_univ_two]; simp [zero_pow he0]
        have hev_eq : MvPolynomial.eval ![0, t₀] fΦ = MvPolynomial.eval ![-β * t₀, α * t₀] fPoly := by
          dsimp only [fΦ]; rw [mvEval_aeval_eq]
          have harg : (fun i ↦ MvPolynomial.eval ![0, t₀]
              (![MvPolynomial.C α⁻¹ * MvPolynomial.X 0 + MvPolynomial.C (-β) * MvPolynomial.X 1,
                MvPolynomial.C α * MvPolynomial.X 1] i)) = ![-β * t₀, α * t₀] := by
            funext i; fin_cases i <;> simp
          rw [harg]
        rw [hev_eq] at hev0
        exact ht₀ hev0
    · have hβ : β ≠ 0 := hαβ.resolve_left hα
      let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
        ![C (-β) * X 1, C β⁻¹ * X 0 + C α * X 1]
      have hΦ0 : ∀ j, constantCoeff (Φ j) = 0 := fun j ↦ by
        fin_cases j <;> simp [Φ, map_add, map_mul, constantCoeff_X]
      have hsubΦ := hasSubst_of_constantCoeff_zero hΦ0
      refine ⟨Φ, hΦ0, ?_, ?_⟩
      · rw [hℓ_eq, ← substAlgHom_apply hsubΦ]
        simp only [map_add, map_mul, ← hC_alg, AlgHom.commutes, substAlgHom_X, Φ,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [hC_alg]
        have h1 : (C α : MvPowerSeries (Fin 2) ℂ) * (C (-β) * X 1) + C β * (C β⁻¹ * X 0 + C α * X 1) =
            C (β * β⁻¹) * X 0 := by
          calc (C α : MvPowerSeries (Fin 2) ℂ) * (C (-β) * X 1) + C β * (C β⁻¹ * X 0 + C α * X 1)
              = (C α * C (-β) + C β * C α) * X 1 + (C β * C β⁻¹) * X 0 := by ring
            _ = C (α * (-β) + β * α) * X 1 + C (β * β⁻¹) * X 0 := by simp only [← map_mul, ← map_add]
            _ = C (β * β⁻¹) * X 0 := by ring_nf; simp
        exact h1.trans (by rw [mul_inv_cancel₀ hβ, map_one, one_mul])
      · intro hX0
        let fΦ : MvPolynomial (Fin 2) ℂ :=
          MvPolynomial.aeval ![MvPolynomial.C (-β) * MvPolynomial.X 1,
            MvPolynomial.C β⁻¹ * MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1] fPoly
        have hfΦ_eq : subst Φ f = mvPolyToPowerSeries fΦ := by
          rw [subst_mvPolyToPowerSeries Φ hΦ0 fPoly]
          change MvPolynomial.aeval Φ fPoly = mvPolyToPSAlgHom fΦ
          have hcomp : mvPolyToPSAlgHom.comp
              (MvPolynomial.aeval ![MvPolynomial.C (-β) * MvPolynomial.X 1,
                MvPolynomial.C β⁻¹ * MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1]) =
              MvPolynomial.aeval Φ := by
            apply MvPolynomial.algHom_ext; intro i
            have hX0' : mvPolyToPSAlgHom (MvPolynomial.X 0) = X 0 := by
              ext e; change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 0)
              rw [MvPolynomial.coeff_X, coeff_X_eq]
              by_cases h : Finsupp.single (0 : Fin 2) 1 = e
              · subst h; simp
              · simp [h, Ne.symm h]
            have hX1' : mvPolyToPSAlgHom (MvPolynomial.X 1) = X 1 := by
              ext e; change (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 1)
              rw [MvPolynomial.coeff_X, coeff_X_eq]
              by_cases h : Finsupp.single (1 : Fin 2) 1 = e
              · subst h; simp
              · simp [h, Ne.symm h]
            fin_cases i <;>
              simp [Φ, map_add, map_mul, ← MvPolynomial.algebraMap_eq, hC_alg, hX0', hX1']
          exact (congr_arg (fun g : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ ↦ g fPoly) hcomp).symm
        rw [hfΦ_eq] at hX0
        have hev0 : MvPolynomial.eval ![0, t₀] fΦ = 0 := by
          rw [MvPolynomial.eval_eq']
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          by_cases he0 : e 0 = 0
          · have he_eq : e = Finsupp.single 1 (e 1) := by ext i; fin_cases i <;> simp [he0]
            have hc : fΦ.coeff e = 0 := by
              rw [he_eq]; exact (X0_dvd_iff (mvPolyToPowerSeries fΦ)).mp hX0 (e 1)
            rw [hc, zero_mul]
          · rw [Fin.prod_univ_two]; simp [zero_pow he0]
        have hev_eq : MvPolynomial.eval ![0, t₀] fΦ = MvPolynomial.eval ![-β * t₀, α * t₀] fPoly := by
          dsimp only [fΦ]; rw [mvEval_aeval_eq]
          have harg : (fun i ↦ MvPolynomial.eval ![0, t₀]
              (![MvPolynomial.C (-β) * MvPolynomial.X 1,
                MvPolynomial.C β⁻¹ * MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1] i)) =
              ![-β * t₀, α * t₀] := by
            funext i; fin_cases i <;> simp
          rw [harg]
        rw [hev_eq] at hev0
        exact ht₀ hev0
  obtain ⟨Φ, hΦ0, hΦℓ, hΦf_notX0⟩ := hΦ_ex
  have hsubΦ := hasSubst_of_constantCoeff_zero hΦ0
  -- Step 5: Exhibit the infinite family `g_t = f + C t * ℓ ^ (m + 1)` (`t ∈ ℂ`).
  let gOf : ℂ → MvPowerSeries (Fin 2) ℂ := fun t ↦ f + C t * ℓ ^ (m + 1)
  have hℓpow_lin : ∀ e, totalDeg e ≤ 1 → coeff e (ℓ ^ (m + 1)) = 0 := by
    intro e he
    have hpow : ℓ ^ (m + 1) = ℓ * (ℓ * ℓ ^ (m - 1)) := by
      rw [show m + 1 = 1 + (1 + (m - 1)) by omega, pow_add, pow_add, pow_one]
    rw [hpow]
    refine coeff_mul_eq_zero_of_totalDeg_lt (k := 1) (m := 1) ?_ ?_ (by omega)
    · intro x hx
      have hx0 : x = 0 := by
        ext i
        have h0 : x 0 = 0 := by dsimp only [totalDeg] at hx; omega
        have h1 : x 1 = 0 := by dsimp only [totalDeg] at hx; omega
        fin_cases i
        · exact h0
        · exact h1
      subst hx0
      rw [coeff_zero_eq_constantCoeff]; exact hℓ0
    · intro y hy
      have hy0 : y = 0 := by
        ext i
        have h0 : y 0 = 0 := by dsimp only [totalDeg] at hy; omega
        have h1 : y 1 = 0 := by dsimp only [totalDeg] at hy; omega
        fin_cases i
        · exact h0
        · exact h1
      subst hy0
      rw [coeff_zero_eq_constantCoeff, map_mul, hℓ0, zero_mul]
  have hmem : ∀ t : ℂ, Ideal.span {gOf t} ∈
      { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
        ∃ g : MvPowerSeries (Fin 2) ℂ,
          Irreducible g ∧
          constantCoeff g = 0 ∧
          g ∣ (ω.chartA M * psDeriv 1 g - ω.chartB M * psDeriv 0 g) ∧
          I = Ideal.span {g} } := by
    intro t
    refine ⟨gOf t, ?_, ?_, ?_, rfl⟩
    · refine irreducible_of_linear_term (gOf t) ?_ ?_
      · simp only [gOf, map_add, map_mul, map_pow, hf0, hℓ0,
          zero_pow (by omega : m + 1 ≠ 0), mul_zero, add_zero]
      · rcases hf_lin with h0 | h1
        · left
          rw [show coeff (Finsupp.single 0 1) (gOf t) = coeff (Finsupp.single 0 1) f + t * coeff (Finsupp.single 0 1) (ℓ ^ (m + 1)) by simp [gOf, coeff_C_mul], hℓpow_lin (Finsupp.single 0 1) (by simp [totalDeg]), mul_zero, add_zero]
          exact h0
        · right
          rw [show coeff (Finsupp.single 1 1) (gOf t) = coeff (Finsupp.single 1 1) f + t * coeff (Finsupp.single 1 1) (ℓ ^ (m + 1)) by simp [gOf, coeff_C_mul], hℓpow_lin (Finsupp.single 1 1) (by simp [totalDeg]), mul_zero, add_zero]
          exact h1
    · simp only [gOf, map_add, map_mul, map_pow, hf0, hℓ0,
        zero_pow (by omega : m + 1 ≠ 0), mul_zero, add_zero]
    · rw [hchartA, hchartB]
      refine ⟨C ((m + 1 : ℕ) : ℂ) * (psDeriv 0 f * psDeriv 1 ℓ - psDeriv 1 f * psDeriv 0 ℓ), ?_⟩
      have hd0 : psDeriv 0 (gOf t) =
          psDeriv 0 f + C t * C ((m + 1 : ℕ) : ℂ) * ℓ ^ m * psDeriv 0 ℓ := by
        simp only [gOf, psDeriv_add, psDeriv_C_mul, psDeriv_pow, Nat.add_sub_cancel]; ring
      have hd1 : psDeriv 1 (gOf t) =
          psDeriv 1 f + C t * C ((m + 1 : ℕ) : ℂ) * ℓ ^ m * psDeriv 1 ℓ := by
        simp only [gOf, psDeriv_add, psDeriv_C_mul, psDeriv_pow, Nat.add_sub_cancel]; ring
      rw [hd0, hd1]
      have hℓpow : ℓ * ℓ ^ m = ℓ ^ (m + 1) := (pow_succ' ℓ m).symm
      dsimp only [gOf]
      linear_combination
        C ((m + 1 : ℕ) : ℂ) * C t * (psDeriv 0 f * psDeriv 1 ℓ - psDeriv 1 f * psDeriv 0 ℓ) * hℓpow
  have hinj : Function.Injective (fun t : ℂ ↦ Ideal.span {gOf t}) := by
    intro t₁ t₂ hEq
    obtain ⟨u, hu⟩ := Ideal.span_singleton_le_span_singleton.mp hEq.symm.le
    -- `gOf t₂ = gOf t₁ * u`, i.e., `f * (u - 1) = (C t₂ - C t₁ * u) * ℓ ^ (m + 1)`.
    have hrel : f * (u - 1) = (C t₂ - C t₁ * u) * ℓ ^ (m + 1) := by
      dsimp only [gOf] at hu
      linear_combination hu.symm
    have hC_alg : ∀ c : ℂ, algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c = C c := fun _ ↦ rfl
    have hsub_rel := congr_arg (substAlgHom (R := ℂ) hsubΦ) hrel
    simp only [map_mul, map_sub, map_pow, map_one] at hsub_rel
    have hCt : ∀ c : ℂ, substAlgHom (R := ℂ) hsubΦ (C c) = C c := fun c ↦ by
      rw [← hC_alg c, AlgHom.commutes, hC_alg c]
    rw [hCt t₂, hCt t₁] at hsub_rel
    simp only [substAlgHom_apply] at hsub_rel
    rw [hΦℓ] at hsub_rel
    have hdvd : X 0 ^ (m + 1) ∣ (subst Φ u - 1) :=
      X0_pow_dvd_mul_of_not_dvd hΦf_notX0
        ⟨C t₂ - C t₁ * subst Φ u, by linear_combination hsub_rel⟩
    rcases hdvd with ⟨q, hq⟩
    have hcc_u : constantCoeff (subst Φ u) = 1 := by
      have h0 := congr_arg constantCoeff hq
      simp only [map_sub, map_one, map_mul, map_pow, constantCoeff_X,
        zero_pow (by omega : m + 1 ≠ 0), zero_mul] at h0
      exact sub_eq_zero.mp h0
    have hfq : subst Φ f * q = C t₂ - C t₁ * subst Φ u := by
      apply X0_pow_mul_cancel (k := m + 1)
      linear_combination hsub_rel - subst Φ f * hq
    have hcc := congr_arg constantCoeff hfq
    simp only [map_mul, map_sub, constantCoeff_C, constantCoeff_subst_zero hΦ0 hf0,
      zero_mul, hcc_u, mul_one] at hcc
    exact (sub_eq_zero.mp hcc.symm).symm
  have hinf : (Set.range (fun t : ℂ ↦ Ideal.span {gOf t})).Infinite :=
    Set.infinite_range_of_injective hinj
  exact hinf (hMnd.subset (Set.range_subset_iff.mpr hmem))

end LogarithmicRigidity
