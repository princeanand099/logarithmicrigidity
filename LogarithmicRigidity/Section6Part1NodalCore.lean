/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section6Part1Core

/-!
# Section 6 (Part 1, Nodal Quartic): Non-Dicriticality of Nodal Quartics

Proves the Koszul/blow-up non-dicriticality obstruction for singular real quartics
(`d = 4`, `m = 3`) in `LogarithmicRigidity.Section6Part1Nodal`.
-/

namespace LogarithmicRigidity

open MvPolynomial

private lemma linAlgHom3_X (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    linAlgHom3 M (MvPolynomial.X i) =
      MvPolynomial.C (M i 0) * MvPolynomial.X 0 +
      MvPolynomial.C (M i 1) * MvPolynomial.X 1 +
      MvPolynomial.C (M i 2) * MvPolynomial.X 2 := by
  simp [linAlgHom3, linSubst3]

private lemma linAlgHom3_isHomogeneous (M : Matrix (Fin 3) (Fin 3) ℂ) {d : ℕ}
    {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) :
    (linAlgHom3 M P).IsHomogeneous d :=
  isHomogeneous_linAlgHom3 M hP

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

/-! ## 4b. Singular Quartic (`d = 4`, `m = 3`) Non-Dicriticality & Orbit Bound -/

/-- Pullback of a homogeneous 1-form `ω : HomogOneForm m` under `M ∈ GL₃(ℂ)`:
`M^* ω` has components `(M^* ω)_j = ∑ i, M i j · (linAlgHom3 M (ω_i))`. -/
noncomputable def pullbackForm {m : ℕ} (M : Matrix (Fin 3) (Fin 3) ℂ) (ω : HomogOneForm m) :
    HomogOneForm m where
  A := MvPolynomial.C (M 0 0) * linAlgHom3 M ω.A +
       MvPolynomial.C (M 1 0) * linAlgHom3 M ω.B +
       MvPolynomial.C (M 2 0) * linAlgHom3 M ω.C
  B := MvPolynomial.C (M 0 1) * linAlgHom3 M ω.A +
       MvPolynomial.C (M 1 1) * linAlgHom3 M ω.B +
       MvPolynomial.C (M 2 1) * linAlgHom3 M ω.C
  C := MvPolynomial.C (M 0 2) * linAlgHom3 M ω.A +
       MvPolynomial.C (M 1 2) * linAlgHom3 M ω.B +
       MvPolynomial.C (M 2 2) * linAlgHom3 M ω.C
  homA := by
    have hA := linAlgHom3_isHomogeneous M ω.homA
    have hB := linAlgHom3_isHomogeneous M ω.homB
    have hC := linAlgHom3_isHomogeneous M ω.homC
    simpa using (((MvPolynomial.isHomogeneous_C _ _).mul hA).add
      ((MvPolynomial.isHomogeneous_C _ _).mul hB)).add
      ((MvPolynomial.isHomogeneous_C _ _).mul hC)
  homB := by
    have hA := linAlgHom3_isHomogeneous M ω.homA
    have hB := linAlgHom3_isHomogeneous M ω.homB
    have hC := linAlgHom3_isHomogeneous M ω.homC
    simpa using (((MvPolynomial.isHomogeneous_C _ _).mul hA).add
      ((MvPolynomial.isHomogeneous_C _ _).mul hB)).add
      ((MvPolynomial.isHomogeneous_C _ _).mul hC)
  homC := by
    have hA := linAlgHom3_isHomogeneous M ω.homA
    have hB := linAlgHom3_isHomogeneous M ω.homB
    have hC := linAlgHom3_isHomogeneous M ω.homC
    simpa using (((MvPolynomial.isHomogeneous_C _ _).mul hA).add
      ((MvPolynomial.isHomogeneous_C _ _).mul hB)).add
      ((MvPolynomial.isHomogeneous_C _ _).mul hC)
  euler := by
    have he := congr_arg (linAlgHom3 M) ω.euler
    simp only [map_add, map_mul, map_zero, linAlgHom3_X] at he
    linear_combination he

private lemma pullbackForm_chartSubst_eq (M N : Matrix (Fin 3) (Fin 3) ℂ) (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.aeval (chartLinearSubst N) (linAlgHom3 M P) =
      MvPolynomial.aeval (chartLinearSubst (M * N)) P := by
  have hcomp : (MvPolynomial.aeval (chartLinearSubst N)).comp (linAlgHom3 M) =
      MvPolynomial.aeval (chartLinearSubst (M * N)) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, linAlgHom3_X, map_add, map_mul,
      MvPolynomial.aeval_C, chartLinearSubst, Matrix.mul_apply, Fin.sum_univ_three,
      MvPolynomial.algebraMap_eq]
    ring
  exact AlgHom.congr_fun hcomp P

private lemma pullbackForm_chartA {m : ℕ} (M N : Matrix (Fin 3) (Fin 3) ℂ) (ω : HomogOneForm m) :
    (pullbackForm M ω).chartA N = ω.chartA (M * N) := by
  unfold HomogOneForm.chartA pullbackForm
  apply congr_arg mvPolyToPowerSeries
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    pullbackForm_chartSubst_eq, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma pullbackForm_chartB {m : ℕ} (M N : Matrix (Fin 3) (Fin 3) ℂ) (ω : HomogOneForm m) :
    (pullbackForm M ω).chartB N = ω.chartB (M * N) := by
  unfold HomogOneForm.chartB pullbackForm
  apply congr_arg mvPolyToPowerSeries
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    pullbackForm_chartSubst_eq, Matrix.mul_apply, Fin.sum_univ_three]
  ring

lemma pullbackForm_isSaturated {m : ℕ} {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsUnit M.det)
    {ω : HomogOneForm m} (hsat : ω.IsSaturated) : (pullbackForm M ω).IsSaturated := by
  intro D hDA hDB hDC
  -- Pull back divisibility by `M⁻¹` to show `linAlgHom3 M⁻¹ D` divides `ω.A, ω.B, ω.C`.
  have hcomb : ∀ i : Fin 3, D ∣ linAlgHom3 M (if i = 0 then ω.A else if i = 1 then ω.B else ω.C) := by
    intro i
    have hmul : M.mulVec (fun j ↦ (M⁻¹) j i) = fun k ↦ if k = i then 1 else 0 := by
      have h := Matrix.mul_nonsing_inv M hM
      funext k
      have hk := congr_fun (congr_fun h k) i
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using hk
    have hlin : MvPolynomial.C (M⁻¹ 0 i) * (pullbackForm M ω).A +
        MvPolynomial.C (M⁻¹ 1 i) * (pullbackForm M ω).B +
        MvPolynomial.C (M⁻¹ 2 i) * (pullbackForm M ω).C =
        linAlgHom3 M (if i = 0 then ω.A else if i = 1 then ω.B else ω.C) := by
      have h0 := congr_fun hmul 0
      have h1 := congr_fun hmul 1
      have h2 := congr_fun hmul 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
      dsimp only [pullbackForm]
      have hC0 : (MvPolynomial.C : ℂ → MvPolynomial (Fin 3) ℂ)
            (M 0 0 * M⁻¹ 0 i + M 0 1 * M⁻¹ 1 i + M 0 2 * M⁻¹ 2 i) =
          MvPolynomial.C (if (0 : Fin 3) = i then (1 : ℂ) else 0) :=
        congr_arg (MvPolynomial.C : ℂ → MvPolynomial (Fin 3) ℂ) h0
      have hC1 : (MvPolynomial.C : ℂ → MvPolynomial (Fin 3) ℂ)
            (M 1 0 * M⁻¹ 0 i + M 1 1 * M⁻¹ 1 i + M 1 2 * M⁻¹ 2 i) =
          MvPolynomial.C (if (1 : Fin 3) = i then (1 : ℂ) else 0) :=
        congr_arg (MvPolynomial.C : ℂ → MvPolynomial (Fin 3) ℂ) h1
      have hC2 : (MvPolynomial.C : ℂ → MvPolynomial (Fin 3) ℂ)
            (M 2 0 * M⁻¹ 0 i + M 2 1 * M⁻¹ 1 i + M 2 2 * M⁻¹ 2 i) =
          MvPolynomial.C (if (2 : Fin 3) = i then (1 : ℂ) else 0) :=
        congr_arg (MvPolynomial.C : ℂ → MvPolynomial (Fin 3) ℂ) h2
      simp only [map_add, map_mul] at hC0 hC1 hC2
      fin_cases i <;> simp at hC0 hC1 hC2 ⊢ <;>
        linear_combination linAlgHom3 M ω.A * hC0 + linAlgHom3 M ω.B * hC1 + linAlgHom3 M ω.C * hC2
    rw [← hlin]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hDA _) (dvd_mul_of_dvd_right hDB _))
      (dvd_mul_of_dvd_right hDC _)
  have hback : ∀ P : MvPolynomial (Fin 3) ℂ, D ∣ linAlgHom3 M P → linAlgHom3 M⁻¹ D ∣ P := by
    rintro P ⟨Q, hQ⟩
    refine ⟨linAlgHom3 M⁻¹ Q, ?_⟩
    have h := congr_arg (linAlgHom3 M⁻¹) hQ
    rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M hM, linAlgHom3_one,
      AlgHom.id_apply, map_mul] at h
    exact h
  have hu : IsUnit (linAlgHom3 M⁻¹ D) :=
    hsat (linAlgHom3 M⁻¹ D) (hback ω.A (by simpa using hcomb 0))
      (hback ω.B (by simpa using hcomb 1)) (hback ω.C (by simpa using hcomb 2))
  have hD_eq : D = linAlgHom3 M (linAlgHom3 M⁻¹ D) := by
    rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.nonsing_inv_mul M hM, linAlgHom3_one,
      AlgHom.id_apply]
  rw [hD_eq]
  exact hu.map (linAlgHom3 M)

lemma pullbackForm_isNonDicriticalCurve {m : ℕ} {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : IsUnit M.det) {ω : HomogOneForm m} {F : MvPolynomial (Fin 3) ℂ}
    (hnd : ω.IsNonDicriticalCurve F) :
    (pullbackForm M ω).IsNonDicriticalCurve (linAlgHom3 M F) := by
  have hF'_ne : linAlgHom3 M F ≠ 0 := by
    intro h0; apply hnd.1
    have h := congr_arg (linAlgHom3 M⁻¹) h0
    rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M hM, linAlgHom3_one,
      AlgHom.id_apply, map_zero] at h
    exact h
  have hF'_sqf : Squarefree (linAlgHom3 M F) := by
    intro d hd
    have hd' : linAlgHom3 M⁻¹ d * linAlgHom3 M⁻¹ d ∣ F := by
      rcases hd with ⟨q, hq⟩
      refine ⟨linAlgHom3 M⁻¹ q, ?_⟩
      have h := congr_arg (linAlgHom3 M⁻¹) hq
      rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M hM, linAlgHom3_one,
        AlgHom.id_apply, map_mul, map_mul] at h
      exact h
    have hu := hnd.2.1 (linAlgHom3 M⁻¹ d) hd'
    have hd_eq : d = linAlgHom3 M (linAlgHom3 M⁻¹ d) := by
      rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.nonsing_inv_mul M hM, linAlgHom3_one,
        AlgHom.id_apply]
    rw [hd_eq]; exact hu.map (linAlgHom3 M)
  -- Invariance: pull back `ω.IsInvariantCurve F` by `M` via the chain rule.
  have hF'_inv : (pullbackForm M ω).IsInvariantCurve (linAlgHom3 M F) := by
    -- Helper: `(pderiv j (linAlgHom3 M F)) = ∑ i, C (M i j) * linAlgHom3 M (pderiv i F)`.
    have hpd_lin : ∀ j : Fin 3, MvPolynomial.pderiv j (linAlgHom3 M F) =
        MvPolynomial.C (M 0 j) * linAlgHom3 M (MvPolynomial.pderiv 0 F) +
        MvPolynomial.C (M 1 j) * linAlgHom3 M (MvPolynomial.pderiv 1 F) +
        MvPolynomial.C (M 2 j) * linAlgHom3 M (MvPolynomial.pderiv 2 F) := by
      intro j
      suffices ∀ G : MvPolynomial (Fin 3) ℂ, MvPolynomial.pderiv j (linAlgHom3 M G) =
          MvPolynomial.C (M 0 j) * linAlgHom3 M (MvPolynomial.pderiv 0 G) +
          MvPolynomial.C (M 1 j) * linAlgHom3 M (MvPolynomial.pderiv 1 G) +
          MvPolynomial.C (M 2 j) * linAlgHom3 M (MvPolynomial.pderiv 2 G) from this F
      intro G
      induction G using MvPolynomial.induction_on with
      | C a => simp [linAlgHom3]
      | add p q ihp ihq => simp only [map_add, ihp, ihq]; ring
      | mul_X p k ih =>
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, ih, linAlgHom3_X,
          MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul, MvPolynomial.pderiv_C_mul]
        fin_cases k <;> fin_cases j <;> simp <;> ring
    rcases hnd.2.2.1.1 with ⟨q₁, hq₁⟩
    rcases hnd.2.2.1.2.1 with ⟨q₂, hq₂⟩
    rcases hnd.2.2.1.2.2 with ⟨q₃, hq₃⟩
    have h1 := congr_arg (linAlgHom3 M) hq₁
    have h2 := congr_arg (linAlgHom3 M) hq₂
    have h3 := congr_arg (linAlgHom3 M) hq₃
    simp only [map_sub, map_mul] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨MvPolynomial.C (M 0 1 * M 1 2 - M 1 1 * M 0 2) * linAlgHom3 M q₃ +
              MvPolynomial.C (M 0 1 * M 2 2 - M 2 1 * M 0 2) * (-linAlgHom3 M q₂) +
              MvPolynomial.C (M 1 1 * M 2 2 - M 2 1 * M 1 2) * linAlgHom3 M q₁, ?_⟩
      dsimp only [pullbackForm]; rw [hpd_lin 1, hpd_lin 2]; simp only [map_sub, map_mul]
      linear_combination
        (MvPolynomial.C (M 0 1) * MvPolynomial.C (M 1 2) - MvPolynomial.C (M 1 1) * MvPolynomial.C (M 0 2)) * h3 +
        (MvPolynomial.C (M 0 1) * MvPolynomial.C (M 2 2) - MvPolynomial.C (M 2 1) * MvPolynomial.C (M 0 2)) * (-h2) +
        (MvPolynomial.C (M 1 1) * MvPolynomial.C (M 2 2) - MvPolynomial.C (M 2 1) * MvPolynomial.C (M 1 2)) * h1
    · refine ⟨MvPolynomial.C (M 0 2 * M 1 0 - M 1 2 * M 0 0) * linAlgHom3 M q₃ +
              MvPolynomial.C (M 0 2 * M 2 0 - M 2 2 * M 0 0) * (-linAlgHom3 M q₂) +
              MvPolynomial.C (M 1 2 * M 2 0 - M 2 2 * M 1 0) * linAlgHom3 M q₁, ?_⟩
      dsimp only [pullbackForm]; rw [hpd_lin 2, hpd_lin 0]; simp only [map_sub, map_mul]
      linear_combination
        (MvPolynomial.C (M 0 2) * MvPolynomial.C (M 1 0) - MvPolynomial.C (M 1 2) * MvPolynomial.C (M 0 0)) * h3 +
        (MvPolynomial.C (M 0 2) * MvPolynomial.C (M 2 0) - MvPolynomial.C (M 2 2) * MvPolynomial.C (M 0 0)) * (-h2) +
        (MvPolynomial.C (M 1 2) * MvPolynomial.C (M 2 0) - MvPolynomial.C (M 2 2) * MvPolynomial.C (M 1 0)) * h1
    · refine ⟨MvPolynomial.C (M 0 0 * M 1 1 - M 1 0 * M 0 1) * linAlgHom3 M q₃ +
              MvPolynomial.C (M 0 0 * M 2 1 - M 2 0 * M 0 1) * (-linAlgHom3 M q₂) +
              MvPolynomial.C (M 1 0 * M 2 1 - M 2 0 * M 1 1) * linAlgHom3 M q₁, ?_⟩
      dsimp only [pullbackForm]; rw [hpd_lin 0, hpd_lin 1]; simp only [map_sub, map_mul]
      linear_combination
        (MvPolynomial.C (M 0 0) * MvPolynomial.C (M 1 1) - MvPolynomial.C (M 1 0) * MvPolynomial.C (M 0 1)) * h3 +
        (MvPolynomial.C (M 0 0) * MvPolynomial.C (M 2 1) - MvPolynomial.C (M 2 0) * MvPolynomial.C (M 0 1)) * (-h2) +
        (MvPolynomial.C (M 1 0) * MvPolynomial.C (M 2 1) - MvPolynomial.C (M 2 0) * MvPolynomial.C (M 1 1)) * h1
  refine ⟨hF'_ne, hF'_sqf, hF'_inv, ?_⟩
  intro q hFq hsing_q
  let p := M.mulVec q
  have hp0 : p ≠ 0 := by
    intro h0; apply hsing_q.1
    have := congr_arg M⁻¹.mulVec h0
    simpa [p, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM] using this
  have hFp : MvPolynomial.eval p F = 0 := by
    rwa [← eval_linAlgHom3]
  have hsing_p : ω.IsSingularAt p := by
    refine ⟨hp0, ?_, ?_, ?_⟩
    · have hA := hsing_q.2.1; have hB := hsing_q.2.2.1; have hC := hsing_q.2.2.2
      dsimp only [pullbackForm] at hA hB hC
      simp only [map_add, map_mul, MvPolynomial.eval_C, eval_linAlgHom3] at hA hB hC
      let v : Fin 3 → ℂ := ![MvPolynomial.eval p ω.A, MvPolynomial.eval p ω.B, MvPolynomial.eval p ω.C]
      have hMT : M.transpose.mulVec v = 0 := by
        funext j; fin_cases j <;>
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, p] using
            (by first | exact hA | exact hB | exact hC)
      have hv0 : v = 0 := by
        have hdetT : IsUnit M.transpose.det := by rw [Matrix.det_transpose]; exact hM
        have := congr_arg M.transpose⁻¹.mulVec hMT
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M.transpose hdetT] using this
      exact congr_fun hv0 0
    · have hA := hsing_q.2.1; have hB := hsing_q.2.2.1; have hC := hsing_q.2.2.2
      dsimp only [pullbackForm] at hA hB hC
      simp only [map_add, map_mul, MvPolynomial.eval_C, eval_linAlgHom3] at hA hB hC
      let v : Fin 3 → ℂ := ![MvPolynomial.eval p ω.A, MvPolynomial.eval p ω.B, MvPolynomial.eval p ω.C]
      have hMT : M.transpose.mulVec v = 0 := by
        funext j; fin_cases j <;>
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, p] using
            (by first | exact hA | exact hB | exact hC)
      have hv0 : v = 0 := by
        have hdetT : IsUnit M.transpose.det := by rw [Matrix.det_transpose]; exact hM
        have := congr_arg M.transpose⁻¹.mulVec hMT
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M.transpose hdetT] using this
      exact congr_fun hv0 1
    · have hA := hsing_q.2.1; have hB := hsing_q.2.2.1; have hC := hsing_q.2.2.2
      dsimp only [pullbackForm] at hA hB hC
      simp only [map_add, map_mul, MvPolynomial.eval_C, eval_linAlgHom3] at hA hB hC
      let v : Fin 3 → ℂ := ![MvPolynomial.eval p ω.A, MvPolynomial.eval p ω.B, MvPolynomial.eval p ω.C]
      have hMT : M.transpose.mulVec v = 0 := by
        funext j; fin_cases j <;>
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, p] using
            (by first | exact hA | exact hB | exact hC)
      have hv0 : v = 0 := by
        have hdetT : IsUnit M.transpose.det := by rw [Matrix.det_transpose]; exact hM
        have := congr_arg M.transpose⁻¹.mulVec hMT
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M.transpose hdetT] using this
      exact congr_fun hv0 2
  obtain ⟨N₀, hN₀_det, hN₀_col, hN₀_nd⟩ := hnd.2.2.2 p hFp hsing_p
  refine ⟨M⁻¹ * N₀, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    have hdet_inv : IsUnit M⁻¹.det := by
      rw [Matrix.det_nonsing_inv]; exact hM.ringInverse
    exact hdet_inv.mul hN₀_det
  · intro i
    have h1 : (M⁻¹ * N₀).mulVec ![0, 0, 1] = q := by
      rw [← Matrix.mulVec_mulVec]
      have hN2 : N₀.mulVec ![0, 0, 1] = p := by
        funext j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN₀_col j]
      rw [hN2]
      simp [p, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun h1 i
  · rw [pullbackForm_chartA, pullbackForm_chartB, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hM, Matrix.one_mul]
    exact hN₀_nd

private lemma irreducible_of_linear_term (g : MvPowerSeries (Fin 2) ℂ)
    (hg0 : MvPowerSeries.constantCoeff g = 0)
    (hglin : MvPowerSeries.coeff (Finsupp.single 0 1) g ≠ 0 ∨
      MvPowerSeries.coeff (Finsupp.single 1 1) g ≠ 0) :
    Irreducible g := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 := isUnit_iff_ne_zero.mp (hu.map MvPowerSeries.constantCoeff)
    exact h1 hg0
  · have hcc : MvPowerSeries.constantCoeff a * MvPowerSeries.constantCoeff b = 0 := by
      rw [← map_mul, ← hab, hg0]
    by_cases ha : MvPowerSeries.constantCoeff a = 0
    · by_cases hb : MvPowerSeries.constantCoeff b = 0
      · exfalso
        have hzero : ∀ j : Fin 2, MvPowerSeries.coeff (Finsupp.single j 1) (a * b) = 0 := fun j ↦ by
          refine coeff_mul_eq_zero_of_totalDeg_lt (k := 1) (m := 1) ?_ ?_ (by
            fin_cases j <;> simp [totalDeg])
          · intro x hx
            have hx0 : x = 0 := by
              have h0 : x 0 = 0 := by simp only [totalDeg] at hx; omega
              have h1 : x 1 = 0 := by simp only [totalDeg] at hx; omega
              ext i; fin_cases i
              · exact h0
              · exact h1
            subst hx0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff]; exact ha
          · intro y hy
            have hy0 : y = 0 := by
              have h0 : y 0 = 0 := by simp only [totalDeg] at hy; omega
              have h1 : y 1 = 0 := by simp only [totalDeg] at hy; omega
              ext i; fin_cases i
              · exact h0
              · exact h1
            subst hy0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff]; exact hb
        rcases hglin with h0 | h1
        · exact h0 (hab ▸ hzero 0)
        · exact h1 (hab ▸ hzero 1)
      · right; exact MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hb)
    · left; exact MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha)

set_option maxHeartbeats 2400000 in
/-- **Koszul Dicriticality at a Smooth Point**:
If `ω = L dF - 4 F dL` for an irreducible homogeneous quartic `F` and nonzero linear form
`L = c₀ X + c₁ Y + c₂ Z`, and `p ∈ {F = 0} ∩ {L = 0}` is a SMOOTH point of `F`, then
`ω` is dicritical at `p`, so `¬ ω.IsNonDicriticalCurve F`. -/
theorem koszul_quartic_dicritical_at_smooth
    (ω : HomogOneForm 3) (F : MvPolynomial (Fin 3) ℂ)
    (hF_hom : F.IsHomogeneous 4) (hF_irr : Irreducible F)
    (c₀ c₁ c₂ : ℂ) (hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hωA : ω.A = (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 +
        MvPolynomial.C c₂ * MvPolynomial.X 2) * MvPolynomial.pderiv 0 F -
      ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F * MvPolynomial.C c₀)
    (hωB : ω.B = (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 +
        MvPolynomial.C c₂ * MvPolynomial.X 2) * MvPolynomial.pderiv 1 F -
      ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F * MvPolynomial.C c₁)
    (hωC : ω.C = (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 +
        MvPolynomial.C c₂ * MvPolynomial.X 2) * MvPolynomial.pderiv 2 F -
      ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F * MvPolynomial.C c₂)
    (p : Fin 3 → ℂ) (hp0 : p ≠ 0)
    (hFp : MvPolynomial.eval p F = 0)
    (hLp : MvPolynomial.eval p (MvPolynomial.C c₀ * MvPolynomial.X 0 +
      MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2) = 0)
    (hsm_p : MvPolynomial.eval p (MvPolynomial.pderiv 0 F) ≠ 0 ∨
      MvPolynomial.eval p (MvPolynomial.pderiv 1 F) ≠ 0 ∨
      MvPolynomial.eval p (MvPolynomial.pderiv 2 F) ≠ 0) :
    ¬ ω.IsNonDicriticalCurve F := by
  intro hnd
  let L : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 +
    MvPolynomial.C c₂ * MvPolynomial.X 2
  have hL_hom : L.IsHomogeneous 1 :=
    (((MvPolynomial.isHomogeneous_C _ c₀).mul (MvPolynomial.isHomogeneous_X _ (0 : Fin 3))).add
      ((MvPolynomial.isHomogeneous_C _ c₁).mul (MvPolynomial.isHomogeneous_X _ (1 : Fin 3)))).add
      ((MvPolynomial.isHomogeneous_C _ c₂).mul (MvPolynomial.isHomogeneous_X _ (2 : Fin 3)))
  have hsing_p : ω.IsSingularAt p := by
    refine ⟨hp0, ?_, ?_, ?_⟩
    · rw [hωA]; simp only [map_sub, map_mul, hLp, hFp, zero_mul, mul_zero, sub_self]
    · rw [hωB]; simp only [map_sub, map_mul, hLp, hFp, zero_mul, mul_zero, sub_self]
    · rw [hωC]; simp only [map_sub, map_mul, hLp, hFp, zero_mul, mul_zero, sub_self]
  obtain ⟨M, hMdet, hMcol, hMnd⟩ := hnd.2.2.2 p hFp hsing_p
  let fPoly : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) F
  let lPoly : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) L
  let f : MvPowerSeries (Fin 2) ℂ := mvPolyToPowerSeries fPoly
  let ℓ : MvPowerSeries (Fin 2) ℂ := mvPolyToPowerSeries lPoly
  have hsubst0 : (fun i ↦ MvPolynomial.eval (0 : Fin 2 → ℂ) (chartLinearSubst M i)) = p := by
    funext i; simp [chartLinearSubst, hMcol i]
  have hf0 : MvPowerSeries.constantCoeff f = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
    change fPoly.coeff 0 = 0
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    dsimp only [fPoly]; rw [mvEval_aeval_eq, hsubst0]; exact hFp
  have hℓ0 : MvPowerSeries.constantCoeff ℓ = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
    change lPoly.coeff 0 = 0
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    dsimp only [lPoly]; rw [mvEval_aeval_eq, hsubst0]; exact hLp
  have hchartA : ω.chartA M = ℓ * psDeriv 0 f - MvPowerSeries.C ((4 : ℕ) : ℂ) * f * psDeriv 0 ℓ := by
    rw [psDeriv_mvPolyToPowerSeries, psDeriv_mvPolyToPowerSeries]
    have hpoly : MvPolynomial.C (M 0 0) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
        MvPolynomial.C (M 1 0) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
        MvPolynomial.C (M 2 0) * MvPolynomial.aeval (chartLinearSubst M) ω.C =
        lPoly * MvPolynomial.pderiv 0 fPoly -
          MvPolynomial.C ((4 : ℕ) : ℂ) * fPoly * MvPolynomial.pderiv 0 lPoly := by
      have hpdF := pderiv_chartLinearSubst M F 0
      have hpdL := pderiv_chartLinearSubst M L 0
      have hL0 : MvPolynomial.pderiv 0 L = MvPolynomial.C c₀ := by simp [L]
      have hL1 : MvPolynomial.pderiv 1 L = MvPolynomial.C c₁ := by simp [L]
      have hL2 : MvPolynomial.pderiv 2 L = MvPolynomial.C c₂ := by simp [L]
      rw [hL0, hL1, hL2] at hpdL
      rw [hωA, hωB, hωC]
      simp only [map_sub, map_mul, map_natCast, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (M 0 0) * (lPoly * _ - ((4 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₀) +
        MvPolynomial.C (M 1 0) * (lPoly * _ - ((4 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₁) +
        MvPolynomial.C (M 2 0) * (lPoly * _ - ((4 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₂) = _
      have hcast : ((4 : ℕ) : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C ((4 : ℕ) : ℂ) :=
        (map_natCast MvPolynomial.C 4).symm
      rw [hcast, hpdF, hpdL]
      simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, show (0 : Fin 2).castSucc = 0 from rfl]
      ring
    unfold HomogOneForm.chartA
    rw [hpoly]
    change mvPolyToPSAlgHom (lPoly * MvPolynomial.pderiv 0 fPoly -
      MvPolynomial.C ((4 : ℕ) : ℂ) * fPoly * MvPolynomial.pderiv 0 lPoly) = _
    simp only [map_sub, map_mul]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  have hchartB : ω.chartB M = ℓ * psDeriv 1 f - MvPowerSeries.C ((4 : ℕ) : ℂ) * f * psDeriv 1 ℓ := by
    rw [psDeriv_mvPolyToPowerSeries, psDeriv_mvPolyToPowerSeries]
    have hpoly : MvPolynomial.C (M 0 1) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
        MvPolynomial.C (M 1 1) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
        MvPolynomial.C (M 2 1) * MvPolynomial.aeval (chartLinearSubst M) ω.C =
        lPoly * MvPolynomial.pderiv 1 fPoly -
          MvPolynomial.C ((4 : ℕ) : ℂ) * fPoly * MvPolynomial.pderiv 1 lPoly := by
      have hpdF := pderiv_chartLinearSubst M F 1
      have hpdL := pderiv_chartLinearSubst M L 1
      have hL0 : MvPolynomial.pderiv 0 L = MvPolynomial.C c₀ := by simp [L]
      have hL1 : MvPolynomial.pderiv 1 L = MvPolynomial.C c₁ := by simp [L]
      have hL2 : MvPolynomial.pderiv 2 L = MvPolynomial.C c₂ := by simp [L]
      rw [hL0, hL1, hL2] at hpdL
      rw [hωA, hωB, hωC]
      simp only [map_sub, map_mul, map_natCast, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (M 0 1) * (lPoly * _ - ((4 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₀) +
        MvPolynomial.C (M 1 1) * (lPoly * _ - ((4 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₁) +
        MvPolynomial.C (M 2 1) * (lPoly * _ - ((4 : ℕ) : MvPolynomial (Fin 2) ℂ) * fPoly * MvPolynomial.C c₂) = _
      have hcast : ((4 : ℕ) : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C ((4 : ℕ) : ℂ) :=
        (map_natCast MvPolynomial.C 4).symm
      rw [hcast, hpdF, hpdL]
      simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, show (1 : Fin 2).castSucc = 1 from rfl]
      ring
    unfold HomogOneForm.chartB
    rw [hpoly]
    change mvPolyToPSAlgHom (lPoly * MvPolynomial.pderiv 1 fPoly -
      MvPolynomial.C ((4 : ℕ) : ℂ) * fPoly * MvPolynomial.pderiv 1 lPoly) = _
    simp only [map_sub, map_mul]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  have hf_lin : MvPowerSeries.coeff (Finsupp.single 0 1) f ≠ 0 ∨
      MvPowerSeries.coeff (Finsupp.single 1 1) f ≠ 0 := by
    by_contra h0; push Not at h0
    have hev_pd : ∀ j : Fin 2,
        M 0 j.castSucc * MvPolynomial.eval p (MvPolynomial.pderiv 0 F) +
        M 1 j.castSucc * MvPolynomial.eval p (MvPolynomial.pderiv 1 F) +
        M 2 j.castSucc * MvPolynomial.eval p (MvPolynomial.pderiv 2 F) = 0 := by
      intro j
      have hc : (MvPolynomial.pderiv j fPoly).coeff 0 = 0 := by
        rw [MvPolynomial.coeff_pderiv]
        have h1 : fPoly.coeff (0 + Finsupp.single j 1) = 0 := by
          rw [zero_add]; fin_cases j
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
      have h := congr_arg (MvPolynomial.eval p) (prop_5_1_euler_homogeneous F 4 hF_hom)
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
    rcases hsm_p with h | h | h
    · exact h (congr_fun hg0 0)
    · exact h (congr_fun hg0 1)
    · exact h (congr_fun hg0 2)
  -- `ℓ = C α * X 0 + C β * X 1` with `α ≠ 0 ∨ β ≠ 0`.
  set α : ℂ := M 0 0 * c₀ + M 1 0 * c₁ + M 2 0 * c₂
  set β : ℂ := M 0 1 * c₀ + M 1 1 * c₁ + M 2 1 * c₂
  have hℓ_eq : ℓ = MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1 := by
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
    have hX0 : mvPolyToPSAlgHom (MvPolynomial.X 0) = MvPowerSeries.X 0 := by
      ext e; change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.X 0)
      simp [MvPolynomial.X, MvPowerSeries.X, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial, eq_comm]
    have hX1 : mvPolyToPSAlgHom (MvPolynomial.X 1) = MvPowerSeries.X 1 := by
      ext e; change (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.X 1)
      simp [MvPolynomial.X, MvPowerSeries.X, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial, eq_comm]
    rw [map_add, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, AlgHom.commutes, hX0, hX1]; rfl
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
  -- `ℓ ∤ f` in `ℂ[[x, y]]` because `L ∤ F` in `ℂ[X, Y, Z]`.
  have hℓ_not_dvd_f : ¬ (ℓ ∣ f) := by
    rintro ⟨q, hq⟩
    -- Since `lPoly` is linear and `fPoly` is a polynomial, `ℓ ∣ f` implies `fPoly(-β t, α t) = 0` for all `t`.
    -- Change variables so `ℓ = X 0` via invertible linear map `Φ`: then `X 0 ∣ subst Φ f`.
    -- Equivalently, `eval (![-β * t, α * t]) fPoly = 0` for all `t : ℂ`, so `L ∣ F`, contradicting `hF_irr`.
    have hvan : ∀ t : ℂ, MvPolynomial.eval ![-β * t, α * t] fPoly = 0 := by
      intro t
      -- Evaluate `fPoly` at `s ↦ (-β * s, α * s)` as a univariate polynomial `R(s)`:
      -- `coeff n (evalCurve f (PowerSeries.C (-β) * ...)) = 0` for all `n`!
      -- Even simpler: pick `Φ` sending `X 0 ↦ α⁻¹ X 0 - β X 1` or swap.
      -- Actually `subst Φ ℓ = X 0` gives `X 0 ∣ subst Φ f`, so `fΦ(0, t) = 0` for all `t`!
      have hC_alg : ∀ c : ℂ, algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c = MvPowerSeries.C c := fun _ ↦ rfl
      by_cases hα : α ≠ 0
      · let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
          ![MvPowerSeries.C α⁻¹ * MvPowerSeries.X 0 + MvPowerSeries.C (-β) * MvPowerSeries.X 1,
            MvPowerSeries.C α * MvPowerSeries.X 1]
        have hΦ0 : ∀ j, MvPowerSeries.constantCoeff (Φ j) = 0 := fun j ↦ by
          fin_cases j <;> simp [Φ, map_add, map_mul, MvPowerSeries.constantCoeff_X]
        have hsubΦ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΦ0
        have hΦℓ : MvPowerSeries.subst Φ ℓ = MvPowerSeries.X 0 := by
          rw [hℓ_eq, ← MvPowerSeries.substAlgHom_apply hsubΦ]
          simp only [map_add, map_mul, ← hC_alg, AlgHom.commutes, MvPowerSeries.substAlgHom_X, Φ,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          simp only [hC_alg]
          have h1 : (MvPowerSeries.C α : MvPowerSeries (Fin 2) ℂ) *
                (MvPowerSeries.C α⁻¹ * MvPowerSeries.X 0 + MvPowerSeries.C (-β) * MvPowerSeries.X 1) +
                MvPowerSeries.C β * (MvPowerSeries.C α * MvPowerSeries.X 1) =
              MvPowerSeries.C (α * α⁻¹) * MvPowerSeries.X 0 := by
            calc (MvPowerSeries.C α : MvPowerSeries (Fin 2) ℂ) *
                  (MvPowerSeries.C α⁻¹ * MvPowerSeries.X 0 + MvPowerSeries.C (-β) * MvPowerSeries.X 1) +
                  MvPowerSeries.C β * (MvPowerSeries.C α * MvPowerSeries.X 1)
                = (MvPowerSeries.C α * MvPowerSeries.C (-β) + MvPowerSeries.C β * MvPowerSeries.C α) *
                    MvPowerSeries.X 1 + (MvPowerSeries.C α * MvPowerSeries.C α⁻¹) * MvPowerSeries.X 0 := by ring
              _ = MvPowerSeries.C (α * (-β) + β * α) * MvPowerSeries.X 1 +
                    MvPowerSeries.C (α * α⁻¹) * MvPowerSeries.X 0 := by simp only [← map_mul, ← map_add]
              _ = MvPowerSeries.C (α * α⁻¹) * MvPowerSeries.X 0 := by ring_nf; simp
          exact h1.trans (by rw [mul_inv_cancel₀ hα, map_one, one_mul])
        have hX0_dvd : MvPowerSeries.X 0 ∣ MvPowerSeries.subst Φ f := by
          refine ⟨MvPowerSeries.subst Φ q, ?_⟩
          have := congr_arg (MvPowerSeries.substAlgHom (R := ℂ) hsubΦ) hq
          simp only [map_mul, MvPowerSeries.substAlgHom_apply] at this
          rwa [hΦℓ] at this
        let fΦ : MvPolynomial (Fin 2) ℂ :=
          MvPolynomial.aeval ![MvPolynomial.C α⁻¹ * MvPolynomial.X 0 + MvPolynomial.C (-β) * MvPolynomial.X 1,
            MvPolynomial.C α * MvPolynomial.X 1] fPoly
        have hfΦ_eq : MvPowerSeries.subst Φ f = mvPolyToPowerSeries fΦ := by
          rw [subst_mvPolyToPowerSeries Φ hΦ0 fPoly]
          change MvPolynomial.aeval Φ fPoly = mvPolyToPSAlgHom fΦ
          have hcomp : mvPolyToPSAlgHom.comp
              (MvPolynomial.aeval ![MvPolynomial.C α⁻¹ * MvPolynomial.X 0 + MvPolynomial.C (-β) * MvPolynomial.X 1,
                MvPolynomial.C α * MvPolynomial.X 1]) = MvPolynomial.aeval Φ := by
            apply MvPolynomial.algHom_ext; intro i
            have hX0' : mvPolyToPSAlgHom (MvPolynomial.X 0) = MvPowerSeries.X 0 := by
              ext e; change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.X 0)
              simp [MvPolynomial.X, MvPowerSeries.X, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial, eq_comm]
            have hX1' : mvPolyToPSAlgHom (MvPolynomial.X 1) = MvPowerSeries.X 1 := by
              ext e; change (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.X 1)
              simp [MvPolynomial.X, MvPowerSeries.X, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial, eq_comm]
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue, AlgHom.comp_apply, MvPolynomial.aeval_X,
                Matrix.cons_val_zero, map_add, map_mul, ← MvPolynomial.algebraMap_eq,
                AlgHom.commutes, hX0', hX1']; rfl
            · simp only [Fin.mk_one, Fin.isValue, AlgHom.comp_apply, MvPolynomial.aeval_X,
                Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, ← MvPolynomial.algebraMap_eq,
                AlgHom.commutes, hX1']; rfl
          exact (AlgHom.congr_fun hcomp fPoly).symm
        rw [hfΦ_eq] at hX0_dvd
        have hzero0 : ∀ n, fΦ.coeff (Finsupp.single 1 n) = 0 := (X0_dvd_iff _).mp hX0_dvd
        have hfΦ_0t : MvPolynomial.eval ![0, t] fΦ = 0 := by
          rw [fΦ.as_sum, map_sum]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases he0 : e 0 = 0
          · have heq : e = Finsupp.single 1 (e 1) := by ext i; fin_cases i <;> simp [he0]
            rw [heq, hzero0 (e 1), zero_mul]
          · rw [zero_pow he0, zero_mul, mul_zero]
        dsimp only [fΦ] at hfΦ_0t
        rw [mvEval_aeval_eq] at hfΦ_0t
        have harg : (fun i ↦ MvPolynomial.eval ![0, t]
            (![MvPolynomial.C α⁻¹ * MvPolynomial.X 0 + MvPolynomial.C (-β) * MvPolynomial.X 1,
               MvPolynomial.C α * MvPolynomial.X 1] i)) = ![-β * t, α * t] := by
          funext i; fin_cases i <;> simp
        rwa [harg] at hfΦ_0t
      · have hβ : β ≠ 0 := hαβ.resolve_left hα
        push Not at hα
        let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
          ![MvPowerSeries.X 1, MvPowerSeries.C β⁻¹ * MvPowerSeries.X 0]
        have hΦ0 : ∀ j, MvPowerSeries.constantCoeff (Φ j) = 0 := fun j ↦ by
          fin_cases j <;> simp [Φ, map_mul, MvPowerSeries.constantCoeff_X]
        have hsubΦ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΦ0
        have hΦℓ : MvPowerSeries.subst Φ ℓ = MvPowerSeries.X 0 := by
          rw [hℓ_eq, hα, map_zero, zero_mul, zero_add, ← MvPowerSeries.substAlgHom_apply hsubΦ]
          simp only [map_mul, ← hC_alg, AlgHom.commutes, MvPowerSeries.substAlgHom_X, Φ,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          simp only [hC_alg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ, map_one, one_mul]
        have hX0_dvd : MvPowerSeries.X 0 ∣ MvPowerSeries.subst Φ f := by
          refine ⟨MvPowerSeries.subst Φ q, ?_⟩
          have := congr_arg (MvPowerSeries.substAlgHom (R := ℂ) hsubΦ) hq
          simp only [map_mul, MvPowerSeries.substAlgHom_apply] at this
          rwa [hΦℓ] at this
        let fΦ : MvPolynomial (Fin 2) ℂ :=
          MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.C β⁻¹ * MvPolynomial.X 0] fPoly
        have hfΦ_eq : MvPowerSeries.subst Φ f = mvPolyToPowerSeries fΦ := by
          rw [subst_mvPolyToPowerSeries Φ hΦ0 fPoly]
          change MvPolynomial.aeval Φ fPoly = mvPolyToPSAlgHom fΦ
          have hcomp : mvPolyToPSAlgHom.comp
              (MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.C β⁻¹ * MvPolynomial.X 0]) =
              MvPolynomial.aeval Φ := by
            apply MvPolynomial.algHom_ext; intro i
            have hX0' : mvPolyToPSAlgHom (MvPolynomial.X 0) = MvPowerSeries.X 0 := by
              ext e; change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.X 0)
              simp [MvPolynomial.X, MvPowerSeries.X, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial, eq_comm]
            have hX1' : mvPolyToPSAlgHom (MvPolynomial.X 1) = MvPowerSeries.X 1 := by
              ext e; change (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.X 1)
              simp [MvPolynomial.X, MvPowerSeries.X, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial, eq_comm]
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue, AlgHom.comp_apply, MvPolynomial.aeval_X,
                Matrix.cons_val_zero, hX1']; rfl
            · simp only [Fin.mk_one, Fin.isValue, AlgHom.comp_apply, MvPolynomial.aeval_X,
                Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, ← MvPolynomial.algebraMap_eq,
                AlgHom.commutes, hX0']; rfl
          exact (AlgHom.congr_fun hcomp fPoly).symm
        rw [hfΦ_eq] at hX0_dvd
        have hzero0 : ∀ n, fΦ.coeff (Finsupp.single 1 n) = 0 := (X0_dvd_iff _).mp hX0_dvd
        have hfΦ_0t : MvPolynomial.eval ![0, -β * t] fΦ = 0 := by
          rw [fΦ.as_sum, map_sum]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases he0 : e 0 = 0
          · have heq : e = Finsupp.single 1 (e 1) := by ext i; fin_cases i <;> simp [he0]
            rw [heq, hzero0 (e 1), zero_mul]
          · rw [zero_pow he0, zero_mul, mul_zero]
        dsimp only [fΦ] at hfΦ_0t
        rw [mvEval_aeval_eq] at hfΦ_0t
        have harg : (fun i ↦ MvPolynomial.eval ![0, -β * t]
            (![MvPolynomial.X 1, MvPolynomial.C β⁻¹ * MvPolynomial.X 0] i)) = ![-β * t, α * t] := by
          funext i; fin_cases i <;> simp [hα]
        rwa [harg] at hfΦ_0t
    -- `hvan` implies `F` vanishes on `{L = 0}`, hence `L ∣ F`, contradicting `hF_irr`.
    let v : Fin 3 → ℂ := M.mulVec ![-β, α, 0]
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
        rwa [harg] at h1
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
            Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.head_cons, Matrix.tail_cons, hMcol i, hu0]
          field_simp [hα]; try ring
        · refine ⟨-(u 0 / β), ?_⟩
          rw [← hMu]; funext i
          have hu1 : u 1 = α * (-(u 0 / β)) := by field_simp [hβ]; linear_combination hαβ_u
          simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.head_cons, Matrix.tail_cons, hMcol i, hu1]
          field_simp [hβ]; try ring
      rcases hw_comb with ⟨t, ht⟩
      rw [ht]; exact hF_span (u 2) t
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
        · have hML_eq : ML = ML₁ := by simp [ML, h0, h1]
          rw [hML_eq, Matrix.det_fin_three]; simp [ML₁, h1]
        · have h2 : c₂ ≠ 0 := by rcases hc_ne with h | h | h <;> tauto
          have hML_eq : ML = ML₂ := by simp [ML, h0, h1]
          rw [hML_eq, Matrix.det_fin_three]; simp [ML₂, h2]
    have hML_L : linAlgHom3 ML L = MvPolynomial.X 0 := by
      apply MvPolynomial.funext; intro u
      rw [eval_linAlgHom3]
      by_cases h0 : c₀ ≠ 0
      · have hML_eq : ML = ML₀ := ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)
        rw [hML_eq]
        simp only [L, ML₀, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [h0]; ring
      · by_cases h1 : c₁ ≠ 0
        · have hML_eq : ML = ML₁ := by simp [ML, h0, h1]
          rw [hML_eq]; push Not at h0; subst h0
          simp only [L, ML₁, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [h1]; ring
        · have h2 : c₂ ≠ 0 := by rcases hc_ne with h | h | h <;> tauto
          have hML_eq : ML = ML₂ := by simp [ML, h0, h1]
          rw [hML_eq]; push Not at h0 h1; subst h0; subst h1
          simp only [L, ML₂, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [h2]; ring
    have hF'_zero : MvPolynomial.aeval (![0, MvPolynomial.X 0, MvPolynomial.X 1] :
        Fin 3 → MvPolynomial (Fin 2) ℂ) (linAlgHom3 ML F) = 0 := by
      apply MvPolynomial.funext; intro u
      rw [mvEval_aeval_eq, map_zero]
      have harg : (fun i ↦ MvPolynomial.eval u (![0, MvPolynomial.X 0, MvPolynomial.X 1] i)) =
          ![0, u 0, u 1] := by funext i; fin_cases i <;> simp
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
        have hev_c : (MvPolynomial.aeval (![0, MvPolynomial.X 0, MvPolynomial.X 1] :
            Fin 3 → MvPolynomial (Fin 2) ℂ) G).coeff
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
              MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]; simp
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
              simp only [Finsupp.smul_single, smul_eq_mul, mul_one, zero_add]
              split_ifs with hEq
              · exfalso; apply hne
                have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
                have h2 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
                simp at h1 h2; ext i; fin_cases i <;> simp [he0', he'0, h1, h2]
              · rfl
            · simp [zero_pow he'0]
          · intro hnot; exact absurd he hnot
        exact (MvPolynomial.mem_support_iff.mp he) (hev_c.symm.trans hc)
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
      rwa [hL_back] at h
    generalize linAlgHom3 ML⁻¹ Q = Q' at hLF
    rcases hF_irr.isUnit_or_isUnit hLF with huL | huQ
    · have h0 := huL.map (MvPolynomial.eval (0 : Fin 3 → ℂ)); simp [L] at h0
    · obtain ⟨k, hk⟩ := isHomogeneous_of_dvd_homogeneous hF_hom hF_irr.ne_zero
        ⟨L, by rw [mul_comm]; exact hLF⟩
      have hmul : (L * Q').IsHomogeneous (1 + k) := hL_hom.mul hk
      have heq : 1 + k = 4 := by
        obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF_irr.ne_zero
        have h1 := hF_hom (MvPolynomial.mem_support_iff.mp he)
        have h2 := hmul (by rw [← hLF]; exact MvPolynomial.mem_support_iff.mp he)
        rw [h1] at h2; exact h2.symm
      have hk3 : k = 3 := by omega
      have hQ_hom : Q'.IsHomogeneous 3 := by rwa [hk3] at hk
      have h0 := huQ.map (MvPolynomial.eval (0 : Fin 3 → ℂ))
      have hz : MvPolynomial.eval (0 : Fin 3 → ℂ) Q' = 0 := by
        simpa using eval_smul_of_isHomogeneous hQ_hom 0 0
      rw [hz] at h0; exact zero_ne_one (isUnit_zero_iff.mp h0)
  -- Pencil `gOf t = f + C t * ℓ ^ 4` gives infinitely many distinct formal separatrices at `p`.
  let gOf : ℂ → MvPowerSeries (Fin 2) ℂ := fun t ↦ f + MvPowerSeries.C t * ℓ ^ 4
  have hℓpow_lin : ∀ e, totalDeg e ≤ 1 → MvPowerSeries.coeff e (ℓ ^ 4) = 0 := by
    intro e he
    rw [show ℓ ^ 4 = ℓ * (ℓ * ℓ ^ 2) by ring]
    refine coeff_mul_eq_zero_of_totalDeg_lt (k := 1) (m := 1) ?_ ?_ (by omega)
    · intro x hx
      have hx0 : x = 0 := by
        have h0 : x 0 = 0 := by simp only [totalDeg] at hx; omega
        have h1 : x 1 = 0 := by simp only [totalDeg] at hx; omega
        ext i; fin_cases i
        · exact h0
        · exact h1
      subst hx0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff]; exact hℓ0
    · intro y hy
      have hy0 : y = 0 := by
        have h0 : y 0 = 0 := by simp only [totalDeg] at hy; omega
        have h1 : y 1 = 0 := by simp only [totalDeg] at hy; omega
        ext i; fin_cases i
        · exact h0
        · exact h1
      subst hy0; rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, hℓ0, zero_mul]
  have hmem : ∀ t : ℂ, Ideal.span {gOf t} ∈
      { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
        ∃ g : MvPowerSeries (Fin 2) ℂ,
          Irreducible g ∧
          MvPowerSeries.constantCoeff g = 0 ∧
          g ∣ (ω.chartA M * psDeriv 1 g - ω.chartB M * psDeriv 0 g) ∧
          I = Ideal.span {g} } := by
    intro t
    refine ⟨gOf t, ?_, ?_, ?_, rfl⟩
    · refine irreducible_of_linear_term (gOf t) ?_ ?_
      · simp only [gOf, map_add, map_mul, map_pow, hf0, hℓ0, zero_pow (by decide : 4 ≠ 0),
          mul_zero, add_zero]
      · rcases hf_lin with h0 | h1
        · left
          rw [show MvPowerSeries.coeff (Finsupp.single 0 1) (gOf t) =
              MvPowerSeries.coeff (Finsupp.single 0 1) f +
                t * MvPowerSeries.coeff (Finsupp.single 0 1) (ℓ ^ 4) by simp [gOf, coeff_C_mul],
            hℓpow_lin (Finsupp.single 0 1) (by simp [totalDeg]), mul_zero, add_zero]
          exact h0
        · right
          rw [show MvPowerSeries.coeff (Finsupp.single 1 1) (gOf t) =
              MvPowerSeries.coeff (Finsupp.single 1 1) f +
                t * MvPowerSeries.coeff (Finsupp.single 1 1) (ℓ ^ 4) by simp [gOf, coeff_C_mul],
            hℓpow_lin (Finsupp.single 1 1) (by simp [totalDeg]), mul_zero, add_zero]
          exact h1
    · simp only [gOf, map_add, map_mul, map_pow, hf0, hℓ0, zero_pow (by decide : 4 ≠ 0),
        mul_zero, add_zero]
    · rw [hchartA, hchartB]
      refine ⟨MvPowerSeries.C ((4 : ℕ) : ℂ) * (psDeriv 0 f * psDeriv 1 ℓ - psDeriv 1 f * psDeriv 0 ℓ), ?_⟩
      have hd0 : psDeriv 0 (gOf t) =
          psDeriv 0 f + MvPowerSeries.C t * MvPowerSeries.C ((4 : ℕ) : ℂ) * ℓ ^ 3 * psDeriv 0 ℓ := by
        simp only [gOf, psDeriv_add, psDeriv_C_mul, psDeriv_pow]; ring
      have hd1 : psDeriv 1 (gOf t) =
          psDeriv 1 f + MvPowerSeries.C t * MvPowerSeries.C ((4 : ℕ) : ℂ) * ℓ ^ 3 * psDeriv 1 ℓ := by
        simp only [gOf, psDeriv_add, psDeriv_C_mul, psDeriv_pow]; ring
      rw [hd0, hd1]; dsimp only [gOf]
      have hℓpow : ℓ * ℓ ^ 3 = ℓ ^ 4 := by ring
      linear_combination
        MvPowerSeries.C ((4 : ℕ) : ℂ) * MvPowerSeries.C t *
          (psDeriv 0 f * psDeriv 1 ℓ - psDeriv 1 f * psDeriv 0 ℓ) * hℓpow
  have hℓ_prime : Prime ℓ := by
    have hℓ_irr : Irreducible ℓ := irreducible_of_linear_term ℓ hℓ0 (by
      rcases hαβ with hα | hβ
      · left; rw [hℓ_eq]
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
          intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [MvPowerSeries.coeff_C_mul, MvPowerSeries.X, MvPowerSeries.coeff_monomial, hne, hα]
      · right; rw [hℓ_eq]
        have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
          intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [MvPowerSeries.coeff_C_mul, MvPowerSeries.X, MvPowerSeries.coeff_monomial, hne, hβ])
    -- Actually prove `Prime ℓ` directly via linear change of coordinates `Φ` sending `ℓ ↦ X 0`!
    -- Even simpler: we only need `ℓ ^ 4 ∣ u - 1` from `f * (u - 1) = (C t₂ - C t₁ * u) * ℓ ^ 4`,
    -- which follows immediately from `¬ ℓ ∣ f` and `Prime ℓ` via `Φ`!
    have hC_alg : ∀ c : ℂ, algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c = MvPowerSeries.C c := fun _ ↦ rfl
    by_cases hα : α ≠ 0
    · let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
        ![MvPowerSeries.C α⁻¹ * MvPowerSeries.X 0 + MvPowerSeries.C (-β) * MvPowerSeries.X 1,
          MvPowerSeries.C α * MvPowerSeries.X 1]
      let Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
        ![MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1,
          MvPowerSeries.C α⁻¹ * MvPowerSeries.X 1]
      have hΦ0 : ∀ j, MvPowerSeries.constantCoeff (Φ j) = 0 := fun j ↦ by
        fin_cases j <;> simp [Φ, map_add, map_mul, MvPowerSeries.constantCoeff_X]
      have hΨ0 : ∀ j, MvPowerSeries.constantCoeff (Ψ j) = 0 := fun j ↦ by
        fin_cases j <;> simp [Ψ, map_add, map_mul, MvPowerSeries.constantCoeff_X]
      have hsubΦ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΦ0
      have hsubΨ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ0
      have hΦℓ : MvPowerSeries.subst Φ ℓ = MvPowerSeries.X 0 := by
        rw [hℓ_eq, ← MvPowerSeries.substAlgHom_apply hsubΦ]
        simp only [map_add, map_mul, ← hC_alg, AlgHom.commutes, MvPowerSeries.substAlgHom_X, Φ,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [hC_alg]
        have h1 : (MvPowerSeries.C α : MvPowerSeries (Fin 2) ℂ) *
              (MvPowerSeries.C α⁻¹ * MvPowerSeries.X 0 + MvPowerSeries.C (-β) * MvPowerSeries.X 1) +
              MvPowerSeries.C β * (MvPowerSeries.C α * MvPowerSeries.X 1) =
            MvPowerSeries.C (α * α⁻¹) * MvPowerSeries.X 0 := by
          calc (MvPowerSeries.C α : MvPowerSeries (Fin 2) ℂ) *
                (MvPowerSeries.C α⁻¹ * MvPowerSeries.X 0 + MvPowerSeries.C (-β) * MvPowerSeries.X 1) +
                MvPowerSeries.C β * (MvPowerSeries.C α * MvPowerSeries.X 1)
              = (MvPowerSeries.C α * MvPowerSeries.C (-β) + MvPowerSeries.C β * MvPowerSeries.C α) *
                  MvPowerSeries.X 1 + (MvPowerSeries.C α * MvPowerSeries.C α⁻¹) * MvPowerSeries.X 0 := by ring
            _ = MvPowerSeries.C (α * (-β) + β * α) * MvPowerSeries.X 1 +
                  MvPowerSeries.C (α * α⁻¹) * MvPowerSeries.X 0 := by simp only [← map_mul, ← map_add]
            _ = MvPowerSeries.C (α * α⁻¹) * MvPowerSeries.X 0 := by ring_nf; simp
        exact h1.trans (by rw [mul_inv_cancel₀ hα, map_one, one_mul])
      have hΨΦ : ∀ g, MvPowerSeries.subst Ψ (MvPowerSeries.subst Φ g) = g := by
        intro g
        rw [← Function.comp_apply (f := MvPowerSeries.subst Ψ), MvPowerSeries.subst_comp_subst hsubΦ hsubΨ]
        have heq : (fun j ↦ MvPowerSeries.subst Ψ (Φ j)) = MvPowerSeries.X := by
          funext j; fin_cases j
          · change MvPowerSeries.subst Ψ (Φ 0) = MvPowerSeries.X 0
            simp only [Φ, Matrix.cons_val_zero]
            rw [← MvPowerSeries.substAlgHom_apply hsubΨ]
            simp only [map_add, map_mul, ← hC_alg, AlgHom.commutes, MvPowerSeries.substAlgHom_X, Ψ,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            simp only [hC_alg]
            calc (MvPowerSeries.C α⁻¹ : MvPowerSeries (Fin 2) ℂ) * (MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1) +
                  MvPowerSeries.C (-β) * (MvPowerSeries.C α⁻¹ * MvPowerSeries.X 1)
                = MvPowerSeries.C (α⁻¹ * α) * MvPowerSeries.X 0 +
                    MvPowerSeries.C (α⁻¹ * β + (-β) * α⁻¹) * MvPowerSeries.X 1 := by
                  simp only [map_add, map_mul]; ring
              _ = MvPowerSeries.X 0 := by rw [inv_mul_cancel₀ hα, map_one, one_mul]; ring_nf; simp
          · change MvPowerSeries.subst Ψ (Φ 1) = MvPowerSeries.X 1
            simp only [Φ, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [← MvPowerSeries.substAlgHom_apply hsubΨ]
            simp only [map_mul, ← hC_alg, AlgHom.commutes, MvPowerSeries.substAlgHom_X, Ψ,
              Matrix.cons_val_one, Matrix.cons_val_zero]
            simp only [hC_alg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
        rw [heq, MvPowerSeries.subst_self]; rfl
      refine ⟨hℓ_irr.ne_zero, hℓ_irr.not_isUnit, fun a b ⟨q, hq⟩ ↦ ?_⟩
      have hdvd' : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ∣
          MvPowerSeries.subst Φ a * MvPowerSeries.subst Φ b := by
        refine ⟨MvPowerSeries.subst Φ q, ?_⟩
        have := congr_arg (MvPowerSeries.substAlgHom (R := ℂ) hsubΦ) hq
        simp only [map_mul, MvPowerSeries.substAlgHom_apply] at this
        rwa [hΦℓ] at this
      have hprimeX0 : Prime (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) := by
        refine ⟨fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa using congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h0),
          fun hu ↦ (one_ne_zero (α := ℂ)) (by have := isUnit_iff_ne_zero.mp (hu.map MvPowerSeries.constantCoeff); simp at this),
          fun u v huv ↦ by
            by_contra hnor; push Not at hnor
            exact hnor.2 (by simpa using X0_pow_dvd_mul_of_not_dvd (k := 1) hnor.1 (by simpa using huv))⟩
      rcases hprimeX0.dvd_or_dvd hdvd' with ⟨r, hr⟩ | ⟨r, hr⟩
      · left; refine ⟨MvPowerSeries.subst Ψ r, ?_⟩
        have := congr_arg (MvPowerSeries.substAlgHom (R := ℂ) hsubΨ) hr
        simp only [map_mul, MvPowerSeries.substAlgHom_apply, hΨΦ] at this
        have hΨX0 : MvPowerSeries.subst Ψ (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) = ℓ := by
          rw [← hΦℓ, hΨΦ]
        rwa [hΨX0] at this
      · right; refine ⟨MvPowerSeries.subst Ψ r, ?_⟩
        have := congr_arg (MvPowerSeries.substAlgHom (R := ℂ) hsubΨ) hr
        simp only [map_mul, MvPowerSeries.substAlgHom_apply, hΨΦ] at this
        have hΨX0 : MvPowerSeries.subst Ψ (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) = ℓ := by
          rw [← hΦℓ, hΨΦ]
        rwa [hΨX0] at this
    · have hβ : β ≠ 0 := hαβ.resolve_left hα
      push Not at hα
      have hℓ_b : ℓ = MvPowerSeries.C β * MvPowerSeries.X 1 := by simp [hℓ_eq, hα]
      rw [hℓ_b]
      have huβ : IsUnit (MvPowerSeries.C β : MvPowerSeries (Fin 2) ℂ) :=
        (IsUnit.mk0 β hβ).map MvPowerSeries.C
      have hassoc : Associated (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ)
          (MvPowerSeries.C β * MvPowerSeries.X 1) :=
        ⟨huβ.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
      refine hassoc.prime ?_
      have hprimeX0 : Prime (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) := by
        refine ⟨fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa using congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h0),
          fun hu ↦ (one_ne_zero (α := ℂ)) (by have := isUnit_iff_ne_zero.mp (hu.map MvPowerSeries.constantCoeff); simp at this),
          fun u v huv ↦ by
            by_contra hnor; push Not at hnor
            exact hnor.2 (by simpa using X0_pow_dvd_mul_of_not_dvd (k := 1) hnor.1 (by simpa using huv))⟩
      refine ⟨fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa using congr_arg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)) h0),
        fun hu ↦ (one_ne_zero (α := ℂ)) (by have := isUnit_iff_ne_zero.mp (hu.map MvPowerSeries.constantCoeff); simp at this),
        fun a b ⟨q, hq⟩ ↦ ?_⟩
      have hd' : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY a * swapXY b :=
        ⟨swapXY q, by rw [← swapXY_mul, hq, swapXY_mul, swapXY_X1]⟩
      rcases hprimeX0.dvd_or_dvd hd' with ⟨r, hr⟩ | ⟨r, hr⟩
      · left; exact ⟨swapXY r, by rw [← swapXY_swapXY a, hr, swapXY_mul, swapXY_X0]⟩
      · right; exact ⟨swapXY r, by rw [← swapXY_swapXY b, hr, swapXY_mul, swapXY_X0]⟩
  have hinj : Function.Injective (fun t : ℂ ↦ Ideal.span {gOf t}) := by
    intro t₁ t₂ hEq
    obtain ⟨u, hu⟩ := Ideal.span_singleton_le_span_singleton.mp hEq.symm.le
    have hrel : f * (u - 1) = (MvPowerSeries.C t₂ - MvPowerSeries.C t₁ * u) * ℓ ^ 4 := by
      dsimp only [gOf] at hu; linear_combination hu.symm
    -- Since `Prime ℓ` and `¬ ℓ ∣ f`, `ℓ ^ 4 ∣ u - 1` by induction on `k ≤ 4`.
    have hdvd_pow : ∀ k : ℕ, ℓ ^ k ∣ f * (u - 1) → ℓ ^ k ∣ (u - 1) := by
      intro k
      induction k with
      | zero => intro _; exact one_dvd _
      | succ k ih =>
        intro hk
        have h1 : ℓ ^ k ∣ f * (u - 1) := dvd_trans (pow_dvd_pow ℓ (Nat.le_succ k)) hk
        rcases ih h1 with ⟨r, hr⟩
        have h2 : ℓ ^ k * (ℓ * 1) ∣ ℓ ^ k * (f * r) := by
          rw [mul_one, ← pow_succ, show ℓ ^ k * (f * r) = f * (ℓ ^ k * r) by ring, ← hr]
          exact hk
        rcases h2 with ⟨w, hw⟩
        have h3 : ℓ ∣ f * r := ⟨w, mul_left_cancel₀ (pow_ne_zero k hℓ_prime.ne_zero)
          (by linear_combination hw)⟩
        rcases (hℓ_prime.dvd_or_dvd h3).resolve_left hℓ_not_dvd_f with ⟨r', hr'⟩
        exact ⟨r', by rw [hr, hr', pow_succ]; ring⟩
    rcases hdvd_pow 4 ⟨MvPowerSeries.C t₂ - MvPowerSeries.C t₁ * u, by linear_combination hrel⟩ with ⟨q, hq⟩
    have hcc_u : MvPowerSeries.constantCoeff u = 1 := by
      have h0 := congr_arg MvPowerSeries.constantCoeff hq
      simp only [map_sub, map_one, map_mul, map_pow, hℓ0, zero_pow (by decide : 4 ≠ 0), zero_mul] at h0
      exact sub_eq_zero.mp h0
    have hfq : f * q = MvPowerSeries.C t₂ - MvPowerSeries.C t₁ * u := by
      apply mul_right_cancel₀ (pow_ne_zero 4 hℓ_prime.ne_zero)
      linear_combination hrel - f * hq
    have hcc := congr_arg MvPowerSeries.constantCoeff hfq
    simp only [map_mul, map_sub, MvPowerSeries.constantCoeff_C, hf0, zero_mul, hcc_u, mul_one] at hcc
    exact (sub_eq_zero.mp hcc.symm).symm
  exact (Set.infinite_range_of_injective hinj) (hMnd.subset (Set.range_subset_iff.mpr hmem))

/-! ### Part 4b.2: One-Nodal Quartic Exclusion via `GL₃(ℂ)` Normalization & Dimca Syzygy -/

/-- Scaling both components of a formal foliation germ by a nonzero constant preserves
non-dicriticality. -/
lemma isNonDicriticalGerm_of_const_mul {A B : MvPowerSeries (Fin 2) ℂ}
    {c : ℂ} (hc : c ≠ 0)
    (hnd : IsNonDicriticalGerm (MvPowerSeries.C c * A) (MvPowerSeries.C c * B)) :
    IsNonDicriticalGerm A B := by
  have hu : IsUnit (MvPowerSeries.C c : MvPowerSeries (Fin 2) ℂ) :=
    (IsUnit.mk0 c hc).map MvPowerSeries.C
  have hsub :
      { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
        ∃ h : MvPowerSeries (Fin 2) ℂ,
          Irreducible h ∧ MvPowerSeries.constantCoeff h = 0 ∧
          h ∣ A * psDeriv 1 h - B * psDeriv 0 h ∧ I = Ideal.span {h} } ⊆
      { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
        ∃ h : MvPowerSeries (Fin 2) ℂ,
          Irreducible h ∧ MvPowerSeries.constantCoeff h = 0 ∧
          h ∣ (MvPowerSeries.C c * A) * psDeriv 1 h - (MvPowerSeries.C c * B) * psDeriv 0 h ∧
          I = Ideal.span {h} } := by
    rintro I ⟨h, hirr, h0, ⟨q, hq⟩, rfl⟩
    refine ⟨h, hirr, h0, ⟨MvPowerSeries.C c * q, ?_⟩, rfl⟩
    linear_combination MvPowerSeries.C c * hq
  exact hnd.subset hsub

/-- Evaluate `Y = 1` in a 3-variable complex polynomial, yielding a polynomial in `(X, Z)`. -/
noncomputable def evalY1 : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, 1, MvPolynomial.X 1]

/-- Homogenize a 2-variable polynomial in `(X, Z)` to degree `N` using `Y = X 1`. -/
private noncomputable def homogY (N : ℕ) (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ e ∈ p.support, MvPolynomial.monomial
    (Finsupp.single (0 : Fin 3) (e 0) +
     Finsupp.single (1 : Fin 3) (N - (e 0 + e 1)) +
     Finsupp.single (2 : Fin 3) (e 1))
    (p.coeff e)

private lemma evalY1_homogY {N : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p.totalDegree ≤ N) : evalY1 (homogY N p) = p := by
  rw [homogY, map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ N := by
    have h1 : Finsupp.sum e (fun _ n ↦ n) ≤ p.totalDegree := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    omega
  rw [MvPolynomial.monomial_eq, map_mul, evalY1]
  simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, Finsupp.add_apply, Finsupp.single_apply]
  simp only [Fin.isValue, ite_true, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ite_false, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]

private lemma homogY_isHomogeneous {N : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p.totalDegree ≤ N) : (homogY N p).IsHomogeneous N := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ N := by
    have h1 : Finsupp.sum e (fun _ n ↦ n) ≤ p.totalDegree := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    omega
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Fin.isValue, ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
  omega

lemma evalY1_eq_zero_of_isHomogeneous_eq {d : ℕ} {P Q : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (heq : evalY1 P = evalY1 Q) :
    P = Q := by
  ext e
  by_cases hd : Finsupp.degree e = d
  · have hcoeff : ∀ (R : MvPolynomial (Fin 3) ℂ), R.IsHomogeneous d →
        (evalY1 R).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 2)) = R.coeff e := by
      intro R hR
      conv_lhs => rw [R.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.monomial_eq, map_mul, evalY1]
        simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_pow, mul_one]
        have hmon : MvPolynomial.C (R.coeff e) * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 2) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 2))
              (R.coeff e) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro e' he' hne
        rw [MvPolynomial.monomial_eq, map_mul, evalY1]
        simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_pow, mul_one]
        have hmon : MvPolynomial.C (R.coeff e') *
              (MvPolynomial.X 0 ^ e' 0 * MvPolynomial.X 1 ^ e' 2) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e' 0) + Finsupp.single 1 (e' 2))
              (R.coeff e') := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [hmon, MvPolynomial.coeff_monomial, if_neg]
        intro hEq
        have h0 : e' 0 = e 0 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          simpa [Finsupp.add_apply, Finsupp.single_apply] using this
        have h2 : e' 2 = e 2 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
          simpa [Finsupp.add_apply, Finsupp.single_apply] using this
        have hdeg' : Finsupp.degree e' = d := by
          rw [Finsupp.degree_eq_weight_one]; exact hR (MvPolynomial.mem_support_iff.mp he')
        have h1 : e' 1 = e 1 := by
          rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
            Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hd hdeg'
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hd hdeg'
          omega
        exact hne (by ext i; fin_cases i <;> assumption)
      · intro he_not
        simp [MvPolynomial.notMem_support_iff.mp he_not]
    rw [← hcoeff P hP, ← hcoeff Q hQ, heq]
  · have hP0 : P.coeff e = 0 := by
      by_contra hne; exact hd (by rw [Finsupp.degree_eq_weight_one]; exact hP hne)
    have hQ0 : Q.coeff e = 0 := by
      by_contra hne; exact hd (by rw [Finsupp.degree_eq_weight_one]; exact hQ hne)
    rw [hP0, hQ0]

lemma irreducible_evalY1_of_nodal_quartic {F : MvPolynomial (Fin 3) ℂ}
    (hF_hom : F.IsHomogeneous 4) (hF_irr : Irreducible F)
    {g : MvPolynomial (Fin 2) ℂ} (hg : ∀ e ∈ g.support, 3 ≤ e 0 + e 1)
    (hF_z1 : evalZ1 F = MvPolynomial.X 0 * MvPolynomial.X 1 + g) :
    Irreducible (evalY1 F) := by
  -- First show `evalY1 F` has the monomial `X 0 * X 1 ^ 2` with coefficient `1`.
  have hcoeff112 : F.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2) = 1 := by
    have h1 := congr_arg (fun q ↦ q.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1))
      hF_z1
    have hg0 : g.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) = 0 := by
      by_contra hne
      have h3 := hg _ (MvPolynomial.mem_support_iff.mpr hne)
      simp [Finsupp.add_apply, Finsupp.single_apply] at h3
    rw [MvPolynomial.coeff_add, hg0, add_zero] at h1
    have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
      rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]; simp [Finsupp.add_apply, Finsupp.single_apply]]
      rw [MvPolynomial.coeff_monomial, if_pos rfl]
    rw [hxy] at h1
    -- Compute `(evalZ1 F).coeff (single 0 1 + single 1 1)` from `F.IsHomogeneous 4`.
    have hev : (evalZ1 F).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) =
        F.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2) := by
      conv_lhs => rw [F.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      set e0 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2
      rw [Finset.sum_eq_single e0]
      · rw [MvPolynomial.monomial_eq]
        simp only [evalZ1, map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
        have hmon : MvPolynomial.C (F.coeff e0) *
              (MvPolynomial.X 0 ^ e0 0 * MvPolynomial.X 1 ^ e0 1) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
              (F.coeff e0) := by
          have he00 : e0 0 = 1 := by simp [e0, Finsupp.add_apply, Finsupp.single_apply]
          have he01 : e0 1 = 1 := by simp [e0, Finsupp.add_apply, Finsupp.single_apply]
          rw [he00, he01, pow_one, pow_one, MvPolynomial.monomial_eq,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
          simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro e he hne
        rw [MvPolynomial.monomial_eq]
        simp only [evalZ1, map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
        have hmon : MvPolynomial.C (F.coeff e) *
              (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1))
              (F.coeff e) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [hmon, MvPolynomial.coeff_monomial, if_neg]
        intro hEq
        have h0 : e 0 = 1 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          simpa [Finsupp.add_apply, Finsupp.single_apply] using this
        have h1' : e 1 = 1 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
          simpa [Finsupp.add_apply, Finsupp.single_apply] using this
        have hw := hF_hom (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hw
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
        have h2 : e 2 = 2 := by omega
        exact hne (by
          ext i; fin_cases i
          · simp [e0, Finsupp.add_apply, Finsupp.single_apply, h0]
          · simp [e0, Finsupp.add_apply, Finsupp.single_apply, h1']
          · simp [e0, Finsupp.add_apply, Finsupp.single_apply, h2])
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [← hev, h1]
  have hevalY1_coeff : (evalY1 F).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2) = 1 := by
    rw [F.as_sum, map_sum, MvPolynomial.coeff_sum]
    set e0 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2
    rw [Finset.sum_eq_single e0]
    · rw [MvPolynomial.monomial_eq, map_mul, evalY1]
      simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_pow, mul_one]
      have hmon : MvPolynomial.C (F.coeff e0) *
            (MvPolynomial.X 0 ^ e0 0 * MvPolynomial.X 1 ^ e0 2) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2)
            (F.coeff e0) := by
        have he00 : e0 0 = 1 := by simp [e0, Finsupp.add_apply, Finsupp.single_apply]
        have he02 : e0 2 = 2 := by simp [e0, Finsupp.add_apply, Finsupp.single_apply]
        rw [he00, he02, pow_one, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [Finsupp.add_apply, Finsupp.single_apply]
      rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl, hcoeff112]
    · intro e he hne
      rw [MvPolynomial.monomial_eq, map_mul, evalY1]
      simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_pow, mul_one]
      have hmon : MvPolynomial.C (F.coeff e) *
            (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 2) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 2))
            (F.coeff e) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp [Finsupp.add_apply, Finsupp.single_apply]
      rw [hmon, MvPolynomial.coeff_monomial, if_neg]
      intro hEq
      have h0 : e 0 = 1 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
        simpa [Finsupp.add_apply, Finsupp.single_apply] using this
      have h2 : e 2 = 2 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
        simpa [Finsupp.add_apply, Finsupp.single_apply] using this
      have hw := hF_hom (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      have h1' : e 1 = 1 := by omega
      exact hne (by
        ext i; fin_cases i
        · simp [e0, Finsupp.add_apply, Finsupp.single_apply, h0]
        · simp [e0, Finsupp.add_apply, Finsupp.single_apply, h1']
        · simp [e0, Finsupp.add_apply, Finsupp.single_apply, h2])
    · intro hnot
      exfalso; exact hnot (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff112]; exact one_ne_zero))
  have hY1_deg : 3 ≤ (evalY1 F).totalDegree := by
    have hmem : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2) ∈ (evalY1 F).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hevalY1_coeff]; exact one_ne_zero)
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
    simp [Finsupp.add_apply, Finsupp.single_apply] at hle
    omega
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, -, hc⟩
    have : (evalY1 F).totalDegree = 0 := by rw [← hc, MvPolynomial.totalDegree_C]
    omega
  · have ha0 : a ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hab
      have := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) hab
      rw [hevalY1_coeff, MvPolynomial.coeff_zero] at this
      exact one_ne_zero this
    have hb0 : b ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hab
      have := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) hab
      rw [hevalY1_coeff, MvPolynomial.coeff_zero] at this
      exact one_ne_zero this
    have hdeg_le : a.totalDegree + b.totalDegree ≤ 4 := by
      have hmul_deg : (a * b).totalDegree = a.totalDegree + b.totalDegree :=
        MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
      rw [← hab] at hmul_deg
      have hY1_le : (evalY1 F).totalDegree ≤ 4 := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun e he ↦ ?_
        -- every monomial in `evalY1 F` comes from a monomial of degree 4 in `F`
        rw [F.as_sum, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
        obtain ⟨e', he', hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
        rw [MvPolynomial.monomial_eq, map_mul, evalY1] at hcne
        simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_pow, mul_one] at hcne
        have hmon : MvPolynomial.C (F.coeff e') *
              (MvPolynomial.X 0 ^ e' 0 * MvPolynomial.X 1 ^ e' 2) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e' 0) + Finsupp.single 1 (e' 2))
              (F.coeff e') := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [hmon, MvPolynomial.coeff_monomial] at hcne
        split_ifs at hcne with hEq
        · subst hEq
          have hw := hF_hom (MvPolynomial.mem_support_iff.mp he')
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true,
            show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false]
          omega
        · exact absurd rfl hcne
      omega
    set A := homogY a.totalDegree a
    set B := homogY b.totalDegree b
    have hA_hom : A.IsHomogeneous a.totalDegree := homogY_isHomogeneous le_rfl
    have hB_hom : B.IsHomogeneous b.totalDegree := homogY_isHomogeneous le_rfl
    set k := 4 - (a.totalDegree + b.totalDegree)
    have hX1k_hom : ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ k).IsHomogeneous k := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).pow k
    have hprod_hom : ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ k * (A * B)).IsHomogeneous 4 := by
      have h := hX1k_hom.mul (hA_hom.mul hB_hom)
      rwa [show k + (a.totalDegree + b.totalDegree) = 4 by omega] at h
    have hF_eq : F = (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ k * (A * B) := by
      apply evalY1_eq_zero_of_isHomogeneous_eq hF_hom hprod_hom
      rw [map_mul, map_pow, map_mul, evalY1_homogY le_rfl, evalY1_homogY le_rfl]
      have hX1 : evalY1 (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) = 1 := by simp [evalY1]
      rw [hX1, one_pow, one_mul, hab]
    have hk0 : k = 0 := by
      by_contra hkne
      have hdvd : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ∣ F := by
        rw [hF_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ hkne) _
      rcases hdvd with ⟨q, hq⟩
      have hX1_nu : ¬ IsUnit (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) := by
        intro hu; rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, -, hc⟩
        have h1 := congr_arg (fun q ↦ q.coeff (Finsupp.single (1 : Fin 3) 1)) hc
        rw [MvPolynomial.coeff_C, if_neg (by intro h0; have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) h0; simp at this),
          MvPolynomial.coeff_X'] at h1
        simp at h1
      have hq_u := (hF_irr.isUnit_or_isUnit hq).resolve_left hX1_nu
      rcases mvPoly_isUnit_iff_C.mp hq_u with ⟨c, hc_u, hqc⟩
      have hc0 : c ≠ 0 := isUnit_iff_ne_zero.mp hc_u
      have hF1 : F.IsHomogeneous 1 := by
        rw [hq, ← hqc, mul_comm]
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3))
      have h41 : (1 : ℕ) = 4 := by
        have hmem : (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2) ∈ F.support :=
          MvPolynomial.mem_support_iff.mpr (by rw [hcoeff112]; exact one_ne_zero)
        have w1 := hF1 (MvPolynomial.mem_support_iff.mp hmem)
        have w4 := hF_hom (MvPolynomial.mem_support_iff.mp hmem)
        exact w1.symm.trans w4
      omega
    rw [hk0, pow_zero, one_mul] at hF_eq
    rcases hF_irr.isUnit_or_isUnit hF_eq with huA | huB
    · left
      have h := huA.map evalY1
      rwa [evalY1_homogY le_rfl] at h
    · right
      have h := huB.map evalY1
      rwa [evalY1_homogY le_rfl] at h

end LogarithmicRigidity
