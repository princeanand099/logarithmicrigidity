/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section6Part1NodalCore

namespace LogarithmicRigidity

open MvPolynomial

private lemma mvPolyToPSAlgHom_X (i : Fin 2) :
    mvPolyToPSAlgHom (MvPolynomial.X i) = MvPowerSeries.X i := by
  ext e
  change (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.X i)
  rw [MvPolynomial.coeff_X, coeff_X_eq]
  simp [eq_comm]

private lemma mvPolyToPSAlgHom_C (c : ℂ) :
    mvPolyToPSAlgHom (MvPolynomial.C c) = MvPowerSeries.C c := by
  ext e
  change (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.C c)
  rw [MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
  simp [eq_comm]

private lemma mvPolyToPSAlgHom_pderiv (i : Fin 2) (p : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPSAlgHom (MvPolynomial.pderiv i p) = psDeriv i (mvPolyToPSAlgHom p) := by
  ext e
  change (MvPolynomial.pderiv i p).coeff e = MvPowerSeries.coeff e (psDeriv i (mvPolyToPowerSeries p))
  rw [MvPolynomial.coeff_pderiv, coeff_psDeriv]
  push_cast
  rw [mul_comm]
  rfl

private lemma aeval_eq_bind₁_ℂ {σ τ : Type*} (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval f P = MvPolynomial.bind₁ f P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.bind₁_X_right]

private lemma evalZ1_monomial (e : Fin 3 →₀ ℕ) (c : ℂ) :
    evalZ1 (MvPolynomial.monomial e c) =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
  rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, map_mul, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]

private lemma evalZ0_monomial (e : Fin 3 →₀ ℕ) (c : ℂ) :
    evalZ0 (MvPolynomial.monomial e c) =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 *
        (0 : MvPolynomial (Fin 2) ℂ) ^ e 2) := by
  rw [MvPolynomial.monomial_eq, map_mul, evalZ0]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, map_mul, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma eval_evalZ1 (P : MvPolynomial (Fin 3) ℂ) (q : Fin 2 → ℂ) :
    MvPolynomial.eval q (evalZ1 P) = MvPolynomial.eval ![q 0, q 1, 1] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [evalZ1]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, ha]
    congr 1
    fin_cases i <;> simp [evalZ1]

private lemma eval_evalZ0 (P : MvPolynomial (Fin 3) ℂ) (q : Fin 2 → ℂ) :
    MvPolynomial.eval q (evalZ0 P) = MvPolynomial.eval ![q 0, q 1, 0] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [evalZ0]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, ha]
    congr 1
    fin_cases i <;> simp [evalZ0]

private lemma bind₁_chartLinearSubst_one (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.bind₁ (chartLinearSubst (1 : Matrix (Fin 3) (Fin 3) ℂ)) P = evalZ1 P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalZ1]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha]; congr 1
    fin_cases i <;> simp [chartLinearSubst, evalZ1, Matrix.one_apply]

private lemma isNonDicriticalGerm_chart1_of_at_001 {m : ℕ} (ω : HomogOneForm m)
    (hnd : ω.IsNonDicriticalAt ![0, 0, 1]) :
    IsNonDicriticalGerm (ω.chartA 1) (ω.chartB 1) := by
  obtain ⟨M, hMdet, hMcol, hMnd⟩ := hnd
  let M' : Matrix (Fin 3) (Fin 3) ℂ := M⁻¹
  have hMM' : M * M' = 1 := Matrix.mul_nonsing_inv M hMdet
  have hM'M : M' * M = 1 := Matrix.nonsing_inv_mul M hMdet
  have hMcol0 : M 0 2 = 0 := hMcol 0
  have hMcol1 : M 1 2 = 0 := hMcol 1
  have hMcol2 : M 2 2 = 1 := hMcol 2
  have hM'col : ∀ i : Fin 3, M' i 2 = ![0, 0, 1] i := by
    have hmul : M'.mulVec (M.mulVec ![0, 0, 1]) = ![0, 0, 1] := by
      rw [Matrix.mulVec_mulVec, hM'M, Matrix.one_mulVec]
    have hM001 : M.mulVec ![0, 0, 1] = ![0, 0, 1] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hMcol0, hMcol1, hMcol2]
    rw [hM001] at hmul
    intro i
    have hi := congr_fun hmul i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  let L0 : MvPowerSeries (Fin 2) ℂ :=
    MvPowerSeries.C (M 0 0) * MvPowerSeries.X 0 + MvPowerSeries.C (M 0 1) * MvPowerSeries.X 1
  let L1 : MvPowerSeries (Fin 2) ℂ :=
    MvPowerSeries.C (M 1 0) * MvPowerSeries.X 0 + MvPowerSeries.C (M 1 1) * MvPowerSeries.X 1
  let U : MvPowerSeries (Fin 2) ℂ :=
    1 + MvPowerSeries.C (M 2 0) * MvPowerSeries.X 0 + MvPowerSeries.C (M 2 1) * MvPowerSeries.X 1
  have hu : IsUnit U := (MvPowerSeries.isUnit_iff_constantCoeff).mpr (by simp [U])
  let Uinv : MvPowerSeries (Fin 2) ℂ := (hu.unit⁻¹ : (MvPowerSeries (Fin 2) ℂ)ˣ)
  have hUU : U * Uinv = 1 := hu.mul_val_inv
  let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![L0 * Uinv, L1 * Uinv]
  let L'0 : MvPowerSeries (Fin 2) ℂ :=
    MvPowerSeries.C (M' 0 0) * MvPowerSeries.X 0 + MvPowerSeries.C (M' 0 1) * MvPowerSeries.X 1
  let L'1 : MvPowerSeries (Fin 2) ℂ :=
    MvPowerSeries.C (M' 1 0) * MvPowerSeries.X 0 + MvPowerSeries.C (M' 1 1) * MvPowerSeries.X 1
  let V : MvPowerSeries (Fin 2) ℂ :=
    1 + MvPowerSeries.C (M' 2 0) * MvPowerSeries.X 0 + MvPowerSeries.C (M' 2 1) * MvPowerSeries.X 1
  have hv : IsUnit V := (MvPowerSeries.isUnit_iff_constantCoeff).mpr (by simp [V])
  let Vinv : MvPowerSeries (Fin 2) ℂ := (hv.unit⁻¹ : (MvPowerSeries (Fin 2) ℂ)ˣ)
  let Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![L'0 * Vinv, L'1 * Vinv]
  have hΦ0 : ∀ j, MvPowerSeries.constantCoeff (Φ j) = 0 := by
    intro j; fin_cases j <;> simp [Φ, L0, L1]
  have hΨ0 : ∀ j, MvPowerSeries.constantCoeff (Ψ j) = 0 := by
    intro j; fin_cases j <;> simp [Ψ, L'0, L'1]
  have hsubΦ : MvPowerSeries.HasSubst Φ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΦ0
  have hsubΨ : MvPowerSeries.HasSubst Ψ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ0
  have hsub_C : ∀ {F : Fin 2 → MvPowerSeries (Fin 2) ℂ} (hF : MvPowerSeries.HasSubst F) (c : ℂ),
      MvPowerSeries.subst F (MvPowerSeries.C c) = MvPowerSeries.C c := fun hF c ↦ by
    rw [← MvPowerSeries.substAlgHom_apply hF]
    exact AlgHom.commutes (MvPowerSeries.substAlgHom hF) c
  have hlin_sub : ∀ (A B : Matrix (Fin 3) (Fin 3) ℂ)
      (hAB : A * B = 1) (hA2 : ∀ i, A i 2 = ![0, 0, 1] i)
      (UA UB UAinv UBinv : MvPowerSeries (Fin 2) ℂ)
      (hUAmul : UA * UAinv = 1) (hUBmul : UBinv * UB = 1)
      (hUA_def : UA = 1 + MvPowerSeries.C (A 2 0) * MvPowerSeries.X 0 +
        MvPowerSeries.C (A 2 1) * MvPowerSeries.X 1)
      (hUB_def : UB = 1 + MvPowerSeries.C (B 2 0) * MvPowerSeries.X 0 +
        MvPowerSeries.C (B 2 1) * MvPowerSeries.X 1)
      (FA FB : Fin 2 → MvPowerSeries (Fin 2) ℂ)
      (hFA_def : FA = ![(MvPowerSeries.C (A 0 0) * MvPowerSeries.X 0 +
          MvPowerSeries.C (A 0 1) * MvPowerSeries.X 1) * UAinv,
        (MvPowerSeries.C (A 1 0) * MvPowerSeries.X 0 +
          MvPowerSeries.C (A 1 1) * MvPowerSeries.X 1) * UAinv])
      (hFB_def : FB = ![(MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
          MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) * UBinv,
        (MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
          MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1) * UBinv])
      (hsubFB : MvPowerSeries.HasSubst FB),
      ∀ j : Fin 2, MvPowerSeries.subst FB (FA j) = MvPowerSeries.X j := by
    intro A B hAB hA2 UA UB UAinv UBinv hUAmul hUBmul hUA_def hUB_def FA FB hFA_def hFB_def hsubFB
    have hmul_entry : ∀ i k : Fin 3,
        A i 0 * B 0 k + A i 1 * B 1 k + A i 2 * B 2 k = (1 : Matrix (Fin 3) (Fin 3) ℂ) i k := by
      intro i k
      have h := congr_fun (congr_fun hAB i) k
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
    have hsubUA : MvPowerSeries.subst FB UA * UB = 1 := by
      rw [hUA_def, ← MvPowerSeries.substAlgHom_apply hsubFB]
      simp only [map_add, map_one, map_mul, MvPowerSeries.substAlgHom_apply,
        hsub_C hsubFB, MvPowerSeries.subst_X hsubFB]
      simp only [hFB_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (1 + MvPowerSeries.C (A 2 0) * ((MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) * UBinv) +
          MvPowerSeries.C (A 2 1) * ((MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1) * UBinv)) * UB =
          UB + MvPowerSeries.C (A 2 0) * (MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) * (UBinv * UB) +
          MvPowerSeries.C (A 2 1) * (MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1) * (UBinv * UB) := by ring
      rw [h1, hUBmul, mul_one, mul_one, hUB_def]
      have hc0 := hmul_entry 2 0
      have hc1 := hmul_entry 2 1
      have hA22 : A 2 2 = 1 := hA2 2
      rw [hA22, one_mul] at hc0 hc1
      simp only [Matrix.one_apply, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        ite_false] at hc0 hc1
      calc (1 + MvPowerSeries.C (B 2 0) * MvPowerSeries.X 0 +
              MvPowerSeries.C (B 2 1) * MvPowerSeries.X 1 +
            MvPowerSeries.C (A 2 0) * (MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
              MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) +
            MvPowerSeries.C (A 2 1) * (MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
              MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1))
          = 1 + MvPowerSeries.C (A 2 0 * B 0 0 + A 2 1 * B 1 0 + B 2 0) * MvPowerSeries.X 0 +
              MvPowerSeries.C (A 2 0 * B 0 1 + A 2 1 * B 1 1 + B 2 1) * MvPowerSeries.X 1 := by
            simp only [map_add, map_mul]; ring
        _ = 1 := by rw [hc0, hc1, map_zero, zero_mul, add_zero, add_zero]
    have hsubUAinv : MvPowerSeries.subst FB UAinv = UB := by
      have h1 : MvPowerSeries.subst FB UA * MvPowerSeries.subst FB UAinv = 1 := by
        rw [← MvPowerSeries.substAlgHom_apply hsubFB, ← MvPowerSeries.substAlgHom_apply hsubFB,
          ← map_mul, hUAmul, map_one]
      calc MvPowerSeries.subst FB UAinv
          = (MvPowerSeries.subst FB UA * UB) * MvPowerSeries.subst FB UAinv := by
            rw [hsubUA, one_mul]
        _ = UB * (MvPowerSeries.subst FB UA * MvPowerSeries.subst FB UAinv) := by ring
        _ = UB := by rw [h1, mul_one]
    intro j
    fin_cases j
    · change MvPowerSeries.subst FB (FA 0) = MvPowerSeries.X 0
      rw [hFA_def, Matrix.cons_val_zero, ← MvPowerSeries.substAlgHom_apply hsubFB]
      simp only [map_mul, map_add, MvPowerSeries.substAlgHom_apply, hsub_C hsubFB,
        MvPowerSeries.subst_X hsubFB, hsubUAinv]
      simp only [hFB_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (MvPowerSeries.C (A 0 0) * ((MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) * UBinv) +
          MvPowerSeries.C (A 0 1) * ((MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1) * UBinv)) * UB =
          (MvPowerSeries.C (A 0 0) * (MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) +
          MvPowerSeries.C (A 0 1) * (MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1)) * (UBinv * UB) := by ring
      rw [h1, hUBmul, mul_one]
      have hc0 := hmul_entry 0 0
      have hc1 := hmul_entry 0 1
      have hA02 : A 0 2 = 0 := hA2 0
      rw [hA02, zero_mul, add_zero] at hc0 hc1
      simp only [Matrix.one_apply, ite_true, show (0 : Fin 3) ≠ 1 by decide, ite_false] at hc0 hc1
      calc (MvPowerSeries.C (A 0 0) * (MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
              MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) +
            MvPowerSeries.C (A 0 1) * (MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
              MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1))
          = MvPowerSeries.C (A 0 0 * B 0 0 + A 0 1 * B 1 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (A 0 0 * B 0 1 + A 0 1 * B 1 1) * MvPowerSeries.X 1 := by
            simp only [map_add, map_mul]; ring
        _ = MvPowerSeries.X 0 := by rw [hc0, hc1, map_one, map_zero, one_mul, zero_mul, add_zero]
    · change MvPowerSeries.subst FB (FA 1) = MvPowerSeries.X 1
      rw [hFA_def, Matrix.cons_val_one, ← MvPowerSeries.substAlgHom_apply hsubFB]
      simp only [map_mul, map_add, MvPowerSeries.substAlgHom_apply, hsub_C hsubFB,
        MvPowerSeries.subst_X hsubFB, hsubUAinv]
      simp only [hFB_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (MvPowerSeries.C (A 1 0) * ((MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) * UBinv) +
          MvPowerSeries.C (A 1 1) * ((MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1) * UBinv)) * UB =
          (MvPowerSeries.C (A 1 0) * (MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) +
          MvPowerSeries.C (A 1 1) * (MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1)) * (UBinv * UB) := by ring
      rw [h1, hUBmul, mul_one]
      have hc0 := hmul_entry 1 0
      have hc1 := hmul_entry 1 1
      have hA12 : A 1 2 = 0 := hA2 1
      rw [hA12, zero_mul, add_zero] at hc0 hc1
      simp only [Matrix.one_apply, ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false] at hc0 hc1
      calc (MvPowerSeries.C (A 1 0) * (MvPowerSeries.C (B 0 0) * MvPowerSeries.X 0 +
              MvPowerSeries.C (B 0 1) * MvPowerSeries.X 1) +
            MvPowerSeries.C (A 1 1) * (MvPowerSeries.C (B 1 0) * MvPowerSeries.X 0 +
              MvPowerSeries.C (B 1 1) * MvPowerSeries.X 1))
          = MvPowerSeries.C (A 1 0 * B 0 0 + A 1 1 * B 1 0) * MvPowerSeries.X 0 +
            MvPowerSeries.C (A 1 0 * B 0 1 + A 1 1 * B 1 1) * MvPowerSeries.X 1 := by
            simp only [map_add, map_mul]; ring
        _ = MvPowerSeries.X 1 := by rw [hc0, hc1, map_one, map_zero, zero_mul, one_mul, zero_add]
  have hΨΦ : ∀ j, MvPowerSeries.subst Ψ (Φ j) = MvPowerSeries.X j :=
    hlin_sub M M' hMM' hMcol U V Uinv Vinv hUU hv.val_inv_mul rfl rfl Φ Ψ rfl rfl hsubΨ
  have hΦΨ : ∀ j, MvPowerSeries.subst Φ (Ψ j) = MvPowerSeries.X j :=
    hlin_sub M' M hM'M hM'col V U Vinv Uinv hv.mul_val_inv hu.val_inv_mul rfl rfl Ψ Φ rfl rfl hsubΦ
  refine isNonDicriticalGerm_of_equiv Φ Ψ hΦ0 hΨ0 hΨΦ hΦΨ (ω.chartA 1) (ω.chartB 1) ?_
  refine isNonDicriticalGerm_of_unit_mul (hu.pow (m + 2)) ?_
  have hchart_hom : ∀ (P : MvPolynomial (Fin 3) ℂ) (k : ℕ), P.IsHomogeneous k →
      U ^ k * MvPowerSeries.subst Φ (mvPolyToPowerSeries (evalZ1 P)) =
        mvPolyToPowerSeries (MvPolynomial.bind₁ (chartLinearSubst M) P) := by
    intro P k hPk
    have hps_sum : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 2) ℂ),
        mvPolyToPowerSeries (∑ x ∈ s, f x) = ∑ x ∈ s, mvPolyToPowerSeries (f x) :=
      fun s f ↦ map_sum mvPolyToPSAlgHom f s
    rw [P.as_sum, map_sum, map_sum, hps_sum, hps_sum,
      show MvPowerSeries.subst Φ (∑ x ∈ P.support, mvPolyToPowerSeries (evalZ1 (MvPolynomial.monomial x (P.coeff x)))) =
        ∑ x ∈ P.support, MvPowerSeries.subst Φ (mvPolyToPowerSeries (evalZ1 (MvPolynomial.monomial x (P.coeff x)))) from
        map_sum (MvPowerSeries.substAlgHom hsubΦ) _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hw := hPk (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hw
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
    rw [evalZ1_monomial]
    have hch : mvPolyToPowerSeries (MvPolynomial.bind₁ (chartLinearSubst M) (MvPolynomial.monomial e (P.coeff e))) =
        MvPowerSeries.C (P.coeff e) * (L0 ^ e 0 * L1 ^ e 1 * U ^ e 2) := by
      rw [MvPolynomial.monomial_eq, map_mul, show mvPolyToPowerSeries _ = mvPolyToPSAlgHom _ from rfl,
        map_mul, MvPolynomial.bind₁_C_right, mvPolyToPSAlgHom_C,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        map_mul, map_mul, map_pow, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow, map_pow,
        MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
      have h0 : mvPolyToPSAlgHom (chartLinearSubst M 0) = L0 := by
        simp [chartLinearSubst, L0, hMcol0, mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X]
      have h1 : mvPolyToPSAlgHom (chartLinearSubst M 1) = L1 := by
        simp [chartLinearSubst, L1, hMcol1, mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X]
      have h2 : mvPolyToPSAlgHom (chartLinearSubst M 2) = U := by
        simp only [chartLinearSubst, U, hMcol2, map_add, map_mul, mvPolyToPSAlgHom_C,
          mvPolyToPSAlgHom_X, map_one]; ring
      rw [h0, h1, h2]
    rw [hch]
    rw [show mvPolyToPowerSeries (MvPolynomial.C (P.coeff e) * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1)) =
      MvPowerSeries.C (P.coeff e) * (MvPowerSeries.X 0 ^ e 0 * MvPowerSeries.X 1 ^ e 1) by
        rw [show mvPolyToPowerSeries _ = mvPolyToPSAlgHom _ from rfl, map_mul, map_mul, map_pow,
          map_pow, mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X, mvPolyToPSAlgHom_X]]
    rw [← MvPowerSeries.substAlgHom_apply hsubΦ]
    simp only [map_mul, map_pow, MvPowerSeries.substAlgHom_apply, hsub_C hsubΦ,
      MvPowerSeries.subst_X hsubΦ]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [← hw, pow_add, pow_add]
    have hU0 : U ^ e 0 * Uinv ^ e 0 = 1 := by rw [← mul_pow, hUU, one_pow]
    have hU1 : U ^ e 1 * Uinv ^ e 1 = 1 := by rw [← mul_pow, hUU, one_pow]
    calc U ^ e 0 * U ^ e 1 * U ^ e 2 *
          (MvPowerSeries.C (P.coeff e) * (L0 ^ e 0 * Uinv ^ e 0 * (L1 ^ e 1 * Uinv ^ e 1)))
        = MvPowerSeries.C (P.coeff e) *
          (L0 ^ e 0 * (U ^ e 0 * Uinv ^ e 0) * (L1 ^ e 1 * (U ^ e 1 * Uinv ^ e 1)) * U ^ e 2) := by
            ring
      _ = MvPowerSeries.C (P.coeff e) * (L0 ^ e 0 * L1 ^ e 1 * U ^ e 2) := by
            rw [hU0, hU1, mul_one, mul_one]
  have hA1 : ω.chartA 1 = mvPolyToPowerSeries (evalZ1 ω.A) := by
    simp [HomogOneForm.chartA, bind₁_chartLinearSubst_one]
  have hB1 : ω.chartB 1 = mvPolyToPowerSeries (evalZ1 ω.B) := by
    simp [HomogOneForm.chartB, bind₁_chartLinearSubst_one]
  set AM := mvPolyToPowerSeries (MvPolynomial.bind₁ (chartLinearSubst M) ω.A)
  set BM := mvPolyToPowerSeries (MvPolynomial.bind₁ (chartLinearSubst M) ω.B)
  set CM := mvPolyToPowerSeries (MvPolynomial.bind₁ (chartLinearSubst M) ω.C)
  have hAM : U ^ (m + 1) * MvPowerSeries.subst Φ (ω.chartA 1) = AM := by
    rw [hA1]; exact hchart_hom ω.A (m + 1) ω.homA
  have hBM : U ^ (m + 1) * MvPowerSeries.subst Φ (ω.chartB 1) = BM := by
    rw [hB1]; exact hchart_hom ω.B (m + 1) ω.homB
  have heulerM : L0 * AM + L1 * BM + U * CM = 0 := by
    have h0 := congr_arg (fun q ↦ mvPolyToPSAlgHom (MvPolynomial.bind₁ (chartLinearSubst M) q)) ω.euler
    simp only [map_zero, map_add, map_mul, MvPolynomial.bind₁_X_right] at h0
    have hX0 : mvPolyToPSAlgHom (chartLinearSubst M 0) = L0 := by
      simp [chartLinearSubst, L0, hMcol0, mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X]
    have hX1 : mvPolyToPSAlgHom (chartLinearSubst M 1) = L1 := by
      simp [chartLinearSubst, L1, hMcol1, mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X]
    have hX2 : mvPolyToPSAlgHom (chartLinearSubst M 2) = U := by
      simp only [chartLinearSubst, U, hMcol2, map_add, map_mul, mvPolyToPSAlgHom_C,
        mvPolyToPSAlgHom_X, map_one]; ring
    rw [hX0, hX1, hX2] at h0
    exact h0
  have hdUinv : ∀ k : Fin 2, U * psDeriv k Uinv = -(psDeriv k U) * Uinv := by
    intro k
    have h0 := congr_arg (psDeriv k) hUU
    rw [psDeriv_mul, psDeriv_one] at h0
    linear_combination h0
  have hdΦ : ∀ (k j : Fin 2),
      U ^ 2 * psDeriv k (Φ j) =
        U * MvPowerSeries.C (M j.castSucc k.castSucc) -
          (if j = 0 then L0 else L1) * MvPowerSeries.C (M 2 k.castSucc) := by
    intro k j
    have hdU : psDeriv k U = MvPowerSeries.C (M 2 k.castSucc) := by
      fin_cases k <;> simp [U, psDeriv_add, psDeriv_one, psDeriv_C_mul, psDeriv_X]
    fin_cases j
    · change U ^ 2 * psDeriv k (Φ 0) =
        U * MvPowerSeries.C (M 0 k.castSucc) -
          (if (0 : Fin 2) = 0 then L0 else L1) * MvPowerSeries.C (M 2 k.castSucc)
      simp only [Φ, Matrix.cons_val_zero, psDeriv_mul, ite_true]
      have hdL : psDeriv k L0 = MvPowerSeries.C (M 0 k.castSucc) := by
        fin_cases k <;> simp [L0, psDeriv_add, psDeriv_C_mul, psDeriv_X]
      rw [hdL]
      calc U ^ 2 * (MvPowerSeries.C (M 0 k.castSucc) * Uinv + L0 * psDeriv k Uinv)
          = U * MvPowerSeries.C (M 0 k.castSucc) * (U * Uinv) + U * L0 * (U * psDeriv k Uinv) := by
            ring
        _ = U * MvPowerSeries.C (M 0 k.castSucc) - L0 * psDeriv k U * (U * Uinv) := by
            rw [hUU, mul_one, hdUinv k]; ring
        _ = U * MvPowerSeries.C (M 0 k.castSucc) - L0 * MvPowerSeries.C (M 2 k.castSucc) := by
            rw [hUU, mul_one, hdU]
    · change U ^ 2 * psDeriv k (Φ 1) =
        U * MvPowerSeries.C (M 1 k.castSucc) -
          (if (1 : Fin 2) = 0 then L0 else L1) * MvPowerSeries.C (M 2 k.castSucc)
      simp only [Φ, Matrix.cons_val_one, psDeriv_mul, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      have hdL : psDeriv k L1 = MvPowerSeries.C (M 1 k.castSucc) := by
        fin_cases k <;> simp [L1, psDeriv_add, psDeriv_C_mul, psDeriv_X]
      rw [hdL]
      calc U ^ 2 * (MvPowerSeries.C (M 1 k.castSucc) * Uinv + L1 * psDeriv k Uinv)
          = U * MvPowerSeries.C (M 1 k.castSucc) * (U * Uinv) + U * L1 * (U * psDeriv k Uinv) := by
            ring
        _ = U * MvPowerSeries.C (M 1 k.castSucc) - L1 * psDeriv k U * (U * Uinv) := by
            rw [hUU, mul_one, hdUinv k]; ring
        _ = U * MvPowerSeries.C (M 1 k.castSucc) - L1 * MvPowerSeries.C (M 2 k.castSucc) := by
            rw [hUU, mul_one, hdU]
  have hpullA : U ^ (m + 2) * (psDeriv 0 (Φ 0) * MvPowerSeries.subst Φ (ω.chartA 1) +
      psDeriv 0 (Φ 1) * MvPowerSeries.subst Φ (ω.chartB 1)) = ω.chartA M := by
    apply hu.mul_left_cancel
    have hpow : U * U ^ (m + 2) = U ^ 2 * U ^ (m + 1) := by ring
    calc U * (U ^ (m + 2) * (psDeriv 0 (Φ 0) * MvPowerSeries.subst Φ (ω.chartA 1) +
            psDeriv 0 (Φ 1) * MvPowerSeries.subst Φ (ω.chartB 1)))
        = (U ^ 2 * psDeriv 0 (Φ 0)) * (U ^ (m + 1) * MvPowerSeries.subst Φ (ω.chartA 1)) +
          (U ^ 2 * psDeriv 0 (Φ 1)) * (U ^ (m + 1) * MvPowerSeries.subst Φ (ω.chartB 1)) := by
            linear_combination (psDeriv 0 (Φ 0) * MvPowerSeries.subst Φ (ω.chartA 1) +
              psDeriv 0 (Φ 1) * MvPowerSeries.subst Φ (ω.chartB 1)) * hpow
      _ = (U * MvPowerSeries.C (M 0 0) - L0 * MvPowerSeries.C (M 2 0)) * AM +
          (U * MvPowerSeries.C (M 1 0) - L1 * MvPowerSeries.C (M 2 0)) * BM := by
            rw [hdΦ 0 0, hdΦ 0 1, hAM, hBM]; simp
      _ = U * (MvPowerSeries.C (M 0 0) * AM + MvPowerSeries.C (M 1 0) * BM +
            MvPowerSeries.C (M 2 0) * CM) := by
            linear_combination -MvPowerSeries.C (M 2 0) * heulerM
      _ = U * ω.chartA M := by
            congr 1
            unfold HomogOneForm.chartA
            rw [show mvPolyToPowerSeries _ = mvPolyToPSAlgHom _ from rfl]
            simp only [map_add, map_mul, mvPolyToPSAlgHom_C, aeval_eq_bind₁_ℂ]; rfl
  have hpullB : U ^ (m + 2) * (psDeriv 1 (Φ 0) * MvPowerSeries.subst Φ (ω.chartA 1) +
      psDeriv 1 (Φ 1) * MvPowerSeries.subst Φ (ω.chartB 1)) = ω.chartB M := by
    apply hu.mul_left_cancel
    have hpow : U * U ^ (m + 2) = U ^ 2 * U ^ (m + 1) := by ring
    calc U * (U ^ (m + 2) * (psDeriv 1 (Φ 0) * MvPowerSeries.subst Φ (ω.chartA 1) +
            psDeriv 1 (Φ 1) * MvPowerSeries.subst Φ (ω.chartB 1)))
        = (U ^ 2 * psDeriv 1 (Φ 0)) * (U ^ (m + 1) * MvPowerSeries.subst Φ (ω.chartA 1)) +
          (U ^ 2 * psDeriv 1 (Φ 1)) * (U ^ (m + 1) * MvPowerSeries.subst Φ (ω.chartB 1)) := by
            linear_combination (psDeriv 1 (Φ 0) * MvPowerSeries.subst Φ (ω.chartA 1) +
              psDeriv 1 (Φ 1) * MvPowerSeries.subst Φ (ω.chartB 1)) * hpow
      _ = (U * MvPowerSeries.C (M 0 1) - L0 * MvPowerSeries.C (M 2 1)) * AM +
          (U * MvPowerSeries.C (M 1 1) - L1 * MvPowerSeries.C (M 2 1)) * BM := by
            rw [hdΦ 1 0, hdΦ 1 1, hAM, hBM]; simp
      _ = U * (MvPowerSeries.C (M 0 1) * AM + MvPowerSeries.C (M 1 1) * BM +
            MvPowerSeries.C (M 2 1) * CM) := by
            linear_combination -MvPowerSeries.C (M 2 1) * heulerM
      _ = U * ω.chartB M := by
            congr 1
            unfold HomogOneForm.chartB
            rw [show mvPolyToPowerSeries _ = mvPolyToPSAlgHom _ from rfl]
            simp only [map_add, map_mul, mvPolyToPSAlgHom_C, aeval_eq_bind₁_ℂ]; rfl
  rw [hpullA, hpullB]
  exact hMnd

-- Multi-step projective shear, resultant elimination, and local nodal germ reduction.
set_option maxHeartbeats 1600000 in
theorem one_nodal_quartic_normalized_not_nondicritical
    (ω : HomogOneForm 3) (hω_sat : ω.IsSaturated)
    (F : MvPolynomial (Fin 3) ℂ) (hF_hom : F.IsHomogeneous 4) (hF_irr : Irreducible F)
    (g : MvPolynomial (Fin 2) ℂ) (hg : ∀ e ∈ g.support, 3 ≤ e 0 + e 1)
    (hF_z1 : evalZ1 F = MvPolynomial.X 0 * MvPolynomial.X 1 + g)
    (huniq : ∀ q : Fin 3 → ℂ, q ≠ 0 →
      MvPolynomial.eval q (MvPolynomial.pderiv 0 F) = 0 →
      MvPolynomial.eval q (MvPolynomial.pderiv 1 F) = 0 →
      MvPolynomial.eval q (MvPolynomial.pderiv 2 F) = 0 →
      q 0 = 0 ∧ q 1 = 0)
    (hinv : ω.IsInvariantCurve F)
    (hnd : ω.IsNonDicriticalCurve F) : False := by
  classical
  -- Step 1: Choose `β : ℂ` so that after `Z ↦ Z + β Y` we have
  -- `evalZ0 (pderiv 1 F') ≠ 0` and `IsRelPrime (evalZ0 (pderiv 0 F')) (evalZ0 (pderiv 1 F'))`.
  set fY := evalY1 F
  set gY := evalY1 (MvPolynomial.pderiv 0 F)
  have hfY_irr : Irreducible fY := irreducible_evalY1_of_nodal_quartic hF_hom hF_irr hg hF_z1
  have hgY_eq : gY = MvPolynomial.pderiv 0 fY := by
    suffices ∀ P : MvPolynomial (Fin 3) ℂ,
        evalY1 (MvPolynomial.pderiv 0 P) = MvPolynomial.pderiv 0 (evalY1 P) from this F
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [evalY1]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz]; simp only [smul_eq_mul, map_mul, hp]
      fin_cases i <;>
        simp [evalY1, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]
  -- `gY ≠ 0` because `fY` has monomial `X 0 * X 1 ^ 2`.
  have hgY_ne : gY ≠ 0 := by
    intro h0
    have hX0_zero : MvPolynomial.pderiv 0 fY = 0 := by rw [← hgY_eq, h0]
    -- Show `evalZ1 (pderiv 0 F) = X 1 + pderiv 0 g`, which evaluates to `1` at `X = 0, Y = 1`?
    -- Better: compute `coeff (single 1 2) (pderiv 0 fY) = 1`.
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
      have hev : (evalZ1 F).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) =
          F.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2) := by
        conv_lhs => rw [F.as_sum]
        rw [map_sum, MvPolynomial.coeff_sum]
        set e0 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2
        rw [Finset.sum_eq_single e0]
        · rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
          simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            one_pow, mul_one]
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
          rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
          simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            one_pow, mul_one]
          have hmon : MvPolynomial.C (F.coeff e) *
                (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) =
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1))
                (F.coeff e) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_two]
            simp [Finsupp.add_apply, Finsupp.single_apply]
          rw [hmon, MvPolynomial.coeff_monomial, if_neg]
          intro hEq
          have h0' : e 0 = 1 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
            simpa [Finsupp.add_apply, Finsupp.single_apply] using this
          have h1' : e 1 = 1 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
            simpa [Finsupp.add_apply, Finsupp.single_apply] using this
          have hw := hF_hom (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          have h2' : e 2 = 2 := by omega
          exact hne (by
            ext i; fin_cases i
            · simp [e0, Finsupp.add_apply, Finsupp.single_apply, h0']
            · simp [e0, Finsupp.add_apply, Finsupp.single_apply, h1']
            · simp [e0, Finsupp.add_apply, Finsupp.single_apply, h2'])
        · intro hnot
          rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, map_zero]; rfl
      rw [← hev, h1]
    have hpd0_c : (MvPolynomial.pderiv 0 F).coeff (Finsupp.single 1 1 + Finsupp.single 2 2) = 1 := by
      rw [MvPolynomial.coeff_pderiv]
      have hadd : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 2 + Finsupp.single 0 1 =
          Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2 := by abel
      rw [hadd, hcoeff112]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hpd0_hom : (MvPolynomial.pderiv 0 F).IsHomogeneous 3 := fun e he ↦ by
      rw [MvPolynomial.coeff_pderiv] at he
      have hne : F.coeff (e + Finsupp.single 0 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
      have hw := hF_hom hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hw ⊢
      simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
        ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, ite_false] at hw ⊢
      omega
    have hzero : MvPolynomial.pderiv 0 F = 0 := by
      apply evalY1_eq_zero_of_isHomogeneous_eq hpd0_hom (MvPolynomial.isHomogeneous_zero _ _ 3)
      rw [map_zero]; exact h0
    rw [hzero, MvPolynomial.coeff_zero] at hpd0_c
    exact one_ne_zero hpd0_c.symm
  -- `gY.totalDegree < fY.totalDegree`, so `¬ fY ∣ gY` and `1 ≤ gY.totalDegree`.
  have hgY_deg_lt : gY.totalDegree < fY.totalDegree := by
    rw [hgY_eq]
    have hfY_pos : 0 < fY.totalDegree := by
      by_contra h0
      push Not at h0
      have hle : fY.totalDegree = 0 := Nat.eq_zero_of_le_zero h0
      have hc : fY = MvPolynomial.C (fY.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hle
      exact hgY_ne (by rw [hgY_eq, hc, MvPolynomial.pderiv_C])
    rw [MvPolynomial.totalDegree]
    refine (Finset.sup_lt_iff hfY_pos).mpr fun e he ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
    have hne : fY.coeff (e + Finsupp.single 0 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle ⊢
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false] at hle
    omega
  have hfY_not_dvd_gY : ¬ (fY ∣ gY) := by
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hgY_ne hq
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hfY_irr.ne_zero hq0
    rw [← hq] at hdeg
    omega
  -- Common roots of `fY` and `gY` have cardinality at most `fY.totalDegree * gY.totalDegree`
  -- (or `0` if `gY` is a nonzero constant).
  have hbad_pair_finite : Set.Finite
      { β : ℂ | ∃ u : ℂ, MvPolynomial.eval ![u, β] fY = 0 ∧ MvPolynomial.eval ![u, β] gY = 0 } := by
    by_cases hgY_deg : 1 ≤ gY.totalDegree
    · by_contra hinf
      rw [Set.not_finite] at hinf
      set N := fY.totalDegree * gY.totalDegree + 1
      obtain ⟨B, hB_sub, hB_card⟩ := hinf.exists_subset_card_eq N
      have hchoose : ∀ β : ℂ, β ∈ B →
          ∃ u : ℂ, MvPolynomial.eval ![u, β] fY = 0 ∧ MvPolynomial.eval ![u, β] gY = 0 :=
        fun β hβ ↦ hB_sub hβ
      choose u hu using hchoose
      let S : Finset (ℂ × ℂ) := B.attach.image (fun x ↦ (u x.1 x.2, x.1))
      have hS_card : S.card = N := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
          have : a.1 = b.1 := congr_arg Prod.snd hab
          exact Subtype.ext this), Finset.card_attach, hB_card]
      have hle := bezout_weighted_count_le hfY_irr hgY_ne hfY_not_dvd_gY
        (by omega : 1 ≤ fY.totalDegree) hgY_deg S ∅ (Finset.empty_subset _)
        (fun p hp ↦ by
          rcases Finset.mem_image.mp hp with ⟨x, -, rfl⟩
          exact hu x.1 x.2)
        (fun _ hx ↦ (Finset.notMem_empty _ hx).elim)
      simp only [Finset.card_empty, add_zero, hS_card] at hle
      omega
    · -- `gY.totalDegree = 0` and `gY ≠ 0`, so `gY` is a nonzero constant and has NO roots.
      have h0 : gY.totalDegree = 0 := by omega
      have hc : gY = MvPolynomial.C (gY.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hcne : gY.coeff 0 ≠ 0 := by intro h; exact hgY_ne (by rw [hc, h, map_zero])
      have hempty : { β : ℂ | ∃ u : ℂ, MvPolynomial.eval ![u, β] fY = 0 ∧
          MvPolynomial.eval ![u, β] gY = 0 } = ∅ := by
        ext β; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro u _; rw [hc, MvPolynomial.eval_C]; exact hcne
      rw [hempty]; exact Set.finite_empty
  -- Also `F(0, 1, β) = 0` has only finitely many solutions `β : ℂ` (since `X 0 ∤ F`).
  let p01 : Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C ![0, 1, Polynomial.X] F
  have hp01_eval : ∀ β : ℂ, p01.eval β = MvPolynomial.eval ![0, 1, β] F := by
    intro β
    dsimp only [p01]
    suffices ∀ P : MvPolynomial (Fin 3) ℂ,
        Polynomial.eval β (MvPolynomial.eval₂Hom Polynomial.C ![0, 1, Polynomial.X] P) =
          MvPolynomial.eval ![0, 1, β] P from this F
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, Polynomial.eval_mul, map_mul, ha]; congr 1
      fin_cases i <;> simp
  have hp01_ne : p01 ≠ 0 := by
    intro h0
    -- If `F(0, 1, β) = 0` for all `β`, then `X 0 ∣ F`, contradicting `Irreducible F`.
    have hF_0yz : ∀ y z : ℂ, MvPolynomial.eval ![0, y, z] F = 0 := by
      intro y z
      by_cases hy : y = 0
      · subst hy
        -- `F(0, 0, z) = z^4 * F(0, 0, 1) = z^4 * (evalZ1 F)(0, 0) = 0`
        have h001 : MvPolynomial.eval ![0, 0, 1] F = 0 := by
          have hev : MvPolynomial.eval ![0, 0, 1] F = MvPolynomial.eval ![0, 0] (evalZ1 F) :=
            (eval_evalZ1 F ![0, 0]).symm
          rw [hev, hF_z1, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
          rw [g.as_sum, map_sum]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have h3 := hg e he
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          by_cases h0' : e 0 = 0
          · have h1' : e 1 ≠ 0 := by omega
            simp [h0', zero_pow h1']
          · simp [zero_pow h0']
        have hsc := eval_smul_of_isHomogeneous hF_hom z ![0, 0, 1]
        simpa [Pi.smul_apply, smul_eq_mul, h001] using hsc
      · have hsc := eval_smul_of_isHomogeneous hF_hom y ![0, 1, z / y]
        have hval : MvPolynomial.eval ![0, 1, z / y] F = 0 := by
          rw [← hp01_eval, h0, Polynomial.eval_zero]
        have hvec : y • (![0, 1, z / y] : Fin 3 → ℂ) = ![0, y, z] := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hy]
        rw [hvec, hval, mul_zero] at hsc; exact hsc
    -- Hence `MvPolynomial.eval₂Hom MvPolynomial.C ![0, X 0, X 1] F = 0`, so `X 0 ∣ F`.
    have hX0_dvd : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ∣ F := by
      have hcoeff0 : ∀ e : Fin 3 →₀ ℕ, e 0 = 0 → F.coeff e = 0 := by
        -- Evaluate `Q(Y, Z) = F(0, Y, Z)` at all `(y, z) ∈ ℂ²`.
        set Q : MvPolynomial (Fin 2) ℂ :=
          MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 0, MvPolynomial.X 1] F
        have hQ0 : Q = 0 := by
          apply MvPolynomial.funext
          intro v
          have h2 : MvPolynomial.eval v Q = MvPolynomial.eval ![0, v 0, v 1] F := by
            dsimp only [Q]
            suffices ∀ P : MvPolynomial (Fin 3) ℂ,
                MvPolynomial.eval v (MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 0, MvPolynomial.X 1] P) =
                  MvPolynomial.eval ![0, v 0, v 1] P from this F
            intro P
            induction P using MvPolynomial.induction_on with
            | C a => simp
            | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
            | mul_X a i ha =>
              rw [map_mul, map_mul, map_mul, ha]; congr 1
              fin_cases i <;> simp
          rw [h2, hF_0yz, map_zero]
        intro e he0
        have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2)))
          hQ0
        change Q.coeff _ = 0 at hc
        dsimp only [Q] at hc
        rw [F.as_sum, map_sum, MvPolynomial.coeff_sum] at hc
        rw [Finset.sum_eq_single e] at hc
        · rw [MvPolynomial.monomial_eq, map_mul] at hc
          simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, he0, pow_zero, one_mul] at hc
          have hmon : MvPolynomial.C (F.coeff e) *
                (MvPolynomial.X 0 ^ e 1 * MvPolynomial.X 1 ^ e 2) =
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single 1 (e 2))
                (F.coeff e) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_two]
            simp [Finsupp.add_apply, Finsupp.single_apply]
          rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl] at hc
          exact hc
        · intro e' he' hne
          rw [MvPolynomial.monomial_eq, map_mul]
          simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          by_cases h0' : e' 0 = 0
          · rw [h0', pow_zero, one_mul]
            have hmon : MvPolynomial.C (F.coeff e') *
                  (MvPolynomial.X 0 ^ e' 1 * MvPolynomial.X 1 ^ e' 2) =
                MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e' 1) + Finsupp.single 1 (e' 2))
                  (F.coeff e') := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_two]
              simp [Finsupp.add_apply, Finsupp.single_apply]
            rw [hmon, MvPolynomial.coeff_monomial, if_neg]
            intro hEq
            have h1' : e' 1 = e 1 := by
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
              simpa [Finsupp.add_apply, Finsupp.single_apply] using this
            have h2' : e' 2 = e 2 := by
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
              simpa [Finsupp.add_apply, Finsupp.single_apply] using this
            exact hne (by ext i; fin_cases i <;> simp [h0', he0, h1', h2'])
          · simp [zero_pow h0']
        · intro hnot
          rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, map_zero]; rfl
      refine ⟨∑ e ∈ F.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (F.coeff e), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [F.as_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he0 : 1 ≤ e 0 := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        (MvPolynomial.mem_support_iff.mp he) (hcoeff0 e h0)
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congr_arg₂ (fun e c ↦ MvPolynomial.monomial e c) ?_ rfl
      ext i; fin_cases i
      · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; omega
      · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    rcases hX0_dvd with ⟨q, hq⟩
    have hX0_nu : ¬ IsUnit (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) := by
      intro hu; rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, -, hc⟩
      have h1 := congr_arg (fun q ↦ q.coeff (Finsupp.single (0 : Fin 3) 1)) hc
      rw [MvPolynomial.coeff_C, if_neg (by intro h0; have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h0; simp at this),
        MvPolynomial.coeff_X, if_pos rfl] at h1
      exact one_ne_zero h1.symm
    have hq_u := (hF_irr.isUnit_or_isUnit hq).resolve_left hX0_nu
    rcases mvPoly_isUnit_iff_C.mp hq_u with ⟨c, -, hqc⟩
    have hF1 : F.IsHomogeneous 1 := by
      rw [hq, ← hqc, mul_comm]
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3))
    have hneF : F ≠ 0 := hF_irr.ne_zero
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hneF
    have h14 : (1 : ℕ) = 4 := (hF1 (MvPolynomial.mem_support_iff.mp he)).symm.trans
      (hF_hom (MvPolynomial.mem_support_iff.mp he))
    omega
  -- Collect all finitely many bad `β ∈ ℂ`.
  set badSet : Set ℂ :=
    { β : ℂ | ∃ u : ℂ, MvPolynomial.eval ![u, β] fY = 0 ∧ MvPolynomial.eval ![u, β] gY = 0 } ∪
    { β : ℂ | p01.eval β = 0 } ∪
    { β : ℂ | MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 2 F) ≠ 0 ∧
      MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 1 F) +
        β * MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 2 F) = 0 }
  have hbad_fin : badSet.Finite := by
    refine (hbad_pair_finite.union ?_).union ?_
    · exact (p01.roots.toFinset.finite_toSet).subset fun β hβ ↦ by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp01_ne,
          Polynomial.IsRoot.def]
        exact hβ
    · refine (Set.finite_singleton (-MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 1 F) /
        MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 2 F))).subset fun β ⟨h2, heq⟩ ↦ ?_
      simp only [Set.mem_singleton_iff]
      field_simp [h2]
      linear_combination heq
  obtain ⟨β, hβ_not⟩ := Set.Infinite.nonempty ((Set.infinite_univ (α := ℂ)).diff hbad_fin)
  have hβ_pair : ∀ u : ℂ, ¬ (MvPolynomial.eval ![u, β] fY = 0 ∧ MvPolynomial.eval ![u, β] gY = 0) :=
    fun u hu ↦ hβ_not.2 (Or.inl (Or.inl ⟨u, hu⟩))
  have hβ_p01 : MvPolynomial.eval ![0, 1, β] F ≠ 0 := by
    rw [← hp01_eval]; exact fun h0 ↦ hβ_not.2 (Or.inl (Or.inr h0))
  have hβ_100 : MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 2 F) ≠ 0 →
      MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 1 F) +
        β * MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 2 F) ≠ 0 :=
    fun h2 h0 ↦ hβ_not.2 (Or.inr ⟨h2, h0⟩)
  -- Step 2: Apply the `GL₃(ℂ)` matrix `M : (X, Y, Z) ↦ (X, Y, Z + β Y)`.
  let M : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![0, β, 1]]
  have hM_det : M.det = 1 := by
    rw [Matrix.det_fin_three]; simp [M]
  have hM_unit : IsUnit M.det := by rw [hM_det]; exact isUnit_one
  set F' := linAlgHom3 M F
  set ω' := pullbackForm M ω
  have hF'_hom : F'.IsHomogeneous 4 := isHomogeneous_linAlgHom3 M hF_hom
  have hF'_irr : Irreducible F' := by
    let Minv : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![0, -β, 1]]
    have hMM : M * Minv = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [M, Minv]
    have hMM' : Minv * M = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [M, Minv]
    let e : MvPolynomial (Fin 3) ℂ ≃+* MvPolynomial (Fin 3) ℂ :=
      { toFun := linAlgHom3 M
        invFun := linAlgHom3 Minv
        left_inv := fun P ↦ by
          have := AlgHom.congr_fun (linAlgHom3_comp M Minv) P
          rw [hMM, linAlgHom3_one] at this; simpa using this
        right_inv := fun P ↦ by
          have := AlgHom.congr_fun (linAlgHom3_comp Minv M) P
          rw [hMM', linAlgHom3_one] at this; simpa using this
        map_mul' := map_mul (linAlgHom3 M)
        map_add' := map_add (linAlgHom3 M) }
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF_irr
  have hω'_sat : ω'.IsSaturated := pullbackForm_isSaturated hM_unit hω_sat
  have hnd' : ω'.IsNonDicriticalCurve F' := pullbackForm_isNonDicriticalCurve hM_unit hnd
  have hinv' : ω'.IsInvariantCurve F' := hnd'.2.2.1
  -- Chain rule for `pderiv` of `F' = linAlgHom3 M F`.
  have hpderiv_F' : ∀ q : Fin 3 → ℂ,
      MvPolynomial.eval q (MvPolynomial.pderiv 0 F') =
        MvPolynomial.eval (M.mulVec q) (MvPolynomial.pderiv 0 F) ∧
      MvPolynomial.eval q (MvPolynomial.pderiv 1 F') =
        MvPolynomial.eval (M.mulVec q) (MvPolynomial.pderiv 1 F) +
        β * MvPolynomial.eval (M.mulVec q) (MvPolynomial.pderiv 2 F) ∧
      MvPolynomial.eval q (MvPolynomial.pderiv 2 F') =
        MvPolynomial.eval (M.mulVec q) (MvPolynomial.pderiv 2 F) := by
    intro q
    refine ⟨?_, ?_, ?_⟩
    · rw [pderiv_linAlgHom3, map_sum, Fin.sum_univ_three]
      simp only [map_mul, MvPolynomial.eval_C, eval_linAlgHom3]
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero]
    · rw [pderiv_linAlgHom3, map_sum, Fin.sum_univ_three]
      simp only [map_mul, MvPolynomial.eval_C, eval_linAlgHom3]
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, zero_add]
    · rw [pderiv_linAlgHom3, map_sum, Fin.sum_univ_three]
      simp only [map_mul, MvPolynomial.eval_C, eval_linAlgHom3]
      simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero, zero_add]
  -- Unique singular point of `F'` is still `[0 : 0 : 1]`.
  have huniq' : ∀ q : Fin 3 → ℂ, q ≠ 0 →
      MvPolynomial.eval q (MvPolynomial.pderiv 0 F') = 0 →
      MvPolynomial.eval q (MvPolynomial.pderiv 1 F') = 0 →
      MvPolynomial.eval q (MvPolynomial.pderiv 2 F') = 0 →
      q 0 = 0 ∧ q 1 = 0 := by
    intro q hq0 h0 h1 h2
    obtain ⟨e0, e1, e2⟩ := hpderiv_F' q
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    have h1' : MvPolynomial.eval (M.mulVec q) (MvPolynomial.pderiv 1 F) = 0 := by
      rw [h2, mul_zero, add_zero] at h1; exact h1
    have hMq0 : M.mulVec q ≠ 0 := by
      intro hzero
      apply hq0
      ext i; fin_cases i
      · have := congr_fun hzero 0; simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      · have := congr_fun hzero 1; simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      · have h0' := congr_fun hzero 1; have h2' := congr_fun hzero 2
        simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0' h2'
        rw [h0', mul_zero, zero_add] at h2'; exact h2'
    have hres := huniq (M.mulVec q) hMq0 h0 h1' h2
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hres
  -- `evalZ1 F' = X 0 * X 1 + g'` with `∀ e ∈ g'.support, 3 ≤ e 0 + e 1`.
  let g' : MvPolynomial (Fin 2) ℂ := evalZ1 F' - MvPolynomial.X 0 * MvPolynomial.X 1
  have hF'_z1 : evalZ1 F' = MvPolynomial.X 0 * MvPolynomial.X 1 + g' := by ring
  have hg' : ∀ e ∈ g'.support, 3 ≤ e 0 + e 1 := by
    -- Express `evalZ1 F'` as `F(X, Y, 1 + β Y)` via `F(X, Y, Z) = X Y Z^2 + ...`
    -- Every monomial `e` of `F'` with `e 0 + e 1 ≤ 2` has `F'.coeff e = F.coeff e`
    -- except `e = (0, 1, 3)` (which has `e 0 + e 1 = 1`? No! `F` has NO monomials with `e 0 + e 1 ≤ 1`
    -- and only `X Y Z^2` with `e 0 + e 1 = 2`!).
    have hF_low : ∀ e ∈ F.support, 2 ≤ e 0 + e 1 := by
      intro e he
      have hne := MvPolynomial.mem_support_iff.mp he
      have hw := hF_hom hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      have hev : (evalZ1 F).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = F.coeff e := by
        conv_lhs => rw [F.as_sum]
        rw [map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
          simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            one_pow, mul_one]
          have hmon : MvPolynomial.C (F.coeff e) *
                (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) =
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1))
                (F.coeff e) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_two]
            simp [Finsupp.add_apply, Finsupp.single_apply]
          rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro e' he' hne'
          rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
          simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            one_pow, mul_one]
          have hmon : MvPolynomial.C (F.coeff e') *
                (MvPolynomial.X 0 ^ e' 0 * MvPolynomial.X 1 ^ e' 1) =
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e' 0) + Finsupp.single 1 (e' 1))
                (F.coeff e') := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_two]
            simp [Finsupp.add_apply, Finsupp.single_apply]
          rw [hmon, MvPolynomial.coeff_monomial, if_neg]
          intro hEq
          have h0' : e' 0 = e 0 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
            simpa [Finsupp.add_apply, Finsupp.single_apply] using this
          have h1' : e' 1 = e 1 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
            simpa [Finsupp.add_apply, Finsupp.single_apply] using this
          have hw' := hF_hom (MvPolynomial.mem_support_iff.mp he')
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hw'
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw'
          have h2' : e' 2 = e 2 := by omega
          exact hne' (by ext i; fin_cases i <;> assumption)
        · intro hnot; exact absurd he hnot
      rw [hF_z1] at hev
      by_contra hlt
      push Not at hlt
      have hg0 : g.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = 0 := by
        by_contra hgn
        have h3 := hg _ (MvPolynomial.mem_support_iff.mpr hgn)
        simp [Finsupp.add_apply, Finsupp.single_apply] at h3
        omega
      have hxy0 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff
          (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = 0 := by
        rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_two]; simp [Finsupp.add_apply, Finsupp.single_apply]]
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro hEq
        have h0' := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
        have h1' := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
        simp [Finsupp.add_apply, Finsupp.single_apply] at h0' h1'
        omega
      rw [MvPolynomial.coeff_add, hxy0, hg0, add_zero] at hev
      exact hne hev.symm
    -- Now compute `evalZ1 F' = ∑ e ∈ F.support, C (F.coeff e) * X 0 ^ e 0 * X 1 ^ e 1 * (1 + β X 1) ^ e 2`.
    have hevalZ1_F' : evalZ1 F' =
        ∑ e ∈ F.support, MvPolynomial.C (F.coeff e) *
          (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 *
            (1 + MvPolynomial.C β * MvPolynomial.X 1) ^ e 2) := by
      have hcomp : evalZ1 F' = MvPolynomial.eval₂Hom MvPolynomial.C
          ![MvPolynomial.X 0, MvPolynomial.X 1, 1 + MvPolynomial.C β * MvPolynomial.X 1] F := by
        suffices ∀ P : MvPolynomial (Fin 3) ℂ,
            evalZ1 (linAlgHom3 M P) = MvPolynomial.eval₂Hom MvPolynomial.C
              ![MvPolynomial.X 0, MvPolynomial.X 1, 1 + MvPolynomial.C β * MvPolynomial.X 1] P from
          this F
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp [linAlgHom3, evalZ1]
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, hp]; congr 1
          fin_cases i <;> simp [linAlgHom3, linSubst3, evalZ1, M, Fin.sum_univ_three, add_comm]
      rw [hcomp]
      conv_lhs => rw [F.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul]
      simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    -- Every term in `evalZ1 F' - evalZ1 F` has `e 0 + e 1 ≥ 3`:
    -- `(1 + β Y)^k - 1` is divisible by `Y` (so increases `e 1` by ≥ 1 on top of `e 0 + e 1 ≥ 2`)!
    have hdiff_high : ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 < 3 →
        (evalZ1 F' - evalZ1 F).coeff e = 0 := by
      intro e he3
      have hevalZ1_F : evalZ1 F =
          ∑ e ∈ F.support, MvPolynomial.C (F.coeff e) *
            (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
        conv_lhs => rw [F.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
        simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_pow, mul_one]
      rw [hevalZ1_F', hevalZ1_F, ← Finset.sum_sub_distrib, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun e' he' ↦ ?_
      have h2 := hF_low e' he'
      have hsub_eq : (MvPolynomial.C (F.coeff e') : MvPolynomial (Fin 2) ℂ) *
            (MvPolynomial.X 0 ^ e' 0 * MvPolynomial.X 1 ^ e' 1 *
              (1 + MvPolynomial.C β * MvPolynomial.X 1) ^ e' 2) -
          MvPolynomial.C (F.coeff e') *
            (MvPolynomial.X 0 ^ e' 0 * MvPolynomial.X 1 ^ e' 1) =
          MvPolynomial.C (F.coeff e') *
            (MvPolynomial.X 0 ^ e' 0 * MvPolynomial.X 1 ^ e' 1 *
              ((1 + MvPolynomial.C β * MvPolynomial.X 1) ^ e' 2 - 1)) := by ring
      rw [hsub_eq]
      -- `X 1 ∣ (1 + β X 1)^k - 1`
      have hdvdY : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∣
          ((1 + MvPolynomial.C β * MvPolynomial.X 1) ^ e' 2 - 1) := by
        have h1 : ((1 + MvPolynomial.C β * MvPolynomial.X 1) - 1) ∣
            ((1 + MvPolynomial.C β * MvPolynomial.X 1) ^ e' 2 - 1 ^ e' 2) :=
          sub_dvd_pow_sub_pow _ _ _
        rw [one_pow, add_sub_cancel_left] at h1
        exact dvd_trans (dvd_mul_left _ _) h1
      rcases hdvdY with ⟨q, hq⟩
      rw [hq]
      have hmul_mon : MvPolynomial.C (F.coeff e') *
            (MvPolynomial.X 0 ^ e' 0 * MvPolynomial.X 1 ^ e' 1 * (MvPolynomial.X 1 * q)) =
          MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) (e' 0) + Finsupp.single 1 (e' 1 + 1)) (F.coeff e') * q := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true,
          show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false,
          add_zero, zero_add, pow_succ]
        ring
      rw [hmul_mon, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_monomial, if_neg, zero_mul]
      intro hEq
      have h0' : x.1 0 = e' 0 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
        simpa [Finsupp.add_apply, Finsupp.single_apply] using this.symm
      have h1' : x.1 1 = e' 1 + 1 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
        simpa [Finsupp.add_apply, Finsupp.single_apply] using this.symm
      have hx0 : x.1 0 + x.2 0 = e 0 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx; simpa [Finsupp.add_apply] using this
      have hx1 : x.1 1 + x.2 1 = e 1 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx; simpa [Finsupp.add_apply] using this
      omega
    intro e he
    by_contra hlt
    push Not at hlt
    have h1 := hdiff_high e hlt
    have hg0 : g.coeff e = 0 := by
      by_contra hne; exact absurd (hg e (MvPolynomial.mem_support_iff.mpr hne)) (by omega)
    have hg'eq : g' = (evalZ1 F' - evalZ1 F) + g := by dsimp only [g']; rw [hF_z1]; ring
    rw [MvPolynomial.mem_support_iff, hg'eq, MvPolynomial.coeff_add, h1, hg0, add_zero] at he
    exact he rfl
  -- Verify `hFY0'_ne : evalZ0 (pderiv 1 F') ≠ 0`.
  have hFY0'_ne : evalZ0 (MvPolynomial.pderiv 1 F') ≠ 0 := by
    intro h0
    have hev0 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 1 F') = 0 := by
      have h2 : MvPolynomial.eval ![0, 1] (evalZ0 (MvPolynomial.pderiv 1 F')) =
          MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 1 F') :=
        eval_evalZ0 (MvPolynomial.pderiv 1 F') ![0, 1]
      rw [← h2, h0, map_zero]
    have heuler := prop_5_1_euler_homogeneous F' 4 hF'_hom
    have h4 := congr_arg (MvPolynomial.eval ![0, 1, 0]) heuler
    simp only [map_sum, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul,
      zero_add, add_zero, hev0, map_natCast] at h4
    have hF'010 : MvPolynomial.eval ![0, 1, 0] F' = MvPolynomial.eval ![0, 1, β] F := by
      have hmv : M.mulVec ![0, 1, 0] = ![0, 1, β] := by
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [eval_linAlgHom3, hmv]
    rw [hF'010] at h4
    exact hβ_p01 ((mul_eq_zero.mp h4.symm).resolve_left (by norm_num))
  -- Verify `hcop0' : IsRelPrime (evalZ0 (pderiv 0 F')) (evalZ0 (pderiv 1 F'))`.
  have hcop0' : IsRelPrime (evalZ0 (MvPolynomial.pderiv 0 F'))
      (evalZ0 (MvPolynomial.pderiv 1 F')) := by
    set A0 := evalZ0 (MvPolynomial.pderiv 0 F')
    set B0 := evalZ0 (MvPolynomial.pderiv 1 F')
    have hpd_hom : ∀ i : Fin 3, (MvPolynomial.pderiv i F').IsHomogeneous 3 := fun i e he ↦ by
      rw [MvPolynomial.coeff_pderiv] at he
      have hne : F'.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
      have hw := hF'_hom hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hw ⊢
      simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw ⊢
      fin_cases i <;> simp at hw ⊢ <;> omega
    have hB0_hom : B0.IsHomogeneous 3 := by
      have hsub : evalZ0 (MvPolynomial.pderiv 1 F') =
          ∑ e ∈ (MvPolynomial.pderiv 1 F').support,
            if e 2 = 0 then MvPolynomial.monomial
              (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1))
              ((MvPolynomial.pderiv 1 F').coeff e)
            else 0 := by
        conv_lhs => rw [(MvPolynomial.pderiv 1 F').as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [MvPolynomial.monomial_eq, map_mul, evalZ0]
        simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        by_cases h2 : e 2 = 0
        · rw [if_pos h2, h2, pow_zero, mul_one, MvPolynomial.monomial_eq,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
          simp [Finsupp.add_apply, Finsupp.single_apply]
        · rw [if_neg h2, zero_pow h2, mul_zero, mul_zero]
      rw [show B0 = evalZ0 (MvPolynomial.pderiv 1 F') from rfl, hsub]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
      split_ifs with h2
      · refine MvPolynomial.isHomogeneous_monomial _ ?_
        have hw := hpd_hom 1 (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hw
        rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx), Fin.sum_univ_two]
        simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
          Fin.isValue, ite_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
          ite_false] at hw ⊢
        omega
      · exact MvPolynomial.isHomogeneous_zero _ _ 3
    intro q hqA hqB
    by_contra hq_nu
    have hq_hom : ∃ k, q.IsHomogeneous k :=
      isHomogeneous_of_dvd_homogeneous hB0_hom hFY0'_ne hqB
    rcases hq_hom with ⟨k, hqk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      have hq_ne : q ≠ 0 := fun h0 ↦ hFY0'_ne (by rcases hqB with ⟨r, hr⟩; rw [h0, zero_mul] at hr; exact hr)
      have hqC : q = MvPolynomial.C (q.coeff 0) := by
        ext e
        by_cases he : e = 0
        · subst he; simp
        · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
          by_contra hne
          have hw := hqk hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          exact he (by ext i; fin_cases i <;> simp <;> omega)
      have hcne : q.coeff 0 ≠ 0 := fun h0 ↦ hq_ne (by rw [hqC, h0, map_zero])
      exact hq_nu (by rw [hqC]; exact (IsUnit.mk0 _ hcne).map MvPolynomial.C)
    obtain ⟨vx, vy, hvxy, hv_q⟩ := exists_nonzero_root_homog2 hk_pos q hqk
    let v : Fin 2 → ℂ := ![vx, vy]
    have hv_ne : v ≠ 0 := by
      intro h0
      rcases hvxy with hx | hy
      · exact hx (congr_fun h0 0)
      · exact hy (congr_fun h0 1)
    have hv_A0 : MvPolynomial.eval v A0 = 0 := by
      rcases hqA with ⟨r, hr⟩; rw [hr, map_mul, hv_q, zero_mul]
    have hv_B0 : MvPolynomial.eval v B0 = 0 := by
      rcases hqB with ⟨r, hr⟩; rw [hr, map_mul, hv_q, zero_mul]
    have hev_Z0 : ∀ P : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.eval v (evalZ0 P) = MvPolynomial.eval ![v 0, v 1, 0] P := fun P ↦
      eval_evalZ0 P v
    rw [hev_Z0] at hv_A0 hv_B0
    obtain ⟨e0, e1, e2⟩ := hpderiv_F' ![v 0, v 1, 0]
    rw [e0] at hv_A0; rw [e1] at hv_B0
    have hMv : M.mulVec ![v 0, v 1, 0] = ![v 0, v 1, β * v 1] := by
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hMv] at hv_A0 hv_B0
    -- Also `F(v 0, v 1, β * v 1) = F'(v 0, v 1, 0) = 0` by Euler's identity.
    have hv_F : MvPolynomial.eval ![v 0, v 1, β * v 1] F = 0 := by
      have heuler := prop_5_1_euler_homogeneous F' 4 hF'_hom
      have h4 := congr_arg (MvPolynomial.eval ![v 0, v 1, 0]) heuler
      simp only [map_sum, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, map_natCast] at h4
      rw [e0, e1, hMv, hv_A0, hv_B0, mul_zero, mul_zero, add_zero] at h4
      have hF'v : MvPolynomial.eval ![v 0, v 1, 0] F' = MvPolynomial.eval ![v 0, v 1, β * v 1] F := by
        rw [eval_linAlgHom3, hMv]
      rw [hF'v] at h4
      exact (mul_eq_zero.mp h4.symm).resolve_left (by norm_num)
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0; exact hv_ne (by ext i; fin_cases i <;> assumption)
      rw [hv1, mul_zero] at hv_A0 hv_B0
      have hvec : ![v 0, (0 : ℂ), 0] = v 0 • (![1, 0, 0] : Fin 3 → ℂ) := by
        ext i; fin_cases i <;> simp
      rw [hvec] at hv_A0 hv_B0
      have hpdF_hom : ∀ i : Fin 3, (MvPolynomial.pderiv i F).IsHomogeneous 3 := fun i e he ↦ by
        rw [MvPolynomial.coeff_pderiv] at he
        have hne : F.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
        have hw := hF_hom hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hw ⊢
        simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw ⊢
        fin_cases i <;> simp at hw ⊢ <;> omega
      rw [eval_smul_of_isHomogeneous (hpdF_hom 0)] at hv_A0
      rw [eval_smul_of_isHomogeneous (hpdF_hom 1), eval_smul_of_isHomogeneous (hpdF_hom 2)] at hv_B0
      have hA100 : MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 0 F) = 0 :=
        (mul_eq_zero.mp hv_A0).resolve_left (pow_ne_zero 3 hv0)
      have hB100 : MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 1 F) +
          β * MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 2 F) = 0 := by
        have h1 : v 0 ^ 3 * (MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 1 F) +
            β * MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 2 F)) = 0 := by
          linear_combination hv_B0
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hv0)
      by_cases hZ100 : MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 2 F) = 0
      · have hY100 : MvPolynomial.eval ![1, 0, 0] (MvPolynomial.pderiv 1 F) = 0 := by
          rw [hZ100, mul_zero, add_zero] at hB100; exact hB100
        have h100_ne : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := by
          intro h0; exact one_ne_zero (congr_fun h0 0)
        have hres := huniq ![1, 0, 0] h100_ne hA100 hY100 hZ100
        exact one_ne_zero hres.1
      · exact hβ_100 hZ100 hB100
    · -- `v 1 ≠ 0`: set `u = v 0 / v 1`, contradicting `hβ_pair u`.
      set u := v 0 / v 1
      have hvec : ![v 0, v 1, β * v 1] = v 1 • (![u, 1, β] : Fin 3 → ℂ) := by
        ext i; fin_cases i <;> simp [u, mul_div_cancel₀ _ hv1, mul_comm]
      rw [hvec, eval_smul_of_isHomogeneous hF_hom] at hv_F
      have hpd0F_hom : (MvPolynomial.pderiv 0 F).IsHomogeneous 3 := fun e he ↦ by
        rw [MvPolynomial.coeff_pderiv] at he
        have hne : F.coeff (e + Finsupp.single 0 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
        have hw := hF_hom hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hw ⊢
        simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
          ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, ite_false] at hw ⊢
        omega
      rw [hvec, eval_smul_of_isHomogeneous hpd0F_hom] at hv_A0
      have hFu : MvPolynomial.eval ![u, 1, β] F = 0 :=
        (mul_eq_zero.mp hv_F).resolve_left (pow_ne_zero 4 hv1)
      have hFXu : MvPolynomial.eval ![u, 1, β] (MvPolynomial.pderiv 0 F) = 0 :=
        (mul_eq_zero.mp hv_A0).resolve_left (pow_ne_zero 3 hv1)
      have hev_Y1 : ∀ P : MvPolynomial (Fin 3) ℂ,
          MvPolynomial.eval ![u, β] (evalY1 P) = MvPolynomial.eval ![u, 1, β] P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp [evalY1]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, map_mul, map_mul, ha]; congr 1
          fin_cases i <;> simp [evalY1]
      exact hβ_pair u ⟨by rw [hev_Y1]; exact hFu, by rw [hev_Y1]; exact hFXu⟩
  -- Step 3: Extract homogeneous degree-3 Jacobian syzygy `(P₁', P₂', P₃')` for `(ω', F')`.
  obtain ⟨V₁, V₂, V₃, hVform⟩ := prop_5_1_euler_kernel_surj ω'.A ω'.B ω'.C ω'.euler
  have hsyz_corr := prop_5_1_syzygy_correspondence F' 4 (by omega) hF'_hom hF'_irr.ne_zero
  have hV_id := hsyz_corr.1 V₁ V₂ V₃
  have hA_eq : ω'.A = (formOfSyzygy V₁ V₂ V₃).1 := (congr_arg Prod.fst hVform).symm
  have hB_eq : ω'.B = (formOfSyzygy V₁ V₂ V₃).2.1 := (congr_arg (fun t ↦ t.2.1) hVform).symm
  have hC_eq : ω'.C = (formOfSyzygy V₁ V₂ V₃).2.2 := (congr_arg (fun t ↦ t.2.2) hVform).symm
  set S := V₁ * MvPolynomial.pderiv 0 F' + V₂ * MvPolynomial.pderiv 1 F' +
    V₃ * MvPolynomial.pderiv 2 F'
  have hF'_dvd_X2S : F' ∣ MvPolynomial.X 2 * S := by
    rcases hinv'.2.2 with ⟨q, hq⟩
    refine ⟨q + ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * V₃, ?_⟩
    have h1 := hV_id.2.1
    rw [← hA_eq, ← hB_eq] at h1
    linear_combination -h1 + hq
  have hF'_not_dvd_X2 : ¬ F' ∣ MvPolynomial.X 2 := by
    rintro ⟨q, hq⟩
    have hq_hom : ∃ k, q.IsHomogeneous k :=
      isHomogeneous_of_dvd_homogeneous (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
        (MvPolynomial.X_ne_zero 2) ⟨F', by rw [mul_comm]; exact hq⟩
    rcases hq_hom with ⟨k, hqk⟩
    have hmul_hom : (F' * q).IsHomogeneous (4 + k) := hF'_hom.mul hqk
    have heq_deg : 4 + k = 1 := by
      have he0 : (Finsupp.single (2 : Fin 3) 1) ∈ (F' * q).support := by
        rw [← hq]; simp [MvPolynomial.X]
      have hw := hmul_hom (MvPolynomial.mem_support_iff.mp he0)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hw.symm
    omega
  have hF'_prime : Prime F' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF'_irr
  have hF'_dvd_S : F' ∣ S := (hF'_prime.dvd_or_dvd hF'_dvd_X2S).resolve_left hF'_not_dvd_X2
  rcases hF'_dvd_S with ⟨K, hK⟩
  dsimp only [S] at hK
  obtain ⟨P₁, P₂, P₃, hPsyz, hPform⟩ := hsyz_corr.2.2 V₁ V₂ V₃ K (hK.trans (mul_comm F' K))
  have hPform' : formOfSyzygy P₁ P₂ P₃ = (ω'.A, ω'.B, ω'.C) := hPform.trans hVform
  let P₁' := MvPolynomial.homogeneousComponent 3 P₁
  let P₂' := MvPolynomial.homogeneousComponent 3 P₂
  let P₃' := MvPolynomial.homogeneousComponent 3 P₃
  have hP₁'_hom : P₁'.IsHomogeneous 3 := MvPolynomial.homogeneousComponent_isHomogeneous 3 P₁
  have hP₂'_hom : P₂'.IsHomogeneous 3 := MvPolynomial.homogeneousComponent_isHomogeneous 3 P₂
  have hP₃'_hom : P₃'.IsHomogeneous 3 := MvPolynomial.homogeneousComponent_isHomogeneous 3 P₃
  have hpd_hom : ∀ i : Fin 3, (MvPolynomial.pderiv i F').IsHomogeneous 3 := fun i e he ↦ by
    rw [MvPolynomial.coeff_pderiv] at he
    have hne : F'.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have hw := hF'_hom hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Fin.sum_univ_three] at hw ⊢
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
  have hP'_syz : IsJacobianSyzygy F' P₁' P₂' P₃' := by
    have h6 := congr_arg (MvPolynomial.homogeneousComponent 6) hPsyz
    simp only [map_add, map_zero] at h6
    rw [show (6 : ℕ) = 3 + 3 by omega, hhc_mul_hom 3 3 P₁ _ (hpd_hom 0),
      hhc_mul_hom 3 3 P₂ _ (hpd_hom 1), hhc_mul_hom 3 3 P₃ _ (hpd_hom 2)] at h6
    exact h6
  have hP'_form : formOfSyzygy P₁' P₂' P₃' = (ω'.A, ω'.B, ω'.C) := by
    have hX_hom : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      fun i ↦ MvPolynomial.isHomogeneous_X ℂ i
    have hhc_A := congr_arg (MvPolynomial.homogeneousComponent 4)
      (congr_arg Prod.fst hPform')
    have hhc_B := congr_arg (MvPolynomial.homogeneousComponent 4)
      (congr_arg (fun t ↦ t.2.1) hPform')
    have hhc_C := congr_arg (MvPolynomial.homogeneousComponent 4)
      (congr_arg (fun t ↦ t.2.2) hPform')
    simp only [formOfSyzygy, map_sub] at hhc_A hhc_B hhc_C
    rw [show (4 : ℕ) = 3 + 1 by omega] at hhc_A hhc_B hhc_C
    have hmul_comm : ∀ (i : Fin 3) (P : MvPolynomial (Fin 3) ℂ),
        MvPolynomial.homogeneousComponent (3 + 1) (P * MvPolynomial.X i) =
          MvPolynomial.homogeneousComponent 3 P * MvPolynomial.X i := by
      intro i P; exact hhc_mul_hom 3 1 P _ (hX_hom i)
    have hhc_self : ∀ {P : MvPolynomial (Fin 3) ℂ}, P.IsHomogeneous 4 →
        MvPolynomial.homogeneousComponent (3 + 1) P = P := by
      intro P hP
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h
      · rfl
      · symm
        by_contra hne
        apply h
        rw [Finsupp.degree_eq_weight_one]
        exact hP hne
    rw [hmul_comm, hmul_comm, hhc_self ω'.homA] at hhc_A
    rw [hmul_comm, hmul_comm, hhc_self ω'.homB] at hhc_B
    rw [hmul_comm, hmul_comm, hhc_self ω'.homC] at hhc_C
    exact Prod.ext hhc_A (Prod.ext hhc_B hhc_C)
  -- Step 4: Apply `nodal_quartic_syzygy_koszul` + `formOfSyzygy_of_koszul_quartic`.
  have hV' : ∀ q : Fin 2 → ℂ,
      MvPolynomial.eval q (evalZ1 (MvPolynomial.pderiv 0 F')) = 0 →
      MvPolynomial.eval q (evalZ1 (MvPolynomial.pderiv 1 F')) = 0 →
      MvPolynomial.eval q (evalZ1 (MvPolynomial.pderiv 2 F')) = 0 →
      q 0 = 0 ∧ q 1 = 0 := by
    intro q h0 h1 h2
    have hev : ∀ P : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.eval q (evalZ1 P) = MvPolynomial.eval ![q 0, q 1, 1] P := fun P ↦
      eval_evalZ1 P q
    rw [hev] at h0 h1 h2
    have hq_ne : (![q 0, q 1, 1] : Fin 3 → ℂ) ≠ 0 := fun hz ↦ one_ne_zero (congr_fun hz 2)
    simpa using huniq' ![q 0, q 1, 1] hq_ne h0 h1 h2
  -- Show `evalZ1 (pderiv 0 F') - X 1 ∈ (X 0, X 1)^2` and `evalZ1 (pderiv 1 F') - X 0 ∈ (X 0, X 1)^2`.
  have hpderiv_evalZ1 : ∀ i : Fin 2,
      evalZ1 (MvPolynomial.pderiv i.castSucc F') = MvPolynomial.pderiv i (evalZ1 F') := by
    intro i
    suffices ∀ P : MvPolynomial (Fin 3) ℂ,
        evalZ1 (MvPolynomial.pderiv i.castSucc P) = MvPolynomial.pderiv i (evalZ1 P) from this F'
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [evalZ1]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz]; simp only [smul_eq_mul, map_mul, hp]
      fin_cases i <;> fin_cases j <;>
        simp [evalZ1, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]
  have hmem_sq : ∀ p : MvPolynomial (Fin 2) ℂ, (∀ e ∈ p.support, 2 ≤ e 0 + e 1) →
      p ∈ (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) ^ 2 := by
    intro p hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun e he ↦ ?_
    have h2 := hp e he
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    set I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
    have hX0I : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ∈ I :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hX1I : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∈ I :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hprod_mem : MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 ∈ I ^ 2 := by
      by_cases h0 : 2 ≤ e 0
      · have hsq : MvPolynomial.X 0 ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hX0I 2
        have hrew : MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 =
            (MvPolynomial.X 0 ^ (e 0 - 2) * MvPolynomial.X 1 ^ e 1) * MvPolynomial.X 0 ^ 2 := by
          rw [show e 0 = (e 0 - 2) + 2 by omega, pow_add]; ring
        rw [hrew]; exact Ideal.mul_mem_left _ _ hsq
      · by_cases h1 : 2 ≤ e 1
        · have hsq : MvPolynomial.X 1 ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hX1I 2
          have hrew : MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 =
              (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ (e 1 - 2)) * MvPolynomial.X 1 ^ 2 := by
            rw [show e 1 = (e 1 - 2) + 2 by omega, pow_add]; ring
          rw [hrew]; exact Ideal.mul_mem_left _ _ hsq
        · have he0 : e 0 = 1 := by omega
          have he1 : e 1 = 1 := by omega
          rw [he0, he1, pow_one, pow_one, sq]
          exact Ideal.mul_mem_mul hX0I hX1I
    exact Ideal.mul_mem_left _ _ hprod_mem
  have hfx_lin : evalZ1 (MvPolynomial.pderiv 0 F') - MvPolynomial.X 1 ∈
      (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) ^ 2 := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, hpderiv_evalZ1 0, hF'_z1,
      map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, add_sub_cancel_left]
    refine hmem_sq _ fun e he ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
    have hne : g'.coeff (e + Finsupp.single 0 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have h3 := hg' _ (MvPolynomial.mem_support_iff.mpr hne)
    simp [Finsupp.add_apply, Finsupp.single_apply] at h3
    omega
  have hfy_lin : evalZ1 (MvPolynomial.pderiv 1 F') - MvPolynomial.X 0 ∈
      (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) ^ 2 := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, hpderiv_evalZ1 1, hF'_z1,
      map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, add_sub_cancel_left]
    refine hmem_sq _ fun e he ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
    have hne : g'.coeff (e + Finsupp.single 1 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have h3 := hg' _ (MvPolynomial.mem_support_iff.mpr hne)
    simp [Finsupp.add_apply, Finsupp.single_apply] at h3
    omega
  obtain ⟨c, d, e, hP1, hP2, hP3⟩ :=
    nodal_quartic_syzygy_koszul hF'_hom hP₁'_hom hP₂'_hom hP₃'_hom hP'_syz hV'
      hfx_lin hfy_lin hFY0'_ne hcop0'
  have hkosz := formOfSyzygy_of_koszul_quartic hF'_hom hP1 hP2 hP3
  rw [hP'_form] at hkosz
  set c₀ : ℂ := d
  set c₁ : ℂ := -c
  set c₂ : ℂ := -e
  set L : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 +
    MvPolynomial.C c₂ * MvPolynomial.X 2
  have hω'A : ω'.A = L * MvPolynomial.pderiv 0 F' -
      ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F' * MvPolynomial.C c₀ :=
    congr_arg Prod.fst hkosz
  have hω'B : ω'.B = L * MvPolynomial.pderiv 1 F' -
      ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F' * MvPolynomial.C c₁ :=
    congr_arg (fun t ↦ t.2.1) hkosz
  have hω'C : ω'.C = L * MvPolynomial.pderiv 2 F' -
      ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F' * MvPolynomial.C c₂ :=
    congr_arg (fun t ↦ t.2.2) hkosz
  have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h0, h1, h2⟩
    have hL0 : L = 0 := by simp [L, h0, h1, h2]
    have hA0 : ω'.A = 0 := by rw [hω'A, hL0, h0]; simp
    have hB0 : ω'.B = 0 := by rw [hω'B, hL0, h1]; simp
    have hC0 : ω'.C = 0 := by rw [hω'C, hL0, h2]; simp
    -- Contradicts `ω'.IsSaturated`: `X 0` divides `0, 0, 0` and is not a unit.
    have hu := hω'_sat (MvPolynomial.X 0) (by rw [hA0]; exact dvd_zero _)
      (by rw [hB0]; exact dvd_zero _) (by rw [hC0]; exact dvd_zero _)
    rcases mvPoly_isUnit_iff_C.mp hu with ⟨a, -, ha⟩
    have h1' := congr_arg (fun q ↦ q.coeff (Finsupp.single (0 : Fin 3) 1)) ha
    rw [MvPolynomial.coeff_C, if_neg (by intro hz; have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) hz; simp at this),
      MvPolynomial.coeff_X, if_pos rfl] at h1'
    exact one_ne_zero h1'.symm
  -- Step 5: Case split on `(c₀, c₁, c₂)`.
  by_cases hc2 : c₂ ≠ 0
  · -- Case A: `c₂ ≠ 0` — `{F' = 0} ∩ {L = 0}` contains a projective point `p ≠ [0 : 0 : 1]`,
    -- hence smooth on `F'`, contradicting `koszul_quartic_dicritical_at_smooth`.
    have hL_hom : L.IsHomogeneous 1 := by
      have h0 := (MvPolynomial.isHomogeneous_C (Fin 3) c₀).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3))
      have h1 := (MvPolynomial.isHomogeneous_C (Fin 3) c₁).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3))
      have h2 := (MvPolynomial.isHomogeneous_C (Fin 3) c₂).mul (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
      simp only [zero_add] at h0 h1 h2
      exact (h0.add h1).add h2
    have hL_ne : L ≠ 0 := by
      intro h0
      have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single (2 : Fin 3) 1)) h0
      simp only [L, map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_zero] at hc
      have h02 : (Finsupp.single (2 : Fin 3) 1) ≠ Finsupp.single 0 1 := by
        intro h; have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp at this
      have h12 : (Finsupp.single (2 : Fin 3) 1) ≠ Finsupp.single 1 1 := by
        intro h; have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp at this
      simp [h02.symm, h12.symm] at hc
      exact hc2 hc
    obtain ⟨p, hp0, hFp, hLp⟩ := exists_common_projective_root (by omega : 1 ≤ 4) (by omega : 1 ≤ 1)
      hF'_hom hL_hom hF'_irr.ne_zero hL_ne
    have hsm : MvPolynomial.eval p (MvPolynomial.pderiv 0 F') ≠ 0 ∨
        MvPolynomial.eval p (MvPolynomial.pderiv 1 F') ≠ 0 ∨
        MvPolynomial.eval p (MvPolynomial.pderiv 2 F') ≠ 0 := by
      by_contra hsing; push Not at hsing
      obtain ⟨hp00, hp01⟩ := huniq' p hp0 hsing.1 hsing.2.1 hsing.2.2
      simp only [L, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        hp00, hp01, mul_zero, zero_add] at hLp
      have hp02 : p 2 = 0 := (mul_eq_zero.mp hLp).resolve_left hc2
      exact hp0 (by ext i; fin_cases i <;> assumption)
    exact koszul_quartic_dicritical_at_smooth ω' F' hF'_hom hF'_irr c₀ c₁ c₂ hc_ne
      hω'A hω'B hω'C p hp0 hFp hLp hsm hnd'
  · push Not at hc2
    by_cases hc01 : c₀ ≠ 0 ∧ c₁ ≠ 0
    · -- Case B: `c₂ = 0`, `c₀ ≠ 0`, `c₁ ≠ 0` — solve `F'(-c₁, c₀, Z) = 0` (quadratic in `Z` with
      -- leading coeff `-c₀ c₁ ≠ 0`), giving a smooth point `p = ![-c₁, c₀, z₀]` on `{F' = L = 0}`.
      let qZ : Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.C (-c₁), Polynomial.C c₀, Polynomial.X] F'
      have hqZ_eval : ∀ z : ℂ, qZ.eval z = MvPolynomial.eval ![-c₁, c₀, z] F' := by
        intro z
        dsimp only [qZ]
        suffices ∀ P : MvPolynomial (Fin 3) ℂ,
            Polynomial.eval z (MvPolynomial.eval₂Hom Polynomial.C
              ![Polynomial.C (-c₁), Polynomial.C c₀, Polynomial.X] P) =
              MvPolynomial.eval ![-c₁, c₀, z] P from this F'
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, Polynomial.eval_mul, map_mul, ha]; congr 1
          fin_cases i <;> simp
      -- Show `qZ.coeff 2 = -c₀ * c₁ ≠ 0`, hence `qZ.degree ≠ 0`, so `qZ` has a root in `ℂ`.
      have hqZ_c2 : qZ.coeff 2 = -(c₀ * c₁) := by
        -- Compute from `F'`'s monomials of `Z`-degree `2`: only `X Y Z^2` (coeff `1`)!
        have hF'_deg2 : ∀ e ∈ F'.support, e 2 = 2 →
            e = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2 := by
          intro e he he2
          have hw := hF'_hom (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          have hev : (evalZ1 F').coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = F'.coeff e := by
            conv_lhs => rw [F'.as_sum]
            rw [map_sum, MvPolynomial.coeff_sum]
            rw [Finset.sum_eq_single e]
            · rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
              simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                one_pow, mul_one]
              have hmon : MvPolynomial.C (F'.coeff e) *
                    (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) =
                  MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1))
                    (F'.coeff e) := by
                rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                  Fin.prod_univ_two]
                simp [Finsupp.add_apply, Finsupp.single_apply]
              rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
            · intro e' he' hne'
              rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
              simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                one_pow, mul_one]
              have hmon : MvPolynomial.C (F'.coeff e') *
                    (MvPolynomial.X 0 ^ e' 0 * MvPolynomial.X 1 ^ e' 1) =
                  MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e' 0) + Finsupp.single 1 (e' 1))
                    (F'.coeff e') := by
                rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                  Fin.prod_univ_two]
                simp [Finsupp.add_apply, Finsupp.single_apply]
              rw [hmon, MvPolynomial.coeff_monomial, if_neg]
              intro hEq
              have h0' : e' 0 = e 0 := by
                have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
                simpa [Finsupp.add_apply, Finsupp.single_apply] using this
              have h1' : e' 1 = e 1 := by
                have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
                simpa [Finsupp.add_apply, Finsupp.single_apply] using this
              have hw' := hF'_hom (MvPolynomial.mem_support_iff.mp he')
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
                Fin.sum_univ_three] at hw'
              simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw'
              have h2' : e' 2 = e 2 := by omega
              exact hne' (by ext i; fin_cases i <;> assumption)
            · intro hnot; exact absurd he hnot
          have hg'0 : g'.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = 0 := by
            by_contra hne
            have h3 := hg' _ (MvPolynomial.mem_support_iff.mpr hne)
            simp [Finsupp.add_apply, Finsupp.single_apply] at h3
            omega
          rw [hF'_z1, MvPolynomial.coeff_add, hg'0, add_zero] at hev
          have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff
              (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) ≠ 0 := by
            rw [hev]; exact MvPolynomial.mem_support_iff.mp he
          rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_two]; simp [Finsupp.add_apply, Finsupp.single_apply],
            MvPolynomial.coeff_monomial] at hxy
          split_ifs at hxy with hEq
          · have h0' : e 0 = 1 := by
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
              simpa [Finsupp.add_apply, Finsupp.single_apply] using this.symm
            have h1' : e 1 = 1 := by
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
              simpa [Finsupp.add_apply, Finsupp.single_apply] using this.symm
            ext i; fin_cases i <;> simp [Finsupp.add_apply, Finsupp.single_apply, h0', h1', he2]
          · exact absurd rfl hxy
        have hF'112 : F'.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2) = 1 := by
          have h1 := congr_arg (fun q ↦ q.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1))
            hF'_z1
          have hg'0 : g'.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) = 0 := by
            by_contra hne
            have h3 := hg' _ (MvPolynomial.mem_support_iff.mpr hne)
            simp [Finsupp.add_apply, Finsupp.single_apply] at h3
          rw [MvPolynomial.coeff_add, hg'0, add_zero] at h1
          have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff
              (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
            rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) =
              MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
                rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                  Fin.prod_univ_two]; simp [Finsupp.add_apply, Finsupp.single_apply]]
            rw [MvPolynomial.coeff_monomial, if_pos rfl]
          rw [hxy] at h1
          set e0 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2
          have hev : (evalZ1 F').coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) = F'.coeff e0 := by
            conv_lhs => rw [F'.as_sum]
            rw [map_sum, MvPolynomial.coeff_sum]
            rw [Finset.sum_eq_single e0]
            · rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
              simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                one_pow, mul_one]
              have hmon : MvPolynomial.C (F'.coeff e0) *
                    (MvPolynomial.X 0 ^ e0 0 * MvPolynomial.X 1 ^ e0 1) =
                  MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
                    (F'.coeff e0) := by
                have he00 : e0 0 = 1 := by simp [e0, Finsupp.add_apply, Finsupp.single_apply]
                have he01 : e0 1 = 1 := by simp [e0, Finsupp.add_apply, Finsupp.single_apply]
                rw [he00, he01, pow_one, pow_one, MvPolynomial.monomial_eq,
                  Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
                simp [Finsupp.add_apply, Finsupp.single_apply]
              rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
            · intro e he hne
              rw [MvPolynomial.monomial_eq, map_mul, evalZ1]
              simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                one_pow, mul_one]
              have hmon : MvPolynomial.C (F'.coeff e) *
                    (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) =
                  MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1))
                    (F'.coeff e) := by
                rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                  Fin.prod_univ_two]
                simp [Finsupp.add_apply, Finsupp.single_apply]
              rw [hmon, MvPolynomial.coeff_monomial, if_neg]
              intro hEq
              have h0' : e 0 = 1 := by
                have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
                simpa [Finsupp.add_apply, Finsupp.single_apply] using this
              have h1' : e 1 = 1 := by
                have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
                simpa [Finsupp.add_apply, Finsupp.single_apply] using this
              have hw := hF'_hom (MvPolynomial.mem_support_iff.mp he)
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
                Fin.sum_univ_three] at hw
              simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
              have h2' : e 2 = 2 := by omega
              exact hne (by
                ext i; fin_cases i <;> simp [e0, Finsupp.add_apply, Finsupp.single_apply, h0', h1', h2'])
            · intro hnot
              rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, map_zero]; rfl
          rw [← hev, h1]
        dsimp only [qZ]
        rw [F'.as_sum, map_sum, Polynomial.finset_sum_coeff]
        set e0 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2
        rw [Finset.sum_eq_single e0]
        · rw [MvPolynomial.monomial_eq, map_mul]
          simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          have he00 : e0 0 = 1 := by simp [e0, Finsupp.add_apply, Finsupp.single_apply]
          have he01 : e0 1 = 1 := by simp [e0, Finsupp.add_apply, Finsupp.single_apply]
          have he02 : e0 2 = 2 := by simp [e0, Finsupp.add_apply, Finsupp.single_apply]
          rw [he00, he01, he02, hF'112, map_one, one_mul, pow_one, pow_one, ← map_mul,
            Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          ring
        · intro e he hne
          rw [MvPolynomial.monomial_eq, map_mul]
          simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          rw [show Polynomial.C (F'.coeff e) * (Polynomial.C (-c₁) ^ e 0 * Polynomial.C c₀ ^ e 1 *
                Polynomial.X ^ e 2) =
              Polynomial.C (F'.coeff e * (-c₁) ^ e 0 * c₀ ^ e 1) * Polynomial.X ^ e 2 by
                simp only [map_mul, map_pow]; ring]
          rw [Polynomial.coeff_C_mul_X_pow, if_neg]
          intro h2; exact hne (hF'_deg2 e he h2.symm)
        · intro hnot
          exfalso; exact hnot (MvPolynomial.mem_support_iff.mpr (by rw [hF'112]; exact one_ne_zero))
      have hqZ_deg : qZ.degree ≠ 0 := by
        intro h0
        have hle : qZ.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        have hc2_0 : qZ.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hqZ_c2] at hc2_0
        exact mul_ne_zero hc01.1 hc01.2 (neg_eq_zero.mp hc2_0)
      obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root qZ hqZ_deg
      set p : Fin 3 → ℂ := ![-c₁, c₀, z₀]
      have hp0 : p ≠ 0 := fun hz ↦ hc01.1 (congr_fun hz 1)
      have hFp : MvPolynomial.eval p F' = 0 := by rw [← hqZ_eval]; exact hz₀
      have hLp : MvPolynomial.eval p L = 0 := by
        simp only [L, p, hc2, map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
        ring
      have hsm : MvPolynomial.eval p (MvPolynomial.pderiv 0 F') ≠ 0 ∨
          MvPolynomial.eval p (MvPolynomial.pderiv 1 F') ≠ 0 ∨
          MvPolynomial.eval p (MvPolynomial.pderiv 2 F') ≠ 0 := by
        by_contra hsing; push Not at hsing
        obtain ⟨_, hp1⟩ := huniq' p hp0 hsing.1 hsing.2.1 hsing.2.2
        exact hc01.1 hp1
      exact koszul_quartic_dicritical_at_smooth ω' F' hF'_hom hF'_irr c₀ c₁ c₂ hc_ne
        hω'A hω'B hω'C p hp0 hFp hLp hsm hnd'
    · -- Cases C & D: `c₂ = 0` and either `c₀ ≠ 0, c₁ = 0` or `c₀ = 0, c₁ ≠ 0`.
      -- In Case C (`c₀ ≠ 0, c₁ = 0`), `L = c₀ X 0` and `M = 1` gives `nodal_tangent_line_dicritical`.
      -- In Case D (`c₀ = 0, c₁ ≠ 0`), `L = c₁ X 1` and swap `X ↔ Y` gives `nodal_tangent_line_dicritical`.
      have hc0_or_c1 : (c₀ ≠ 0 ∧ c₁ = 0) ∨ (c₀ = 0 ∧ c₁ ≠ 0) := by
        rcases hc_ne with h0 | h1 | h2
        · left; exact ⟨h0, by by_contra h1; exact hc01 ⟨h0, h1⟩⟩
        · right; exact ⟨by by_contra h0; exact hc01 ⟨h0, h1⟩, h1⟩
        · exact absurd h2 (not_not.mpr hc2)
      rcases hc0_or_c1 with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
      · -- Case C: `L = c₀ X 0`. Evaluate `hnd'` at `M = 1` (center `[0 : 0 : 1]`).
        have hF'_001 : MvPolynomial.eval ![0, 0, 1] F' = 0 := by
          have hev : MvPolynomial.eval ![0, 0, 1] F' = MvPolynomial.eval ![0, 0] (evalZ1 F') :=
            (eval_evalZ1 F' ![0, 0]).symm
          rw [hev, hF'_z1, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, g'.as_sum, map_sum]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have h3 := hg' e he
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          by_cases h0' : e 0 = 0
          · simp [h0', zero_pow (by omega : e 1 ≠ 0)]
          · simp [zero_pow h0']
        have hsing_001 : ω'.IsSingularAt ![0, 0, 1] := by
          refine ⟨fun h0 ↦ one_ne_zero (congr_fun h0 2), ?_, ?_, ?_⟩
          · rw [hω'A]; simp [L, hc1, hc2, hF'_001]
          · rw [hω'B]; simp [L, hc1, hc2, hF'_001]
          · rw [hω'C]; simp [L, hc1, hc2, hF'_001]
        have hnd1 : IsNonDicriticalGerm (ω'.chartA 1) (ω'.chartB 1) :=
          isNonDicriticalGerm_chart1_of_at_001 ω' (hnd'.2.2.2 ![0, 0, 1] hF'_001 hsing_001)
        have hchartA : ω'.chartA 1 = MvPowerSeries.C c₀ *
            (MvPowerSeries.X 0 * psDeriv 0 (mvPolyToPowerSeries (MvPolynomial.X 0 * MvPolynomial.X 1 + g')) -
             4 * mvPolyToPowerSeries (MvPolynomial.X 0 * MvPolynomial.X 1 + g')) := by
          have hA1 : ω'.chartA 1 = mvPolyToPowerSeries (evalZ1 ω'.A) := by
            simp [HomogOneForm.chartA, bind₁_chartLinearSubst_one]
          rw [hA1, hω'A, map_sub, map_mul, map_mul, map_mul, map_natCast]
          have hL1 : evalZ1 L = MvPolynomial.C c₀ * MvPolynomial.X 0 := by
            simp [L, hc1, hc2, evalZ1]
          have hC1 : evalZ1 (MvPolynomial.C c₀) = MvPolynomial.C c₀ := by simp [evalZ1]
          rw [hL1, hC1, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, hpderiv_evalZ1 0, hF'_z1]
          rw [show mvPolyToPowerSeries _ = mvPolyToPSAlgHom _ from rfl,
            map_sub, map_mul, map_mul, map_mul, map_mul, map_natCast]
          change _ = MvPowerSeries.C c₀ *
            (MvPowerSeries.X 0 * psDeriv 0 (mvPolyToPSAlgHom _) - 4 * mvPolyToPSAlgHom _)
          rw [mvPolyToPSAlgHom_pderiv, mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X]
          push_cast; ring
        have hchartB : ω'.chartB 1 = MvPowerSeries.C c₀ *
            (MvPowerSeries.X 0 * psDeriv 1 (mvPolyToPowerSeries (MvPolynomial.X 0 * MvPolynomial.X 1 + g'))) := by
          have hB1 : ω'.chartB 1 = mvPolyToPowerSeries (evalZ1 ω'.B) := by
            simp [HomogOneForm.chartB, bind₁_chartLinearSubst_one]
          rw [hB1, hω'B, map_sub, map_mul, map_mul, map_mul]
          have hL1 : evalZ1 L = MvPolynomial.C c₀ * MvPolynomial.X 0 := by
            simp [L, hc1, hc2, evalZ1]
          rw [hL1, hc1, map_zero, map_zero, mul_zero, sub_zero,
            show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, hpderiv_evalZ1 1, hF'_z1]
          rw [show mvPolyToPowerSeries _ = mvPolyToPSAlgHom _ from rfl, map_mul, map_mul]
          change _ = MvPowerSeries.C c₀ * (MvPowerSeries.X 0 * psDeriv 1 (mvPolyToPSAlgHom _))
          rw [mvPolyToPSAlgHom_pderiv, mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X]
          ring
        rw [hchartA, hchartB] at hnd1
        exact nodal_tangent_line_dicritical g' hg' (isNonDicriticalGerm_of_const_mul hc0 hnd1)
      · -- Case D: `L = c₁ X 1`. Evaluate `hnd'` at swap matrix `S = ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]`.
        let Smat : Matrix (Fin 3) (Fin 3) ℂ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
        have hSdet : IsUnit Smat.det := by
          have : Smat.det = -1 := by rw [Matrix.det_fin_three]; simp [Smat]
          rw [this]; exact isUnit_one.neg
        have hF'_001 : MvPolynomial.eval (Smat.mulVec ![0, 0, 1]) F' = 0 := by
          have hS001 : Smat.mulVec ![0, 0, 1] = ![0, 0, 1] := by
            ext i; fin_cases i <;> simp [Smat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hS001]
          have hev : MvPolynomial.eval ![0, 0, 1] F' = MvPolynomial.eval ![0, 0] (evalZ1 F') :=
            (eval_evalZ1 F' ![0, 0]).symm
          rw [hev, hF'_z1, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, g'.as_sum, map_sum]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have h3 := hg' e he
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          by_cases h0' : e 0 = 0
          · simp [h0', zero_pow (by omega : e 1 ≠ 0)]
          · simp [zero_pow h0']
        have hF'_001' : MvPolynomial.eval ![0, 0, 1] F' = 0 := by
          have hS001 : Smat.mulVec ![0, 0, 1] = ![0, 0, 1] := by
            ext i; fin_cases i <;> simp [Smat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rwa [hS001] at hF'_001
        have hsing_001 : ω'.IsSingularAt ![0, 0, 1] := by
          refine ⟨fun h0 ↦ one_ne_zero (congr_fun h0 2), ?_, ?_, ?_⟩
          · rw [hω'A]; simp [L, hc0, hc2, hF'_001']
          · rw [hω'B]; simp [L, hc0, hc2, hF'_001']
          · rw [hω'C]; simp [L, hc0, hc2, hF'_001']
        have hnd1 : IsNonDicriticalGerm (ω'.chartA 1) (ω'.chartB 1) :=
          isNonDicriticalGerm_chart1_of_at_001 ω' (hnd'.2.2.2 ![0, 0, 1] hF'_001' hsing_001)
        have hndS_swap : IsNonDicriticalGerm (swapXY (ω'.chartB 1)) (swapXY (ω'.chartA 1)) :=
          isNonDicriticalGerm_swapXY hnd1
        -- Let `g''` be `g'` with `X 0 ↔ X 1` swapped.
        let swap2 : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
          MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 1, MvPolynomial.X 0]
        let g'' : MvPolynomial (Fin 2) ℂ := swap2 g'
        have hg'' : ∀ e ∈ g''.support, 3 ≤ e 0 + e 1 := by
          intro e he
          dsimp only [g''] at he
          rw [g'.as_sum, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
          obtain ⟨e', he', hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
          rw [MvPolynomial.monomial_eq, map_mul] at hcne
          dsimp only [swap2] at hcne
          simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
            Matrix.cons_val_one] at hcne
          have hmon : MvPolynomial.C (g'.coeff e') *
                (MvPolynomial.X 1 ^ e' 0 * MvPolynomial.X 0 ^ e' 1) =
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e' 1) + Finsupp.single 1 (e' 0))
                (g'.coeff e') := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_two]
            simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true,
              show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false,
              add_zero, zero_add]
            ring
          rw [hmon, MvPolynomial.coeff_monomial] at hcne
          split_ifs at hcne with hEq
          · subst hEq
            have h3 := hg' e' he'
            simp [Finsupp.add_apply, Finsupp.single_apply] at h3 ⊢
            omega
          · exact absurd rfl hcne
        have hcompS : ∀ P : MvPolynomial (Fin 3) ℂ,
            MvPolynomial.bind₁ (chartLinearSubst Smat) P = swap2 (evalZ1 P) := by
          intro P
          induction P using MvPolynomial.induction_on with
          | C a => simp [evalZ1, swap2]
          | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
          | mul_X p i hp =>
            rw [map_mul, map_mul, map_mul, hp]; congr 1
            fin_cases i <;> simp [chartLinearSubst, evalZ1, swap2, Smat]
        have hpderiv_swap : ∀ (i : Fin 2) (p : MvPolynomial (Fin 2) ℂ),
            swap2 (MvPolynomial.pderiv i p) = MvPolynomial.pderiv (1 - i) (swap2 p) := by
          intro i p
          induction p using MvPolynomial.induction_on with
          | C a => simp [swap2]
          | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
          | mul_X a j ha =>
            rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz]; simp only [smul_eq_mul, map_mul, ha]
            fin_cases i <;> fin_cases j <;>
              simp [swap2, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]
        have hswap_F' : swap2 (evalZ1 F') = MvPolynomial.X 0 * MvPolynomial.X 1 + g'' := by
          rw [hF'_z1, map_add, map_mul]; simp only [swap2, g'', MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm]
        have hchartA : ω'.chartA Smat = MvPowerSeries.C c₁ *
            (MvPowerSeries.X 0 * psDeriv 0 (mvPolyToPowerSeries (MvPolynomial.X 0 * MvPolynomial.X 1 + g'')) -
             4 * mvPolyToPowerSeries (MvPolynomial.X 0 * MvPolynomial.X 1 + g'')) := by
          have hAS : ω'.chartA Smat = mvPolyToPowerSeries (MvPolynomial.bind₁ (chartLinearSubst Smat) ω'.B) := by
            simp [HomogOneForm.chartA, Smat]
          rw [hAS, hcompS, hω'B, map_sub, map_mul, map_mul, map_mul, map_natCast,
            map_sub, map_mul, map_mul, map_mul, map_natCast]
          have hLS : swap2 (evalZ1 L) = MvPolynomial.C c₁ * MvPolynomial.X 0 := by
            simp [L, hc0, hc2, evalZ1, swap2]
          have hCS : swap2 (evalZ1 (MvPolynomial.C c₁)) = MvPolynomial.C c₁ := by simp [evalZ1, swap2]
          rw [hLS, hCS, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, hpderiv_evalZ1 1,
            hpderiv_swap 1, show (1 : Fin 2) - 1 = 0 by decide, hswap_F']
          rw [show mvPolyToPowerSeries _ = mvPolyToPSAlgHom _ from rfl,
            map_sub, map_mul, map_mul, map_mul, map_mul, map_natCast]
          change _ = MvPowerSeries.C c₁ *
            (MvPowerSeries.X 0 * psDeriv 0 (mvPolyToPSAlgHom _) - 4 * mvPolyToPSAlgHom _)
          rw [mvPolyToPSAlgHom_pderiv, mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X]
          push_cast; ring
        have hchartB : ω'.chartB Smat = MvPowerSeries.C c₁ *
            (MvPowerSeries.X 0 * psDeriv 1 (mvPolyToPowerSeries (MvPolynomial.X 0 * MvPolynomial.X 1 + g''))) := by
          have hBS : ω'.chartB Smat = mvPolyToPowerSeries (MvPolynomial.bind₁ (chartLinearSubst Smat) ω'.A) := by
            simp [HomogOneForm.chartB, Smat]
          rw [hBS, hcompS, hω'A, map_sub, map_mul, map_mul, map_mul,
            map_sub, map_mul, map_mul, map_mul]
          have hLS : swap2 (evalZ1 L) = MvPolynomial.C c₁ * MvPolynomial.X 0 := by
            simp [L, hc0, hc2, evalZ1, swap2]
          rw [hLS, hc0, map_zero, map_zero, map_zero, mul_zero, sub_zero,
            show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, hpderiv_evalZ1 0,
            hpderiv_swap 0, show (1 : Fin 2) - 0 = 1 by decide, hswap_F']
          rw [show mvPolyToPowerSeries _ = mvPolyToPSAlgHom _ from rfl, map_mul, map_mul]
          change _ = MvPowerSeries.C c₁ * (MvPowerSeries.X 0 * psDeriv 1 (mvPolyToPSAlgHom _))
          rw [mvPolyToPSAlgHom_pderiv, mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X]
          ring
        have hswap_ps : ∀ p : MvPolynomial (Fin 2) ℂ,
            swapXY (mvPolyToPowerSeries p) = mvPolyToPowerSeries (swap2 p) := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a =>
            rw [show mvPolyToPowerSeries (MvPolynomial.C a) = MvPowerSeries.C a from
              mvPolyToPSAlgHom_C a]
            dsimp only [swap2]
            rw [MvPolynomial.eval₂Hom_C,
              show mvPolyToPowerSeries (MvPolynomial.C a) = MvPowerSeries.C a from
              mvPolyToPSAlgHom_C a]
            ext e
            rw [coeff_swapXY, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
            have hiff : Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single 1 (e 0) = 0 ↔ e = 0 := by
              constructor <;> intro h <;> ext i
              · have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
                have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) h
                fin_cases i
                · simpa using h1
                · simpa using h0
              · rw [h]; simp
            by_cases he : e = 0
            · simp [hiff.mpr he, he]
            · simp [mt hiff.mp he, he]
          | add a b ha hb =>
            have hadd : ∀ x y, mvPolyToPowerSeries (x + y) =
                mvPolyToPowerSeries x + mvPolyToPowerSeries y :=
              fun x y ↦ map_add mvPolyToPSAlgHom x y
            rw [hadd, swapXY_add, ha, hb, map_add, hadd]
          | mul_X a i ha =>
            have hmul : ∀ x y, mvPolyToPowerSeries (x * y) =
                mvPolyToPowerSeries x * mvPolyToPowerSeries y :=
              fun x y ↦ map_mul mvPolyToPSAlgHom x y
            rw [hmul, swapXY_mul, ha, map_mul, hmul]
            congr 1
            dsimp only [swap2]
            rw [MvPolynomial.eval₂Hom_X']
            fin_cases i
            · change swapXY (mvPolyToPowerSeries (MvPolynomial.X 0)) =
                mvPolyToPowerSeries (![MvPolynomial.X 1, MvPolynomial.X 0] (0 : Fin 2))
              simp only [Matrix.cons_val_zero]
              ext e
              rw [coeff_swapXY]
              change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff _ =
                (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff e
              rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X]
              have hiff : Finsupp.single (0 : Fin 2) 1 =
                  Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0) ↔
                  Finsupp.single (1 : Fin 2) 1 = e := by
                constructor <;> intro h <;> ext j
                · have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
                  have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) h
                  fin_cases j <;> simp at h0 h1 ⊢ <;> omega
                · rw [← h]; fin_cases j <;> simp
              by_cases h : Finsupp.single (1 : Fin 2) 1 = e
              · simp [hiff.mpr h, h]
              · simp [mt hiff.mp h, h]
            · change swapXY (mvPolyToPowerSeries (MvPolynomial.X 1)) =
                mvPolyToPowerSeries (![MvPolynomial.X 1, MvPolynomial.X 0] (1 : Fin 2))
              simp only [Matrix.cons_val_one]
              ext e
              rw [coeff_swapXY]
              change (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff _ =
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff e
              rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X]
              have hiff : Finsupp.single (1 : Fin 2) 1 =
                  Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0) ↔
                  Finsupp.single (0 : Fin 2) 1 = e := by
                constructor <;> intro h <;> ext j
                · have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
                  have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) h
                  fin_cases j <;> simp at h0 h1 ⊢ <;> omega
                · rw [← h]; fin_cases j <;> simp
              by_cases h : Finsupp.single (0 : Fin 2) 1 = e
              · simp [hiff.mpr h, h]
              · simp [mt hiff.mp h, h]
        have hswA : swapXY (ω'.chartB 1) = ω'.chartA Smat := by
          unfold HomogOneForm.chartA HomogOneForm.chartB
          rw [hswap_ps]
          congr 1
          simp only [aeval_eq_bind₁_ℂ, bind₁_chartLinearSubst_one, hcompS]
          simp [Smat]
        have hswB : swapXY (ω'.chartA 1) = ω'.chartB Smat := by
          unfold HomogOneForm.chartA HomogOneForm.chartB
          rw [hswap_ps]
          congr 1
          simp only [aeval_eq_bind₁_ℂ, bind₁_chartLinearSubst_one, hcompS]
          simp [Smat]
        have hndS : IsNonDicriticalGerm (ω'.chartA Smat) (ω'.chartB Smat) := by
          rw [← hswA, ← hswB]; exact hndS_swap
        rw [hchartA, hchartB] at hndS
        exact nodal_tangent_line_dicritical g'' hg'' (isNonDicriticalGerm_of_const_mul hc1 hndS)


end LogarithmicRigidity
