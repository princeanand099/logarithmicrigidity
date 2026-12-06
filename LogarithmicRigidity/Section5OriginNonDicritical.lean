/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.FormalBlowupShift
import LogarithmicRigidity.Section5SmoothNonDicritical

/-!
# Section 5(2): Origin `(0, 0)` Non-Dicriticality and Complete Proof of Theorem 1.3(2)

Proves `foliationFm_origin_nondicritical` via 1-blow-up chart rectification at each `m`-th root
of unity `ζ` and `v`-chart exclusion of `X₀ = 0`, completing the unconditional proof of
**Theorem 1.3(2)** (`theorem_1_3_part2_existence_full`).
-/

namespace LogarithmicRigidity

open MvPowerSeries

private lemma eval_aeval_fin2 {ι : Type*} (g : ι → MvPolynomial (Fin 2) ℂ)
    (P : MvPolynomial ι ℂ) (u : Fin 2 → ℂ) :
    MvPolynomial.eval u (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval u (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C, MvPolynomial.algebraMap_eq]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ha]

private lemma mvPolyToPSAlgHom_X (j : Fin 2) :
    mvPolyToPSAlgHom (MvPolynomial.X j) = X j := by
  ext e
  change (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X j)
  rw [MvPolynomial.coeff_X, coeff_X_eq]
  by_cases h : e = Finsupp.single j 1
  · subst h; simp
  · have h' : Finsupp.single j 1 ≠ e := Ne.symm h
    simp [h, h']

private lemma coeff_X0_mul_eq_zero_of_zero (P : MvPolynomial (Fin 2) ℂ)
    (e : Fin 2 →₀ ℕ) (he0 : e 0 = 0) :
    (MvPolynomial.X 0 * P).coeff e = 0 := by
  rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_mul_monomial']
  have hnot : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ e) := by
    intro hle
    have h1 := hle 0
    simp [he0] at h1
  simp [hnot]

private noncomputable def pBlowMv (m : ℕ) (lam : ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (m : ℂ) *
      (MvPolynomial.X 1 ^ (m - 1) - MvPolynomial.C ((lam : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)))) +
    MvPolynomial.X 0 *
      (MvPolynomial.C (-2 * ((m + 1 : ℕ) : ℂ)) * MvPolynomial.X 1 ^ m +
        MvPolynomial.C (lam : ℂ) *
          (MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 1 -
            MvPolynomial.C ((m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)))))

private noncomputable def qBlowMv (m : ℕ) (lam : ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (m : ℂ) * (1 - MvPolynomial.X 1 ^ m) +
    MvPolynomial.X 0 *
      (MvPolynomial.C ((m + 1 : ℕ) : ℂ) * (1 + 2 * MvPolynomial.X 1 ^ (m + 1)) -
        MvPolynomial.C ((lam : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) *
          MvPolynomial.X 1 * (2 * MvPolynomial.X 1 + 1))

private noncomputable def pBlowVMv (m : ℕ) (lam : ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (m : ℂ) * (1 - MvPolynomial.X 0 ^ m) +
    MvPolynomial.X 1 *
      (MvPolynomial.C (-((m + 1 : ℕ) : ℂ)) * (2 + MvPolynomial.X 0 ^ (m + 1)) +
        MvPolynomial.C ((lam : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) *
          MvPolynomial.X 0 ^ (m - 1) * (MvPolynomial.X 0 + 2))

private lemma pBlowMv_eval {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (x u : ℂ) :
    x ^ (m - 1) * MvPolynomial.eval ![x, u] (pBlowMv m lam) = PmVec m (lam : ℂ) x (u * x) := by
  rw [(lemma_5_3_blowup_origin hm (lam : ℂ) x u 0 0).1]
  simp only [pBlowMv, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma qBlowMv_eval {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (x u : ℂ) :
    x ^ (m - 1) * MvPolynomial.eval ![x, u] (qBlowMv m lam) =
      QmVec m (lam : ℂ) x (u * x) - u * PmVec m (lam : ℂ) x (u * x) := by
  rw [(lemma_5_3_blowup_origin hm (lam : ℂ) x u 0 0).2.1]
  simp only [qBlowMv, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma pBlowVMv_eval {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (v y : ℂ) :
    y ^ (m - 1) * MvPolynomial.eval ![v, y] (pBlowVMv m lam) =
      PmVec m (lam : ℂ) (v * y) y - v * QmVec m (lam : ℂ) (v * y) y := by
  rw [(lemma_5_3_blowup_origin hm (lam : ℂ) 0 0 y v).2.2.1]
  simp only [pBlowVMv, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma pBlowMv_support_bound {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    ∀ e ∈ (pBlowMv m lam).support, e 1 ≤ e 0 + m := by
  intro e he
  have hdeg : (pBlowMv m lam).totalDegree ≤ m + 1 := by
    unfold pBlowMv
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      simp [MvPolynomial.totalDegree_X]; omega
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by simp
      have h2 : (MvPolynomial.C (-2 * ((m + 1 : ℕ) : ℂ)) * MvPolynomial.X 1 ^ m +
          MvPolynomial.C (lam : ℂ) *
            (MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 1 -
              MvPolynomial.C ((m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)))) :
            MvPolynomial (Fin 2) ℂ).totalDegree ≤ m := by
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          simp only [MvPolynomial.totalDegree_C, zero_add]
          refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
          simp [MvPolynomial.totalDegree_X]
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          simp only [MvPolynomial.totalDegree_C, zero_add]
          refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp; omega))
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          have a1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by simp
          have a2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by simp
          omega
      omega
  have hle : e 0 + e 1 ≤ m + 1 := by
    have h := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  by_cases h0 : e 0 = 0
  · have hcoeff := MvPolynomial.mem_support_iff.mp he
    have he1 : e 1 ≤ m - 1 := by
      by_contra hgt
      apply hcoeff
      unfold pBlowMv
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h1 : (MvPolynomial.C (m : ℂ) *
          (MvPolynomial.X 1 ^ (m - 1) -
            MvPolynomial.C ((lam : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)))) :
            MvPolynomial (Fin 2) ℂ).coeff e = 0 := by
        rw [MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          MvPolynomial.coeff_C, MvPolynomial.X, MvPolynomial.monomial_pow,
          MvPolynomial.coeff_monomial]
        have hne1 : Finsupp.single (1 : Fin 2) (m - 1) ≠ e := by
          intro hEq; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq; simp at this; omega
        have hne2 : (0 : Fin 2 →₀ ℕ) ≠ e := by
          intro hEq; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq; simp at this; omega
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one, hne1, hne2, ↓reduceIte, sub_self, mul_zero]
      have h2 : (MvPolynomial.X 0 *
          (MvPolynomial.C (-2 * ((m + 1 : ℕ) : ℂ)) * MvPolynomial.X 1 ^ m +
            MvPolynomial.C (lam : ℂ) *
              (MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 1 -
                MvPolynomial.C ((m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))))) :
            MvPolynomial (Fin 2) ℂ).coeff e = 0 :=
        coeff_X0_mul_eq_zero_of_zero _ e h0
      rw [h1, h2, add_zero]
    omega
  · omega

private lemma qBlowMv_support_bound {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    ∀ e ∈ (qBlowMv m lam).support, e 1 ≤ e 0 + m := by
  intro e he
  have hdeg : (qBlowMv m lam).totalDegree ≤ m + 2 := by
    unfold qBlowMv
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      simp [MvPolynomial.totalDegree_X]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by simp
      have h2 : (MvPolynomial.C ((m + 1 : ℕ) : ℂ) * (1 + 2 * MvPolynomial.X 1 ^ (m + 1)) -
          MvPolynomial.C ((lam : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) *
            MvPolynomial.X 1 * (2 * MvPolynomial.X 1 + 1) :
            MvPolynomial (Fin 2) ℂ).totalDegree ≤ m + 1 := by
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          simp only [MvPolynomial.totalDegree_C, zero_add]
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
          rw [show (2 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 2 from rfl]
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          simp only [MvPolynomial.totalDegree_C, zero_add]
          refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
          simp [MvPolynomial.totalDegree_X]
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          have a1 : (MvPolynomial.C ((lam : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) *
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)).totalDegree ≤ 1 :=
            le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
          have a2 : (2 * MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
            rw [show (2 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 2 from rfl]
            refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
            exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
          omega
      omega
  have hle : e 0 + e 1 ≤ m + 2 := by
    have h := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  by_cases h0 : e 0 = 0
  · have hcoeff := MvPolynomial.mem_support_iff.mp he
    have he1 : e 1 ≤ m := by
      by_contra hgt
      apply hcoeff
      unfold qBlowMv
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h1 : (MvPolynomial.C (m : ℂ) * (1 - MvPolynomial.X 1 ^ m) :
          MvPolynomial (Fin 2) ℂ).coeff e = 0 := by
        rw [MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          MvPolynomial.coeff_one, MvPolynomial.X, MvPolynomial.monomial_pow,
          MvPolynomial.coeff_monomial]
        have hne1 : Finsupp.single (1 : Fin 2) m ≠ e := by
          intro hEq; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq; simp at this; omega
        have hne2 : (0 : Fin 2 →₀ ℕ) ≠ e := by
          intro hEq; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq; simp at this; omega
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one, hne1, hne2, ↓reduceIte, sub_self, mul_zero]
      have h2 : (MvPolynomial.X 0 *
          (MvPolynomial.C ((m + 1 : ℕ) : ℂ) * (1 + 2 * MvPolynomial.X 1 ^ (m + 1)) -
            MvPolynomial.C ((lam : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) *
              MvPolynomial.X 1 * (2 * MvPolynomial.X 1 + 1)) :
            MvPolynomial (Fin 2) ℂ).coeff e = 0 :=
        coeff_X0_mul_eq_zero_of_zero _ e h0
      rw [h1, h2, add_zero]
    omega
  · omega

/-- For each `m`-th root of unity `ζ`, constructs the unique formal separatrix branch
`w_ζ(x) ∈ ℂ[[x]]` (`constantCoeff w_ζ = 0`, depending only on `X 0`) of the blown-up
foliation `(x p_ζ(x, w), q_ζ(x, w))` at `(0, ζ)`, together with the non-resonance
divisibility property: any `h ∈ ℂ[[x, w]]` with `h(0, 0) = 0`, `¬ (X 0 ∣ h)`, and
`h ∣ (X 0 * p_ζ * ∂_x h + q_ζ * ∂_w h)` satisfies `subst ![X 0, w_ζ] h = 0`. -/
private lemma origin_blowup_branch_for_zeta {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 2 * ((m + 1 : ℕ) : ℝ))
    (ζ : ℂ) (hζ : ζ ^ m = 1) :
    ∃ wζ : MvPowerSeries (Fin 2) ℂ,
      constantCoeff wζ = 0 ∧
      (∀ e, e 1 ≠ 0 → coeff e wζ = 0) ∧
      ∀ h : MvPowerSeries (Fin 2) ℂ,
        constantCoeff h = 0 →
        ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ h) →
        h ∣ (X 0 * mvPolyToPowerSeries
              (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
                (pBlowMv m lam)) * psDeriv 0 h +
            mvPolyToPowerSeries
              (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
                (qBlowMv m lam)) * psDeriv 1 h) →
        subst ![X 0, wζ] h = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  have hζinv : ζ ^ (m - 1) = ζ⁻¹ := by
    apply mul_left_cancel₀ hζ0
    rw [← pow_succ', show m - 1 + 1 = m by omega, hζ, mul_inv_cancel₀ hζ0]
  set pζPoly : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1] (pBlowMv m lam)
  set qζPoly : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1] (qBlowMv m lam)
  set Pζ : MvPowerSeries (Fin 2) ℂ := X 0 * mvPolyToPowerSeries pζPoly
  set Qζ : MvPowerSeries (Fin 2) ℂ := mvPolyToPowerSeries qζPoly
  set μ₁ : ℂ := (m : ℂ) * (ζ⁻¹ - (lam : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)))
  set μ₂ : ℂ := -((m : ℂ) ^ 2 * ζ⁻¹)
  have hμ₂ : μ₂ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hm0) (inv_ne_zero hζ0))
  have hratio : μ₁ / μ₂ = -(1 : ℂ) / (m : ℂ) + (lam : ℂ) * ζ / (2 * (m : ℂ) * ((m + 1 : ℕ) : ℂ)) := by
    simpa [μ₁, μ₂] using (lemma_5_3_blowup_origin hm (lam : ℂ) 0 0 0 0).2.2.2 ζ hζ
  have hre_neg : (μ₁ / μ₂).re < 0 := by
    rw [hratio]
    exact (lemma_5_3_foliation_Fm_cofactor_origin hm).2 lam hlam_pos hlam_lt ζ hζ
  have hres : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → (s : ℂ) * μ₁ ≠ (r : ℂ) * μ₂ := by
    intro r s hr hs hEq
    have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : μ₁ / μ₂ = (r : ℂ) / (s : ℂ) := by
      rw [div_eq_div_iff hμ₂ hsC]; linear_combination hEq
    have hre : (μ₁ / μ₂).re = (r : ℝ) / (s : ℝ) := by
      have hdiv' : μ₁ / μ₂ = (((r : ℝ) / (s : ℝ) : ℝ) : ℂ) := by push_cast; exact hdiv
      rw [hdiv', Complex.ofReal_re]
    have hpos : (0 : ℝ) < (r : ℝ) / (s : ℝ) := by positivity
    linarith
  have hne : μ₁ ≠ μ₂ := fun h ↦ hres 1 1 le_rfl le_rfl (by simp [h])
  have hshift_fun :
      (![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) ℂ) =
      ![MvPolynomial.X 0 + MvPolynomial.C 0, MvPolynomial.X 1 + MvPolynomial.C ζ] := by
    funext i; fin_cases i <;> simp [add_comm]
  have hpζ0 : constantCoeff (mvPolyToPowerSeries pζPoly) = μ₁ := by
    have h := (linear_coeffs_mvShift (pBlowMv m lam) 0 ζ).1
    have hp_eq : pζPoly = MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.C 0, MvPolynomial.X 1 + MvPolynomial.C ζ]
        (pBlowMv m lam) := by
      simp only [pζPoly, hshift_fun]
    rw [hp_eq, h]
    simp only [pBlowMv, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, hζinv]
    rfl
  have hqζ_lin := linear_coeffs_mvShift (qBlowMv m lam) 0 ζ
  have hq_eq : qζPoly = MvPolynomial.aeval
      ![MvPolynomial.X 0 + MvPolynomial.C 0, MvPolynomial.X 1 + MvPolynomial.C ζ]
      (qBlowMv m lam) := by
    simp only [qζPoly, hshift_fun]
  have hqζ0 : constantCoeff Qζ = 0 := by
    change constantCoeff (mvPolyToPowerSeries qζPoly) = 0
    rw [hq_eq, hqζ_lin.1]
    simp only [qBlowMv, map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hζ, sub_self, mul_zero,
      zero_mul, add_zero]
  have hqζ_01 : coeff (Finsupp.single 1 1) Qζ = μ₂ := by
    change coeff (Finsupp.single 1 1) (mvPolyToPowerSeries qζPoly) = μ₂
    rw [hq_eq, hqζ_lin.2.2]
    unfold qBlowMv
    simp only [map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, MvPolynomial.pderiv_one,
      Pi.single_apply, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), zero_mul,
      add_zero, zero_add]
    simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_one, map_natCast,
      MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, hζinv]
    simp only [μ₂]; ring
  set β : ℂ := coeff (Finsupp.single 0 1) Qζ
  set cζ : ℂ := β / (μ₁ - μ₂)
  let Φlin : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, C cζ * X 0 + X 1]
  have hΦlin0 : ∀ j, constantCoeff (Φlin j) = 0 := fun j ↦ by
    fin_cases j <;> simp [Φlin, map_add, map_mul, constantCoeff_X]
  set Pdiag := subst Φlin Pζ
  set Qdiag := subst Φlin Qζ - C cζ * Pdiag
  have hsubLin := hasSubst_of_constantCoeff_zero hΦlin0
  have hPdiag_eq : Pdiag = X 0 * subst Φlin (mvPolyToPowerSeries pζPoly) := by
    dsimp only [Pdiag, Pζ]
    rw [← substAlgHom_apply hsubLin, map_mul, substAlgHom_X, substAlgHom_apply]
    rfl
  have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have hne10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := hne01.symm
  have hPdiag_ord : ∀ e, totalDeg e ≤ 1 → coeff e (Pdiag - C μ₁ * X 0) = 0 := by
    intro e he
    rw [hPdiag_eq, map_sub]
    have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
      have h01 : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by
        simp only [totalDeg] at he; omega
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
    rcases hcases with rfl | rfl | rfl
    · simp [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X]
    · have hc : coeff (Finsupp.single 0 1) (X 0 * subst Φlin (mvPolyToPowerSeries pζPoly)) =
          constantCoeff (subst Φlin (mvPolyToPowerSeries pζPoly)) := by
        change evalV0 (X 0 * _) 1 = _
        rw [evalV0_X0_mul _ 1 le_rfl]; simp [evalV0, coeff_zero_eq_constantCoeff]
      have hcc : constantCoeff (subst Φlin (mvPolyToPowerSeries pζPoly)) = μ₁ := by
        rw [← coeff_zero_eq_constantCoeff, coeff_subst hsubLin, finsum_eq_single _ 0]
        · simp [coeff_zero_eq_constantCoeff, hpζ0]
        · intro d hd
          have hpos : 0 < totalDeg d := by
            by_contra h0; apply hd
            ext i; fin_cases i <;> simp only [totalDeg] at h0 <;> simp <;> omega
          rw [coeff_subst_monomial_eq_zero_of_totalDeg_lt Φlin hΦlin0 d 0
            (by simpa [totalDeg] using hpos), smul_zero]
      rw [hc, hcc, coeff_C_mul, coeff_X_eq]; simp
    · have hz : coeff (Finsupp.single 1 1) (X 0 * subst Φlin (mvPolyToPowerSeries pζPoly)) = 0 :=
        (X0_dvd_iff _).mp ⟨_, rfl⟩ 1
      rw [hz, coeff_C_mul, coeff_X_eq]; simp [hne10]
  have hQdiag_ord : ∀ e, totalDeg e ≤ 1 → coeff e (Qdiag - C μ₂ * X 1) = 0 := by
    intro e he
    have hlinQ : ∀ a, totalDeg a ≤ 1 →
        coeff a (subst Φlin Qζ) = coeff a (C β * Φlin 0 + C μ₂ * Φlin 1) := by
      intro a ha
      rw [coeff_subst_truncPS Φlin hΦlin0 1 Qζ ha, subst_truncPS Φlin hΦlin0 1 Qζ]
      rw [map_sum]; simp_rw [map_sum]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hz11 : coeff a (Φlin 0 * Φlin 1) = 0 :=
        coeff_mul_eq_zero_of_totalDeg_lt (k := 1) (m := 1)
          (fun x hx ↦ by
            have hx0 : x = 0 := by
              ext i; fin_cases i <;> simp only [totalDeg] at hx <;> simp <;> omega
            subst hx0; simpa [coeff_zero_eq_constantCoeff] using hΦlin0 0)
          (fun y hy ↦ by
            have hy0 : y = 0 := by
              ext i; fin_cases i <;> simp only [totalDeg] at hy <;> simp <;> omega
            subst hy0; simpa [coeff_zero_eq_constantCoeff] using hΦlin0 1)
          (by omega)
      simp only [pow_zero, pow_one, mul_one, one_mul, Finsupp.single_zero, add_zero, zero_add,
        coeff_zero_eq_constantCoeff, hqζ0, map_zero, map_add, coeff_C_mul, hz11,
        mul_zero, hqζ_01]
      dsimp only [β]
      ring
    rw [map_sub, map_sub, hlinQ e he]
    have hP0 := hPdiag_ord e he
    rw [map_sub] at hP0
    have hPe : coeff e Pdiag = coeff e (C μ₁ * X 0) := sub_eq_zero.mp hP0
    rw [coeff_C_mul, hPe]
    have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
      have h01 : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by
        simp only [totalDeg] at he; omega
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
    rcases hcases with rfl | rfl | rfl
    · simp [Φlin, map_add, coeff_C_mul, coeff_zero_eq_constantCoeff, constantCoeff_X]
    · simp only [Φlin, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, coeff_C_mul, coeff_X_eq, ↓reduceIte, hne01, mul_one, mul_zero, add_zero, sub_zero]
      dsimp only [cζ]
      field_simp [sub_ne_zero.mpr hne]; ring
    · simp [Φlin, map_add, coeff_C_mul, coeff_X_eq, hne10]
  have hnores2 : ∀ n : ℕ, 2 ≤ n → μ₂ - (n : ℂ) * μ₁ ≠ 0 := fun n hn h0 ↦
    hres 1 n le_rfl (by omega) (by linear_combination -h0)
  obtain ⟨ψ, hψ_only, hψ_ord, hψ_eq⟩ :=
    exists_formal_separatrix_u μ₁ μ₂ hnores2 (Pdiag - C μ₁ * X 0) (Qdiag - C μ₂ * X 1)
      hPdiag_ord hQdiag_ord
  have hPdiag_split : C μ₁ * X 0 + (Pdiag - C μ₁ * X 0) = Pdiag := by ring
  have hQdiag_split : C μ₂ * X 1 + (Qdiag - C μ₂ * X 1) = Qdiag := by ring
  rw [hPdiag_split, hQdiag_split] at hψ_eq
  set wζ : MvPowerSeries (Fin 2) ℂ := C cζ * X 0 + ψ
  have hwζ0 : constantCoeff wζ = 0 := by
    simp [wζ, map_add, map_mul, constantCoeff_X, ← coeff_zero_eq_constantCoeff,
      hψ_ord 0 (by simp [totalDeg])]
  have hwζ_only : ∀ e, e 1 ≠ 0 → coeff e wζ = 0 := by
    intro e he1
    simp only [wζ, map_add, coeff_C_mul, coeff_X_eq, hψ_only e he1, add_zero]
    have hne' : e ≠ Finsupp.single 0 1 := fun h ↦ he1 (by rw [h]; simp)
    simp [hne']
  refine ⟨wζ, hwζ0, hwζ_only, fun h hh0 hnotX0 hdvd ↦ ?_⟩
  let Φrect : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, wζ + X 1]
  have hΦrect0 : ∀ j, constantCoeff (Φrect j) = 0 := fun j ↦ by
    fin_cases j
    · exact constantCoeff_X 0
    · simp [Φrect, map_add, hwζ0, constantCoeff_X]
  have hsubRect := hasSubst_of_constantCoeff_zero hΦrect0
  set hRect := subst Φrect h
  have hhRect0 : constantCoeff hRect = 0 := constantCoeff_subst_zero hΦrect0 hh0
  have hd0_rect : psDeriv 0 hRect =
      subst Φrect (psDeriv 0 h) + psDeriv 0 wζ * subst Φrect (psDeriv 1 h) := by
    rw [psDeriv_subst Φrect hΦrect0 0 h]
    have h00 : psDeriv 0 (Φrect 0) = 1 := by simp [Φrect, psDeriv_X]
    have h01 : psDeriv 0 (Φrect 1) = psDeriv 0 wζ := by
      simp [Φrect, psDeriv_add, psDeriv_X]
    rw [h00, h01, mul_one, mul_comm (subst Φrect (psDeriv 1 h))]
  have hd1_rect : psDeriv 1 hRect = subst Φrect (psDeriv 1 h) := by
    rw [psDeriv_subst Φrect hΦrect0 1 h]
    have h10 : psDeriv 1 (Φrect 0) = 0 := by simp [Φrect, psDeriv_X]
    have h11 : psDeriv 1 (Φrect 1) = 1 := by
      have hw1 : psDeriv 1 wζ = 0 := by
        ext e; rw [coeff_psDeriv, hwζ_only _ (by simp), mul_zero, map_zero]
      simp [Φrect, psDeriv_add, hw1, psDeriv_X]
    rw [h10, h11, mul_zero, zero_add, mul_one]
  set Prect := subst Φrect Pζ
  set Qrect := subst Φrect Qζ - psDeriv 0 wζ * Prect
  have hdvd_rect : hRect ∣ (Qrect * psDeriv 1 hRect + Prect * psDeriv 0 hRect) := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨subst Φrect k, ?_⟩
    have hsub_eq := congr_arg (substAlgHom (R := ℂ) hsubRect) hk
    simp only [map_add, map_mul, substAlgHom_apply] at hsub_eq
    rw [hd0_rect, hd1_rect]
    dsimp only [Qrect, Prect, hRect]
    linear_combination hsub_eq
  have hPrect_fac : Prect = X 0 * subst Φrect (mvPolyToPowerSeries pζPoly) := by
    dsimp only [Prect, Pζ]
    rw [← substAlgHom_apply hsubRect, map_mul, substAlgHom_X, substAlgHom_apply]
    rfl
  have hPrect_cc : constantCoeff (subst Φrect (mvPolyToPowerSeries pζPoly)) = μ₁ := by
    rw [← coeff_zero_eq_constantCoeff, coeff_subst hsubRect, finsum_eq_single _ 0]
    · simp [coeff_zero_eq_constantCoeff, hpζ0]
    · intro d hd
      have hpos : 0 < totalDeg d := by
        by_contra h0; apply hd
        ext i; fin_cases i <;> simp only [totalDeg] at h0 <;> simp <;> omega
      rw [coeff_subst_monomial_eq_zero_of_totalDeg_lt Φrect hΦrect0 d 0
        (by simpa [totalDeg] using hpos), smul_zero]
  have hX1_dvd_Qrect : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ Qrect := by
    rw [X1_dvd_iff]
    intro k
    let Φ0 : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, 0]
    have hsubV0 : HasSubst Φ0 :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        fin_cases j <;> [exact constantCoeff_X 0; exact map_zero _]
    have hV0_eq : evalV0 Qrect k = coeff (Finsupp.single 0 k) (subst Φ0 Qrect) := by
      rw [coeff_subst hsubV0, finsum_eq_single _ (Finsupp.single 0 k)]
      · rw [fin2_finsupp_prod _ (fun s m ↦ (Φ0 s) ^ m) (fun _ ↦ pow_zero _)]
        simp [Φ0, evalV0, X_pow_eq]
      · intro d hd
        rw [fin2_finsupp_prod d (fun s m ↦ (Φ0 s) ^ m) (fun _ ↦ pow_zero _)]
        simp only [Φ0, Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases hd1 : d 1 = 0
        · rw [hd1, pow_zero, mul_one, X_pow_eq, coeff_monomial]
          have hne' : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single 0 (d 0) := by
            intro hEq; apply hd
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq; simp at this
            ext i; fin_cases i <;> simp [hd1, this]
          simp [hne']
        · rw [zero_pow hd1, mul_zero, map_zero, smul_zero]
    rw [hV0_eq]
    have hvan : subst Φ0 Qrect = 0 := by
      dsimp only [Qrect, Prect]
      rw [← substAlgHom_apply hsubV0, map_sub, map_mul,
        substAlgHom_apply, substAlgHom_apply, substAlgHom_apply]
      have hcomp_fun : (fun s : Fin 2 ↦ subst Φ0 (Φrect s)) = ![X 0, wζ] := by
        funext j; fin_cases j
        · simp [Φrect, Φ0, subst_X hsubV0]
        · simp only [Fin.mk_one, Φrect, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [← substAlgHom_apply hsubV0, map_add, substAlgHom_X, substAlgHom_apply]
          change subst ![X 0, 0] wζ + 0 = wζ
          rw [add_zero, subst_X0_only_self hwζ0 hwζ_only 0 (map_zero _)]
      have hcomp_Q : subst Φ0 (subst Φrect Qζ) = subst ![X 0, wζ] Qζ := by
        rw [subst_comp_subst_apply hsubRect hsubV0, hcomp_fun]
      have hcomp_P : subst Φ0 (subst Φrect Pζ) = subst ![X 0, wζ] Pζ := by
        rw [subst_comp_subst_apply hsubRect hsubV0, hcomp_fun]
      have hderiv_self : subst Φ0 (psDeriv 0 wζ) = psDeriv 0 wζ := by
        have hdw_only : ∀ e, e 1 ≠ 0 → coeff e (psDeriv 0 wζ) = 0 := fun e he1 ↦ by
          rw [coeff_psDeriv, hwζ_only _ (by simp [he1]), mul_zero]
        have hdw_eq : subst Φ0 (psDeriv 0 wζ) = subst X (psDeriv 0 wζ) := by
          ext e; rw [coeff_subst hsubV0, coeff_subst (hasSubst_of_constantCoeff_zero constantCoeff_X)]
          refine finsum_congr fun d ↦ ?_
          by_cases hd1 : d 1 ≠ 0
          · rw [hdw_only d hd1, zero_smul, zero_smul]
          · push Not at hd1
            rw [fin2_finsupp_prod d (fun s m ↦ (Φ0 s) ^ m) (fun _ ↦ pow_zero _),
                fin2_finsupp_prod d (fun s m ↦ (X s) ^ m) (fun _ ↦ pow_zero _)]
            simp [Φ0, hd1]
        rw [hdw_eq, subst_self_eq]
      rw [hcomp_Q, hcomp_P, hderiv_self]
      have hsubψ : HasSubst (![X 0, ψ] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
        hasSubst_of_constantCoeff_zero fun j ↦ by
          fin_cases j
          · exact constantCoeff_X 0
          · simpa [coeff_zero_eq_constantCoeff] using hψ_ord 0 (by simp [totalDeg])
      have hcomp_lin : (fun s : Fin 2 ↦ subst ![X 0, ψ] (Φlin s)) = ![X 0, wζ] := by
        funext j; fin_cases j
        · simp [Φlin, subst_X hsubψ]
        · simp only [Fin.mk_one, Φlin, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hc : substAlgHom (R := ℂ) hsubψ (C cζ) = C cζ :=
            AlgHom.commutes (substAlgHom (R := ℂ) hsubψ) cζ
          rw [← substAlgHom_apply hsubψ, map_add, map_mul, substAlgHom_X, substAlgHom_X, hc]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rfl
      have hP_eq : subst ![X 0, ψ] Pdiag = subst ![X 0, wζ] Pζ := by
        simp only [Pdiag]; rw [subst_comp_subst_apply hsubLin hsubψ, hcomp_lin]
      have hQ_eq : subst ![X 0, ψ] Qdiag = subst ![X 0, wζ] Qζ - C cζ * subst ![X 0, wζ] Pζ := by
        dsimp only [Qdiag]
        have hc : substAlgHom (R := ℂ) hsubψ (C cζ) = C cζ :=
          AlgHom.commutes (substAlgHom (R := ℂ) hsubψ) cζ
        rw [← substAlgHom_apply hsubψ, map_sub, map_mul, hc,
          substAlgHom_apply, substAlgHom_apply]
        rw [subst_comp_subst_apply hsubLin hsubψ, hcomp_lin, hP_eq]
      have hdw : psDeriv 0 wζ = C cζ + psDeriv 0 ψ := by
        simp [wζ, psDeriv_add, psDeriv_C_mul, psDeriv_X]
      rw [hP_eq, hQ_eq] at hψ_eq
      rw [hdw]
      linear_combination hψ_eq
    rw [hvan, map_zero]
  rcases hX1_dvd_Qrect with ⟨qQ, hqQ⟩
  have hqQ0 : constantCoeff qQ = μ₂ := by
    have h1 : coeff (Finsupp.single 1 1) Qrect = constantCoeff qQ := by
      rw [hqQ]; change evalU0 (X 1 * qQ) 1 = _
      rw [evalU0_X1_mul qQ 1 le_rfl]; simp [evalU0, coeff_zero_eq_constantCoeff]
    rw [← h1]
    have hP01 : coeff (Finsupp.single 1 1) Prect = 0 :=
      (X0_dvd_iff _).mp ⟨_, hPrect_fac⟩ 1
    have hP00 : constantCoeff Prect = 0 := by
      rw [hPrect_fac, map_mul, constantCoeff_X, zero_mul]
    have hterm : coeff (Finsupp.single 1 1) (psDeriv 0 wζ * Prect) = 0 := by
      change evalU0 (psDeriv 0 wζ * Prect) 1 = 0
      rw [evalU0_mul_min _ _ 1 (fun j hj ↦ by
        have hj0 : j = 0 := by omega
        subst hj0
        rw [evalU0, Finsupp.single_zero, coeff_zero_eq_constantCoeff]
        exact hP00)]
      change constantCoeff (psDeriv 0 wζ) * coeff (Finsupp.single 1 1) Prect = 0
      rw [hP01, mul_zero]
    have hQ01 : coeff (Finsupp.single 1 1) (subst Φrect Qζ) = μ₂ := by
      change evalU0 (subst ![X 0, wζ + X 1] Qζ) 1 = μ₂
      rw [coeff_subst_X0_only hwζ0 hwζ_only 1]
      exact hqζ_01
    simp only [Qrect, map_sub, hQ01, hterm, sub_zero]
  have hPrect_nf : Prect = X 0 * (C μ₁ + (subst Φrect (mvPolyToPowerSeries pζPoly) - C μ₁)) := by
    rw [hPrect_fac]; ring
  have hQrect_nf : Qrect = X 1 * (C μ₂ + (qQ - C μ₂)) := by rw [hqQ]; ring
  rw [hPrect_nf, hQrect_nf] at hdvd_rect
  have hdvd_axis := axis_normal_form_dvd_X0_or_X1 μ₁ μ₂
    (qQ - C μ₂) (subst Φrect (mvPolyToPowerSeries pζPoly) - C μ₁)
    (by simp [map_sub, constantCoeff_C, hqQ0])
    (by simp [map_sub, constantCoeff_C, hPrect_cc])
    hres hRect hhRect0 hdvd_rect
  rcases hdvd_axis with hX0_rect | hX1_rect
  · exfalso
    apply hnotX0
    rw [X0_dvd_iff]
    intro k
    rw [← coeff_subst_X0_only hwζ0 hwζ_only k]
    exact (X0_dvd_iff hRect).mp hX0_rect k
  · have hsubV0 : HasSubst (![X 0, 0] : Fin 2 → MvPowerSeries (Fin 2) ℂ) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        fin_cases j <;> [exact constantCoeff_X 0; exact map_zero _]
    have hcomp_fun : (fun s : Fin 2 ↦ subst ![X 0, 0] (Φrect s)) = ![X 0, wζ] := by
      funext j; fin_cases j
      · simp [Φrect, subst_X hsubV0]
      · simp only [Fin.mk_one, Φrect, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← substAlgHom_apply hsubV0, map_add, substAlgHom_X, substAlgHom_apply]
        change subst ![X 0, 0] wζ + 0 = wζ
        rw [add_zero, subst_X0_only_self hwζ0 hwζ_only 0 (map_zero _)]
    have h0 : subst (![X 0, 0] : Fin 2 → MvPowerSeries (Fin 2) ℂ) hRect = 0 := by
      rcases hX1_rect with ⟨u, hu⟩
      rw [hu, ← substAlgHom_apply hsubV0, map_mul, substAlgHom_X]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul]
    have h1 : subst (![X 0, 0] : Fin 2 → MvPowerSeries (Fin 2) ℂ) hRect =
        subst ![X 0, wζ] h := by
      dsimp only [hRect]; rw [subst_comp_subst_apply hsubRect hsubV0, hcomp_fun]
    rw [← h1]; exact h0

set_option maxHeartbeats 800000 in
-- Large blow-up and shift algebra proof for origin non-dicriticality
/-- **Origin Non-Dicriticality**: For `m ≥ 2` and `lam ∈ (0, 2(m + 1))`, the origin
`[0 : 0 : 1]` of `foliationFm m hm lam` is non-dicritical (every formal separatrix ideal
is either `(X 0)` or `(X 1 - R_ζ)` for one of the `m` roots `ζ^m = 1`). -/
theorem foliationFm_origin_nondicritical {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 2 * ((m + 1 : ℕ) : ℝ)) :
    (foliationFm m hm lam).IsNonDicriticalAt ![0, 0, 1] := by
  classical
  let M : Matrix (Fin 3) (Fin 3) ℂ := 1
  refine ⟨M, by simp [M], fun i ↦ by fin_cases i <;> rfl, ?_⟩
  have hchartA : (foliationFm m hm lam).chartA M = mvPolyToPowerSeries (qmMv m lam) := by
    unfold HomogOneForm.chartA
    congr 1
    apply MvPolynomial.funext
    intro u
    have hsubst : (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i)) = ![u 0, u 1, 1] := by
      funext i; fin_cases i <;> simp [chartLinearSubst, M]
    have hM00 : M 0 0 = 1 := rfl
    have hM10 : M 1 0 = 0 := rfl
    have hM20 : M 2 0 = 0 := rfl
    simp only [map_add, map_mul, MvPolynomial.eval_C, eval_aeval_fin2, hsubst,
      hM00, hM10, hM20, zero_mul, add_zero, one_mul]
    rw [(foliationFm_eval_one hm lam (u 0) (u 1)).1]
    have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    conv_rhs => rw [hu]
    rw [eval_qmMv hm]
  have hchartB : (foliationFm m hm lam).chartB M = -mvPolyToPowerSeries (pmMv m lam) := by
    rw [← mvPolyToPowerSeries_neg']
    unfold HomogOneForm.chartB
    congr 1
    apply MvPolynomial.funext
    intro u
    have hsubst : (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i)) = ![u 0, u 1, 1] := by
      funext i; fin_cases i <;> simp [chartLinearSubst, M]
    have hM01 : M 0 1 = 0 := rfl
    have hM11 : M 1 1 = 1 := rfl
    have hM21 : M 2 1 = 0 := rfl
    simp only [map_add, map_neg, map_mul, MvPolynomial.eval_C, eval_aeval_fin2, hsubst,
      hM01, hM11, hM21, zero_mul, zero_add, add_zero, one_mul]
    rw [(foliationFm_eval_one hm lam (u 0) (u 1)).2.1]
    have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    conv_rhs => rw [hu]
    rw [eval_pmMv hm]
  rw [hchartA, hchartB]
  have hPm_blowX :
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] (pmMv m lam) =
        MvPolynomial.X 0 ^ (m - 1) * pBlowMv m lam := by
    apply MvPolynomial.funext; intro u
    have hv : (fun i ↦ MvPolynomial.eval u (![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] i)) =
        ![u 0, u 1 * u 0] := by funext i; fin_cases i <;> simp [mul_comm]
    rw [eval_aeval_fin2, hv, eval_pmMv hm]
    simp only [map_mul, map_pow, MvPolynomial.eval_X]
    have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    conv_rhs => rw [hu]
    simp only [Matrix.cons_val_zero]
    rw [pBlowMv_eval hm lam (u 0) (u 1)]
  have hQm_blowX :
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] (qmMv m lam) -
        MvPolynomial.X 1 *
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] (pmMv m lam) =
        MvPolynomial.X 0 ^ (m - 1) * qBlowMv m lam := by
    apply MvPolynomial.funext; intro u
    have hv : (fun i ↦ MvPolynomial.eval u (![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] i)) =
        ![u 0, u 1 * u 0] := by funext i; fin_cases i <;> simp [mul_comm]
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X, eval_aeval_fin2, hv]
    rw [eval_qmMv hm, eval_pmMv hm]
    have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    conv_rhs => rw [hu]
    simp only [Matrix.cons_val_zero]
    rw [qBlowMv_eval hm lam (u 0) (u 1)]
  have hQm_blowX_factor :
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] (qmMv m lam) =
        MvPolynomial.X 0 ^ (m - 1) * (qBlowMv m lam + MvPolynomial.X 1 * pBlowMv m lam) := by
    linear_combination hQm_blowX + MvPolynomial.X 1 * hPm_blowX
  have hPm_ord : ∀ d, totalDeg d < m - 1 → coeff d (mvPolyToPowerSeries (pmMv m lam)) = 0 :=
    coeff_eq_zero_of_blowX_pow_dvd hPm_blowX
  have hQm_ord : ∀ d, totalDeg d < m - 1 → coeff d (mvPolyToPowerSeries (qmMv m lam)) = 0 :=
    coeff_eq_zero_of_blowX_pow_dvd hQm_blowX_factor
  have hPm_blowV :
      MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] (pmMv m lam) -
        MvPolynomial.X 0 *
          MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] (qmMv m lam) =
        MvPolynomial.X 1 ^ (m - 1) * pBlowVMv m lam := by
    apply MvPolynomial.funext; intro u
    have hv : (fun i ↦ MvPolynomial.eval u (![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] i)) =
        ![u 0 * u 1, u 1] := by funext i; fin_cases i <;> simp
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X, eval_aeval_fin2, hv]
    rw [eval_pmMv hm, eval_qmMv hm]
    have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    conv_rhs => rw [hu]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [pBlowVMv_eval hm lam (u 0) (u 1)]
  let rootPoly : Polynomial ℂ := Polynomial.X ^ m - 1
  have hrootPoly_ne : rootPoly ≠ 0 := by
    intro h0
    have h1 := congr_arg (Polynomial.eval (0 : ℂ)) h0
    simp [rootPoly, zero_pow (by omega : m ≠ 0)] at h1
  let Zset : Finset ℂ := rootPoly.roots.toFinset
  have hbranch : ∀ ζ : ℂ, ∃ Rζ : MvPowerSeries (Fin 2) ℂ,
      ζ ^ m = 1 →
        constantCoeff Rζ = 0 ∧
        (∀ e, e 1 ≠ 0 → coeff e Rζ = 0) ∧
        ∃ wζ : MvPowerSeries (Fin 2) ℂ,
          Rζ = X 0 * (C ζ + wζ) ∧
          constantCoeff wζ = 0 ∧
          (∀ e, e 1 ≠ 0 → coeff e wζ = 0) ∧
          ∀ h : MvPowerSeries (Fin 2) ℂ,
            constantCoeff h = 0 →
            ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ h) →
            h ∣ (X 0 * mvPolyToPowerSeries
                  (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
                    (pBlowMv m lam)) * psDeriv 0 h +
                mvPolyToPowerSeries
                  (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
                    (qBlowMv m lam)) * psDeriv 1 h) →
            subst ![X 0, wζ] h = 0 := by
    intro ζ
    by_cases hζ : ζ ^ m = 1
    · obtain ⟨wζ, hw0, hw_only, hw_prop⟩ :=
        origin_blowup_branch_for_zeta hm hlam_pos hlam_lt ζ hζ
      refine ⟨X 0 * (C ζ + wζ), fun _ ↦ ⟨by simp [map_mul, constantCoeff_X], ?_,
        wζ, rfl, hw0, hw_only, hw_prop⟩⟩
      intro e he1
      rw [← pow_one (X 0), coeff_X0_pow_mul' 1]
      split_ifs with hle
      · rw [map_add, coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd (by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this; exact this) he1),
          hw_only _ (by simp [he1]), add_zero]
      · rfl
    · exact ⟨0, fun h ↦ absurd h hζ⟩
  choose Rof hRof using hbranch
  let FinSet : Set (Ideal (MvPowerSeries (Fin 2) ℂ)) :=
    {Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℂ)}} ∪
    (fun ζ : ℂ ↦ Ideal.span {X 1 - Rof ζ}) '' (Zset : Set ℂ)
  have hFin : FinSet.Finite :=
    (Set.finite_singleton _).union ((Finset.finite_toSet Zset).image _)
  refine hFin.subset ?_
  rintro I ⟨g, hgirr, hg0, hdvd, rfl⟩
  have hdvd' : g ∣ (mvPolyToPowerSeries (pmMv m lam) * psDeriv 0 g +
      mvPolyToPowerSeries (qmMv m lam) * psDeriv 1 g) := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    linear_combination hk
  by_cases hX0_dvd : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g
  · left
    rcases hX0_dvd with ⟨u, rfl⟩
    have hu : IsUnit u := (hgirr.isUnit_or_isUnit rfl).resolve_left X0_irreducible.not_isUnit
    exact Set.mem_singleton_iff.mpr (le_antisymm
      (Ideal.span_singleton_le_span_singleton.mpr ⟨u, rfl⟩)
      (Ideal.span_singleton_le_span_singleton.mpr ⟨↑hu.unit⁻¹, by
        rw [mul_assoc, hu.mul_val_inv, mul_one]⟩))
  · right
    have hg_ne : g ≠ 0 := hgirr.ne_zero
    have hexDeg := exists_totalDeg_coeff_ne_zero g hg_ne
    set ν := Nat.find hexDeg
    have hν_min : ∀ d, totalDeg d < ν → coeff d g = 0 := fun d hd ↦ by
      by_contra hne; exact Nat.find_min hexDeg hd ⟨d, rfl, hne⟩
    obtain ⟨dg0, hdg0_deg, hdg0_ne⟩ := Nat.find_spec hexDeg
    have hdg0_deg' : totalDeg dg0 = ν := hdg0_deg
    have hν_pos : 1 ≤ ν := by
      by_contra h0
      have hν0 : ν = 0 := by omega
      rw [hν0] at hdg0_deg'
      have hd0 : dg0 = 0 := by
        ext i; fin_cases i <;> simp only [totalDeg] at hdg0_deg' <;> simp <;> omega
      subst hd0; exact hdg0_ne (by simpa [coeff_zero_eq_constantCoeff] using hg0)
    rcases hdvd' with ⟨k, hk⟩
    have hk_ord : ∀ d, totalDeg d < m - 2 → coeff d k = 0 :=
      ord_cofactor_ge hm hν_pos hPm_ord hQm_ord hν_min ⟨dg0, hdg0_deg', hdg0_ne⟩
        (by linear_combination hk)
    let gTilde : MvPowerSeries (Fin 2) ℂ := fun e ↦
      if e 1 ≤ e 0 + ν then
        coeff (Finsupp.single 0 (e 0 + ν - e 1) + Finsupp.single 1 (e 1)) g
      else 0
    have hgTilde_eq : subst ![X 0, X 0 * X 1] g = X 0 ^ ν * gTilde :=
      blowX_factor g ν hν_min
    have hgTilde_bdd : ∀ e, e 0 + ν < e 1 → coeff e gTilde = 0 := fun e he ↦ by
      change (if e 1 ≤ e 0 + ν then _ else 0) = 0
      rw [ite_eq_right_iff.mpr (by omega)]
    let kTilde : MvPowerSeries (Fin 2) ℂ := fun e ↦
      if e 1 ≤ e 0 + (m - 2) then
        coeff (Finsupp.single 0 (e 0 + (m - 2) - e 1) + Finsupp.single 1 (e 1)) k
      else 0
    have hkTilde_eq : subst ![X 0, X 0 * X 1] k = X 0 ^ (m - 2) * kTilde :=
      blowX_factor k (m - 2) hk_ord
    have hkTilde_bdd : ∀ e, e 0 + (m - 2) < e 1 → coeff e kTilde = 0 := fun e he ↦ by
      change (if e 1 ≤ e 0 + (m - 2) then _ else 0) = 0
      rw [ite_eq_right_iff.mpr (by omega)]
    have hsubX0 : ∀ j : Fin 2, constantCoeff (![X 0, X 0 * X 1] j : MvPowerSeries (Fin 2) ℂ) = 0 :=
      fun j ↦ by fin_cases j <;> simp [map_mul, constantCoeff_X]
    have hsubX := hasSubst_of_constantCoeff_zero hsubX0
    have hd0_blow : subst ![X 0, X 0 * X 1] (psDeriv 0 g) +
        X 1 * subst ![X 0, X 0 * X 1] (psDeriv 1 g) =
        C (ν : ℂ) * X 0 ^ (ν - 1) * gTilde + X 0 ^ ν * psDeriv 0 gTilde := by
      have h := congr_arg (psDeriv 0) hgTilde_eq
      rw [psDeriv_subst _ hsubX0 0 g, psDeriv_mul, psDeriv_pow, psDeriv_X] at h
      simp only [↓reduceIte] at h
      have h00 : psDeriv 0 ((![X 0, X 0 * X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) 0) = 1 := by
        simp [psDeriv_X]
      have h01 : psDeriv 0 ((![X 0, X 0 * X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) 1) = X 1 := by
        simp [psDeriv_mul, psDeriv_X]
      rw [h00, h01] at h
      linear_combination h
    have hd1_blow : X 0 * subst ![X 0, X 0 * X 1] (psDeriv 1 g) =
        X 0 ^ ν * psDeriv 1 gTilde := by
      have h := congr_arg (psDeriv 1) hgTilde_eq
      rw [psDeriv_subst _ hsubX0 1 g, psDeriv_mul, psDeriv_pow, psDeriv_X,
        ite_eq_right_iff.mpr (by decide)] at h
      have h10 : psDeriv 1 ((![X 0, X 0 * X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) 0) = 0 := by
        simp [psDeriv_X]
      have h11 : psDeriv 1 ((![X 0, X 0 * X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) 1) = X 0 := by
        simp [psDeriv_mul, psDeriv_X]
      rw [h10, h11] at h
      linear_combination h
    have hcompX : mvPolyToPSAlgHom.comp
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]) =
        MvPolynomial.aeval ![X 0, X 0 * X 1] := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [mvPolyToPSAlgHom_X]
    have hPm_sub : subst ![X 0, X 0 * X 1] (mvPolyToPowerSeries (pmMv m lam)) =
        X 0 ^ (m - 1) * mvPolyToPowerSeries (pBlowMv m lam) := by
      rw [subst_mvPolyToPowerSeries _ hsubX0]
      change MvPolynomial.aeval ![X 0, X 0 * X 1] (pmMv m lam) = _
      rw [← hcompX, AlgHom.comp_apply, hPm_blowX]
      change mvPolyToPSAlgHom (MvPolynomial.X 0 ^ (m - 1) * pBlowMv m lam) = _
      rw [map_mul, map_pow, mvPolyToPSAlgHom_X]
      rfl
    have hQm_sub : subst ![X 0, X 0 * X 1] (mvPolyToPowerSeries (qmMv m lam)) -
        X 1 * subst ![X 0, X 0 * X 1] (mvPolyToPowerSeries (pmMv m lam)) =
        X 0 ^ (m - 1) * mvPolyToPowerSeries (qBlowMv m lam) := by
      rw [subst_mvPolyToPowerSeries _ hsubX0, subst_mvPolyToPowerSeries _ hsubX0]
      change MvPolynomial.aeval ![X 0, X 0 * X 1] (qmMv m lam) -
        X 1 * MvPolynomial.aeval ![X 0, X 0 * X 1] (pmMv m lam) = _
      rw [← hcompX, AlgHom.comp_apply, AlgHom.comp_apply, ← mvPolyToPSAlgHom_X 1,
        ← map_mul, ← map_sub, hQm_blowX]
      change mvPolyToPSAlgHom (MvPolynomial.X 0 ^ (m - 1) * qBlowMv m lam) = _
      rw [map_mul, map_pow, mvPolyToPSAlgHom_X]
      rfl
    have hblow_eq : X 0 * mvPolyToPowerSeries (pBlowMv m lam) * psDeriv 0 gTilde +
        mvPolyToPowerSeries (qBlowMv m lam) * psDeriv 1 gTilde =
        (kTilde - C (ν : ℂ) * mvPolyToPowerSeries (pBlowMv m lam)) * gTilde := by
      have hsub_hk := congr_arg (substAlgHom (R := ℂ) hsubX) hk
      simp only [map_add, map_mul, substAlgHom_apply] at hsub_hk
      rw [hgTilde_eq, hkTilde_eq] at hsub_hk
      have hQ_s : subst ![X 0, X 0 * X 1] (mvPolyToPowerSeries (qmMv m lam)) =
          X 0 ^ (m - 1) * mvPolyToPowerSeries (qBlowMv m lam) +
          X 1 * (X 0 ^ (m - 1) * mvPolyToPowerSeries (pBlowMv m lam)) := by
        linear_combination hQm_sub + X 1 * hPm_sub
      rw [hPm_sub, hQ_s] at hsub_hk
      apply X0_pow_mul_cancel (k := m - 1 + ν)
      have hpow1 : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ (m - 1 + ν) =
          X 0 ^ (m - 1) * X 0 ^ ν := pow_add _ _ _
      have hpow2 : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ (m - 1) * X 0 ^ (ν - 1) * X 0 =
          X 0 ^ (m - 1 + ν) := by
        rw [mul_assoc, ← pow_succ, show ν - 1 + 1 = ν by omega, ← pow_add]
      have hpow3 : (X 0 : MvPowerSeries (Fin 2) ℂ) * X 0 ^ ν * X 0 ^ (m - 2) =
          X 0 ^ (m - 1 + ν) := by
        have : (X 0 : MvPowerSeries (Fin 2) ℂ) * X 0 ^ (m - 2) = X 0 ^ (m - 1) := by
          rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
        calc (X 0 : MvPowerSeries (Fin 2) ℂ) * X 0 ^ ν * X 0 ^ (m - 2) =
              (X 0 * X 0 ^ (m - 2)) * X 0 ^ ν := by ring
          _ = X 0 ^ (m - 1) * X 0 ^ ν := by rw [this]
          _ = X 0 ^ (m - 1 + ν) := (pow_add _ _ _).symm
      linear_combination
        X 0 * hsub_hk
        - (X 0 ^ (m - 1) * mvPolyToPowerSeries (pBlowMv m lam) * X 0) * hd0_blow
        - (X 0 ^ (m - 1) * mvPolyToPowerSeries (qBlowMv m lam)) * hd1_blow
        - (C (ν : ℂ) * mvPolyToPowerSeries (pBlowMv m lam) * gTilde) * hpow2
        + (X 0 * mvPolyToPowerSeries (pBlowMv m lam) * psDeriv 0 gTilde +
            mvPolyToPowerSeries (qBlowMv m lam) * psDeriv 1 gTilde) * hpow1
        + (kTilde * gTilde) * hpow3
    set Pg : Polynomial ℂ := polyAt ν gTilde 0
    have hPg_ne : Pg ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (dg0 1)) h0
      simp only [Pg, polyAt, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      have hdg1_le : dg0 1 ≤ ν := by simp only [totalDeg] at hdg0_deg'; omega
      rw [Finset.sum_eq_single (dg0 1) (fun b _ hb ↦ by simp [hb.symm])
        (fun hnot ↦ by simp at hnot; omega)] at hc
      simp only [↓reduceIte, mul_one] at hc
      have hcoeff_gT : coeff (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 (dg0 1)) gTilde =
          coeff dg0 g := by
        let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 (dg0 1)
        change (if e0 1 ≤ e0 0 + ν then
            coeff (Finsupp.single 0 (e0 0 + ν - e0 1) + Finsupp.single 1 (e0 1)) g
          else 0) = coeff dg0 g
        have he0_0 : e0 0 = 0 := by simp [e0]
        have he0_1 : e0 1 = dg0 1 := by simp [e0]
        simp only [he0_0, he0_1, zero_add, hdg1_le, ↓reduceIte]
        have hdg_eq : Finsupp.single (0 : Fin 2) (ν - dg0 1) + Finsupp.single 1 (dg0 1) = dg0 := by
          ext i; fin_cases i <;> simp only [totalDeg] at hdg0_deg' <;> simp ; omega
        rw [hdg_eq]
      rw [hcoeff_gT] at hc
      exact hdg0_ne hc
    have hPg_dvd : Pg ∣ Polynomial.C (m : ℂ) * (1 - Polynomial.X ^ m) * Pg.derivative := by
      set Kg : Polynomial ℂ := polyAt (m - 2) kTilde 0 -
        Polynomial.C (ν : ℂ) * polyAt m (mvPolyToPowerSeries (pBlowMv m lam)) 0
      refine ⟨Kg, ?_⟩
      ext r
      have h0 := congr_arg (fun f ↦ evalU0 f r) hblow_eq
      have hX0z : evalU0 (X 0 * mvPolyToPowerSeries (pBlowMv m lam) * psDeriv 0 gTilde) r = 0 :=
        (X0_dvd_iff _).mp ⟨mvPolyToPowerSeries (pBlowMv m lam) * psDeriv 0 gTilde, by ring⟩ r
      rw [evalU0, map_add] at h0
      change evalU0 (X 0 * mvPolyToPowerSeries (pBlowMv m lam) * psDeriv 0 gTilde) r +
        evalU0 (mvPolyToPowerSeries (qBlowMv m lam) * psDeriv 1 gTilde) r =
        evalU0 ((kTilde - C (ν : ℂ) * mvPolyToPowerSeries (pBlowMv m lam)) * gTilde) r at h0
      rw [hX0z, zero_add] at h0
      have hevalU0_poly : ∀ (d : ℕ) (f : MvPowerSeries (Fin 2) ℂ),
          (∀ e, e 0 + d < e 1 → coeff e f = 0) →
          ∀ j : ℕ, evalU0 f j = (polyAt d f 0).coeff j := by
        intro d f hf j
        simp only [polyAt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hj : j < 0 + d + 1
        · rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
            (fun hnot ↦ by simp at hnot; omega)]
          simp [evalU0]
        · have h0' : (∑ x ∈ Finset.range (0 + d + 1),
              coeff (Finsupp.single 0 0 + Finsupp.single 1 x) f *
                if j = x then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              simp only [Finset.mem_range] at hx
              rw [ite_eq_right_iff.mpr (by omega), mul_zero]
          rw [h0']
          exact hf _ (by simp; omega)
      have hevalU0_mul : ∀ (d₁ d₂ : ℕ) (f₁ f₂ : MvPowerSeries (Fin 2) ℂ),
          (∀ e, e 0 + d₁ < e 1 → coeff e f₁ = 0) →
          (∀ e, e 0 + d₂ < e 1 → coeff e f₂ = 0) →
          evalU0 (f₁ * f₂) r = (polyAt d₁ f₁ 0 * polyAt d₂ f₂ 0).coeff r := by
        intro d₁ d₂ f₁ f₂ hf₁ hf₂
        rw [evalU0, coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_bij (fun x _ ↦ (x.1 1, x.2 1)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx; simpa using this
        · intro x hx y hy hxy
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
          have hx0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
          have hy0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hy
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            add_eq_zero] at hx0 hy0
          have h1 := (Prod.mk.inj hxy).1
          have h2 := (Prod.mk.inj hxy).2
          refine Prod.ext ?_ ?_
          · ext i; fin_cases i
            · exact hx0.1.trans hy0.1.symm
            · exact h1
          · ext i; fin_cases i
            · exact hx0.2.trans hy0.2.symm
            · exact h2
        · intro ab hab
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          refine ⟨(Finsupp.single 1 ab.1, Finsupp.single 1 ab.2), ?_, by simp⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          ext i; fin_cases i <;> simp [hab]
        · intro x hx
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          have hx0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            add_eq_zero] at hx0
          have hx1 : x.1 = Finsupp.single 1 (x.1 1) := by
            ext i; fin_cases i
            · simpa using hx0.1
            · simp
          have hx2 : x.2 = Finsupp.single 1 (x.2 1) := by
            ext i; fin_cases i
            · simpa using hx0.2
            · simp
          rw [hx1, hx2]
          change evalU0 f₁ (x.1 1) * evalU0 f₂ (x.2 1) =
            (polyAt d₁ f₁ 0).coeff ((Finsupp.single (1 : Fin 2) (x.1 1)) 1) *
              (polyAt d₂ f₂ 0).coeff ((Finsupp.single (1 : Fin 2) (x.2 1)) 1)
          simp only [Finsupp.single_eq_same]
          rw [hevalU0_poly d₁ f₁ hf₁, hevalU0_poly d₂ f₂ hf₂]
      have hqB_bdd : ∀ e, e 0 + m < e 1 → coeff e (mvPolyToPowerSeries (qBlowMv m lam)) = 0 := by
        intro e he; by_contra hne
        have := qBlowMv_support_bound hm lam e (MvPolynomial.mem_support_iff.mpr hne); omega
      have hpB_bdd : ∀ e, e 0 + m < e 1 → coeff e (mvPolyToPowerSeries (pBlowMv m lam)) = 0 := by
        intro e he; by_contra hne
        have := pBlowMv_support_bound hm lam e (MvPolynomial.mem_support_iff.mpr hne); omega
      have hdgT_bdd : ∀ e, e 0 + ν < e 1 → coeff e (psDeriv 1 gTilde) = 0 := fun e he ↦ by
        rw [coeff_psDeriv, hgTilde_bdd _ (by simp; omega), mul_zero]
      have hK_bdd : ∀ e, e 0 + m < e 1 →
          coeff e (kTilde - C (ν : ℂ) * mvPolyToPowerSeries (pBlowMv m lam)) = 0 := fun e he ↦ by
        rw [map_sub, coeff_C_mul, hkTilde_bdd e (by omega), hpB_bdd e he, mul_zero, sub_zero]
      rw [hevalU0_mul m ν _ _ hqB_bdd hdgT_bdd, hevalU0_mul m ν _ _ hK_bdd hgTilde_bdd] at h0
      have hqB_poly : polyAt m (mvPolyToPowerSeries (qBlowMv m lam)) 0 =
          Polynomial.C (m : ℂ) * (1 - Polynomial.X ^ m) := by
        ext j
        rw [← hevalU0_poly m _ hqB_bdd j]
        change (qBlowMv m lam).coeff (Finsupp.single 1 j) = _
        unfold qBlowMv
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        have hX0_z : (MvPolynomial.X 0 *
            (MvPolynomial.C ((m + 1 : ℕ) : ℂ) * (1 + 2 * MvPolynomial.X 1 ^ (m + 1)) -
              MvPolynomial.C ((lam : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) *
                MvPolynomial.X 1 * (2 * MvPolynomial.X 1 + 1)) :
              MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 1 j) = 0 :=
          coeff_X0_mul_eq_zero_of_zero _ (Finsupp.single 1 j) (by simp)
        rw [hX0_z, add_zero, MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_sub,
          Finsupp.sub_apply, MvPolynomial.coeff_one, MvPolynomial.X, MvPolynomial.monomial_pow,
          MvPolynomial.coeff_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
          Polynomial.coeff_one, Polynomial.coeff_X_pow]
        congr 1; congr 1
        · by_cases hj : j = 0
          · subst hj; simp
          · have hne' : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 j := fun h ↦ hj (by
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simpa using this.symm)
            simp [hj, hne']
        · by_cases hj : j = m
          · subst hj; simp
          · have hne' : Finsupp.single (1 : Fin 2) m ≠ Finsupp.single 1 j := fun h ↦ hj (by
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simpa using this.symm)
            simp [hj, hne']
      have hdgT_poly : polyAt ν (psDeriv 1 gTilde) 0 = Pg.derivative := by
        ext j
        rw [← hevalU0_poly ν _ hdgT_bdd j, Polynomial.coeff_derivative,
          ← hevalU0_poly ν _ hgTilde_bdd (j + 1)]
        simp only [evalU0, coeff_psDeriv, Finsupp.single_eq_same]
        have hadd : Finsupp.single (1 : Fin 2) j + Finsupp.single 1 1 = Finsupp.single 1 (j + 1) := by
          ext i; fin_cases i <;> simp
        rw [hadd]; push_cast; ring
      have hKg_poly : polyAt m (kTilde - C (ν : ℂ) * mvPolyToPowerSeries (pBlowMv m lam)) 0 = Kg := by
        rw [sub_eq_add_neg, polyAt_add, polyAt_neg, polyAt_C_mul,
          polyAt_eq_of_le (by omega : m - 2 ≤ m) kTilde hkTilde_bdd 0]
        rfl
      rw [hqB_poly, hdgT_poly, hKg_poly, mul_comm Kg Pg] at h0
      exact h0
    have hPg_deg : 1 ≤ Pg.natDegree := by
      by_contra h0
      have hdeg0 : Pg.natDegree = 0 := by omega
      have hPgC : Pg = Polynomial.C (Pg.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      set c₀ : ℂ := Pg.coeff 0
      have hc₀_ne : c₀ ≠ 0 := fun hc ↦ hPg_ne (by rw [hPgC, hc, Polynomial.C_0])
      have hcoeff_j : ∀ j : ℕ, j ≤ ν →
          coeff (Finsupp.single 0 (ν - j) + Finsupp.single 1 j) g =
            if j = 0 then c₀ else 0 := by
        intro j hj
        have h1 : Pg.coeff j = coeff (Finsupp.single 0 (ν - j) + Finsupp.single 1 j) g := by
          simp only [Pg, polyAt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
            (fun hnot ↦ by simp at hnot; omega)]
          simp only [↓reduceIte, mul_one]
          let ej : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 j
          change (if ej 1 ≤ ej 0 + ν then
              coeff (Finsupp.single 0 (ej 0 + ν - ej 1) + Finsupp.single 1 (ej 1)) g
            else 0) = _
          have hej0 : ej 0 = 0 := by simp [ej]
          have hej1 : ej 1 = j := by simp [ej]
          simp only [hej0, hej1, zero_add, hj, ↓reduceIte]
        rw [← h1, hPgC, Polynomial.coeff_C]
      let gTildeV : MvPowerSeries (Fin 2) ℂ := fun e ↦
        if e 0 ≤ e 1 + ν then
          coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 + ν - e 0)) g
        else 0
      have hgTildeV_eq : subst ![X 0 * X 1, X 1] g = X 1 ^ ν * gTildeV :=
        blowV_factor g ν hν_min
      let kTildeV : MvPowerSeries (Fin 2) ℂ := fun e ↦
        if e 0 ≤ e 1 + (m - 2) then
          coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 + (m - 2) - e 0)) k
        else 0
      have hkTildeV_eq : subst ![X 0 * X 1, X 1] k = X 1 ^ (m - 2) * kTildeV :=
        blowV_factor k (m - 2) hk_ord
      have hsubV0 : ∀ j : Fin 2, constantCoeff (![X 0 * X 1, X 1] j : MvPowerSeries (Fin 2) ℂ) = 0 :=
        fun j ↦ by fin_cases j <;> simp [map_mul, constantCoeff_X]
      have hsubV := hasSubst_of_constantCoeff_zero hsubV0
      have hd0V : X 1 * subst ![X 0 * X 1, X 1] (psDeriv 0 g) = X 1 ^ ν * psDeriv 0 gTildeV := by
        have h := congr_arg (psDeriv 0) hgTildeV_eq
        rw [psDeriv_subst _ hsubV0 0 g, psDeriv_mul, psDeriv_pow, psDeriv_X,
          ite_eq_right_iff.mpr (by decide)] at h
        have h00 : psDeriv 0 ((![X 0 * X 1, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) 0) = X 1 := by
          simp [psDeriv_mul, psDeriv_X]
        have h01 : psDeriv 0 ((![X 0 * X 1, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) 1) = 0 := by
          simp [psDeriv_X]
        rw [h00, h01] at h; linear_combination h
      have hd1V : X 0 * subst ![X 0 * X 1, X 1] (psDeriv 0 g) +
          subst ![X 0 * X 1, X 1] (psDeriv 1 g) =
          C (ν : ℂ) * X 1 ^ (ν - 1) * gTildeV + X 1 ^ ν * psDeriv 1 gTildeV := by
        have h := congr_arg (psDeriv 1) hgTildeV_eq
        rw [psDeriv_subst _ hsubV0 1 g, psDeriv_mul, psDeriv_pow, psDeriv_X] at h
        simp only [↓reduceIte] at h
        have h10 : psDeriv 1 ((![X 0 * X 1, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) 0) = X 0 := by
          simp [psDeriv_mul, psDeriv_X]
        have h11 : psDeriv 1 ((![X 0 * X 1, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℂ) 1) = 1 := by
          simp [psDeriv_X]
        rw [h10, h11] at h; linear_combination h
      have hcompV : mvPolyToPSAlgHom.comp
          (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]) =
          MvPolynomial.aeval ![X 0 * X 1, X 1] := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [mvPolyToPSAlgHom_X]
      have hPmV_sub : subst ![X 0 * X 1, X 1] (mvPolyToPowerSeries (pmMv m lam)) -
          X 0 * subst ![X 0 * X 1, X 1] (mvPolyToPowerSeries (qmMv m lam)) =
          X 1 ^ (m - 1) * mvPolyToPowerSeries (pBlowVMv m lam) := by
        rw [subst_mvPolyToPowerSeries _ hsubV0, subst_mvPolyToPowerSeries _ hsubV0]
        change MvPolynomial.aeval ![X 0 * X 1, X 1] (pmMv m lam) -
          X 0 * MvPolynomial.aeval ![X 0 * X 1, X 1] (qmMv m lam) = _
        rw [← hcompV, AlgHom.comp_apply, AlgHom.comp_apply, ← mvPolyToPSAlgHom_X 0,
          ← map_mul, ← map_sub, hPm_blowV]
        change mvPolyToPSAlgHom (MvPolynomial.X 1 ^ (m - 1) * pBlowVMv m lam) = _
        rw [map_mul, map_pow, mvPolyToPSAlgHom_X]
        rfl
      have hQmV_factor : ∃ qV : MvPowerSeries (Fin 2) ℂ,
          subst ![X 0 * X 1, X 1] (mvPolyToPowerSeries (qmMv m lam)) = X 1 ^ (m - 1) * qV :=
        ⟨_, blowV_factor (mvPolyToPowerSeries (qmMv m lam)) (m - 1) hQm_ord⟩
      rcases hQmV_factor with ⟨qV, hqV⟩
      have hblowV_eq : mvPolyToPowerSeries (pBlowVMv m lam) * psDeriv 0 gTildeV +
          X 1 * qV * psDeriv 1 gTildeV = (kTildeV - C (ν : ℂ) * qV) * gTildeV := by
        have hsub_hk := congr_arg (substAlgHom (R := ℂ) hsubV) hk
        simp only [map_add, map_mul, substAlgHom_apply] at hsub_hk
        rw [hgTildeV_eq, hkTildeV_eq] at hsub_hk
        have hP_s : subst ![X 0 * X 1, X 1] (mvPolyToPowerSeries (pmMv m lam)) =
            X 1 ^ (m - 1) * mvPolyToPowerSeries (pBlowVMv m lam) + X 0 * (X 1 ^ (m - 1) * qV) := by
          linear_combination hPmV_sub + X 0 * hqV
        rw [hP_s, hqV] at hsub_hk
        apply X1_pow_mul_cancel (k := m - 1 + ν)
        have hpow1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ^ (m - 1 + ν) =
            X 1 ^ (m - 1) * X 1 ^ ν := pow_add _ _ _
        have hpow2 : (X 1 : MvPowerSeries (Fin 2) ℂ) ^ (m - 1) * X 1 ^ (ν - 1) * X 1 =
            X 1 ^ (m - 1 + ν) := by
          rw [mul_assoc, ← pow_succ, show ν - 1 + 1 = ν by omega, ← pow_add]
        have hpow3 : (X 1 : MvPowerSeries (Fin 2) ℂ) * X 1 ^ ν * X 1 ^ (m - 2) =
            X 1 ^ (m - 1 + ν) := by
          have : (X 1 : MvPowerSeries (Fin 2) ℂ) * X 1 ^ (m - 2) = X 1 ^ (m - 1) := by
            rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
          calc (X 1 : MvPowerSeries (Fin 2) ℂ) * X 1 ^ ν * X 1 ^ (m - 2) =
                (X 1 * X 1 ^ (m - 2)) * X 1 ^ ν := by ring
            _ = X 1 ^ (m - 1) * X 1 ^ ν := by rw [this]
            _ = X 1 ^ (m - 1 + ν) := (pow_add _ _ _).symm
        linear_combination
          X 1 * hsub_hk
          - (X 1 ^ (m - 1) * mvPolyToPowerSeries (pBlowVMv m lam)) * hd0V
          - (X 1 ^ (m - 1) * qV * X 1) * hd1V
          - (C (ν : ℂ) * qV * gTildeV) * hpow2
          + (mvPolyToPowerSeries (pBlowVMv m lam) * psDeriv 0 gTildeV +
              X 1 * qV * psDeriv 1 gTildeV) * hpow1
          + (kTildeV * gTildeV) * hpow3
      have hevV := congr_arg (fun f ↦ evalV0 f (ν - 1)) hblowV_eq
      have hX1z : evalV0 (X 1 * qV * psDeriv 1 gTildeV) (ν - 1) = 0 :=
        (X1_dvd_iff _).mp ⟨qV * psDeriv 1 gTildeV, by ring⟩ (ν - 1)
      have hgV_eval : ∀ r : ℕ, evalV0 gTildeV r = if r = ν then c₀ else 0 := by
        intro r
        change (if (Finsupp.single (0 : Fin 2) r) 0 ≤ (Finsupp.single (0 : Fin 2) r) 1 + ν then
          coeff (Finsupp.single 0 ((Finsupp.single (0 : Fin 2) r) 0) +
            Finsupp.single 1 ((Finsupp.single (0 : Fin 2) r) 1 + ν -
              (Finsupp.single (0 : Fin 2) r) 0)) g
          else 0) = _
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          zero_add]
        by_cases hr : r ≤ ν
        · simp only [hr, ↓reduceIte]
          have h1 := hcoeff_j (ν - r) (by omega)
          have hsub' : ν - (ν - r) = r := by omega
          rw [hsub'] at h1
          rw [h1]
          by_cases hrν : r = ν
          · subst hrν; simp
          · have hne' : ν - r ≠ 0 := by omega
            simp [hrν, hne']
        · simp [hr, show r ≠ ν by omega]
      have hRHS_0 : evalV0 ((kTildeV - C (ν : ℂ) * qV) * gTildeV) (ν - 1) = 0 := by
        rw [evalV0, coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
        have hx0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
        simp at hx0 hx1
        have hx2_eq : x.2 = Finsupp.single 0 (x.2 0) := by ext i; fin_cases i <;> simp ; omega
        rw [hx2_eq]
        change _ * evalV0 gTildeV (x.2 0) = 0
        rw [hgV_eval, ite_eq_right_iff.mpr (by omega), mul_zero]
      have hLHS_val : evalV0 (mvPolyToPowerSeries (pBlowVMv m lam) * psDeriv 0 gTildeV) (ν - 1) =
          (m : ℂ) * (ν : ℂ) * c₀ := by
        have hdgV : ∀ r < ν - 1, evalV0 (psDeriv 0 gTildeV) r = 0 := fun r hr ↦ by
          simp only [evalV0, coeff_psDeriv, Finsupp.single_eq_same]
          have hadd : Finsupp.single (0 : Fin 2) r + Finsupp.single 0 1 = Finsupp.single 0 (r + 1) := by
            ext i; fin_cases i <;> simp
          rw [hadd]
          change ((r + 1 : ℕ) : ℂ) * evalV0 gTildeV (r + 1) = 0
          rw [hgV_eval, ite_eq_right_iff.mpr (by omega), mul_zero]
        rw [evalV0_mul_min _ _ (ν - 1) hdgV]
        have hpV0 : constantCoeff (mvPolyToPowerSeries (pBlowVMv m lam)) = (m : ℂ) := by
          rw [← coeff_zero_eq_constantCoeff]
          change (pBlowVMv m lam).coeff 0 = (m : ℂ)
          rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
          simp [pBlowVMv, zero_pow (by omega : m ≠ 0)]
        have hdgV_top : evalV0 (psDeriv 0 gTildeV) (ν - 1) = (ν : ℂ) * c₀ := by
          simp only [evalV0, coeff_psDeriv, Finsupp.single_eq_same]
          have hadd : Finsupp.single (0 : Fin 2) (ν - 1) + Finsupp.single 0 1 = Finsupp.single 0 ν := by
            ext i; fin_cases i <;> simp ; omega
          rw [hadd]
          change ((ν - 1 + 1 : ℕ) : ℂ) * evalV0 gTildeV ν = _
          rw [hgV_eval]; simp [show ν - 1 + 1 = ν by omega]
        rw [hpV0, hdgV_top]; ring
      rw [evalV0, map_add] at hevV
      change evalV0 (mvPolyToPowerSeries (pBlowVMv m lam) * psDeriv 0 gTildeV) (ν - 1) +
        evalV0 (X 1 * qV * psDeriv 1 gTildeV) (ν - 1) =
        evalV0 ((kTildeV - C (ν : ℂ) * qV) * gTildeV) (ν - 1) at hevV
      rw [hLHS_val, hX1z, add_zero, hRHS_0] at hevV
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (Nat.cast_ne_zero.mpr (by omega))) hc₀_ne hevV
    obtain ⟨ζ, hζ_root, hζ_pow⟩ := poly_dvd_deriv_imp_root hPg_ne hPg_deg (by omega) hPg_dvd
    have hζ_mem : ζ ∈ Zset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hrootPoly_ne).mpr (by
        simp [Polynomial.IsRoot, rootPoly, hζ_pow]))
    obtain ⟨hR0, hR_only, wζ, hR_eq, hw0, hw_only, hw_prop⟩ := hRof ζ hζ_pow
    set hζ := shiftX1 ζ ν gTilde
    have hhζ0 : constantCoeff hζ = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_shiftX1]
      simpa [Pg, Polynomial.coeff_zero_eq_eval_zero] using hζ_root
    have hhζ_notX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ hζ) := by
      intro hd
      have h0 : Pg.comp (Polynomial.X + Polynomial.C ζ) = 0 := by
        ext k
        rw [Polynomial.coeff_zero]
        have h' := (X0_dvd_iff hζ).mp hd k
        rw [evalU0, coeff_shiftX1] at h'
        simpa [Pg] using h'
      have h1 : Pg = 0 := by
        have hcomp := congr_arg (fun p : Polynomial ℂ ↦ p.comp (Polynomial.X - Polynomial.C ζ)) h0
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at hcomp
        exact hcomp
      exact hPg_ne h1
    have hhζ_dvd : hζ ∣ (X 0 * mvPolyToPowerSeries
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
            (pBlowMv m lam)) * psDeriv 0 hζ +
        mvPolyToPowerSeries
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
            (qBlowMv m lam)) * psDeriv 1 hζ) := by
      have hsh := congr_arg (shiftX1 ζ (m + ν)) hblow_eq
      have hX0_pB_bdd : ∀ e, e 0 + (m - 1) < e 1 →
          coeff e (X 0 * mvPolyToPowerSeries (pBlowMv m lam)) = 0 := by
        intro e he
        rw [← pow_one (X 0), coeff_X0_pow_mul' 1]
        split_ifs with hle
        · by_contra hne
          have h1 := pBlowMv_support_bound hm lam _ (MvPolynomial.mem_support_iff.mpr hne)
          simp at h1; omega
        · rfl
      have hX0_pB_sh : shiftX1 ζ (m - 1) (X 0 * mvPolyToPowerSeries (pBlowMv m lam)) =
          X 0 * mvPolyToPowerSeries
            (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
              (pBlowMv m lam)) := by
        have h1 : X 0 * mvPolyToPowerSeries (pBlowMv m lam) =
            mvPolyToPowerSeries (MvPolynomial.X 0 * pBlowMv m lam) := by
          rw [mul_comm, ← mvPolyToPowerSeries_mul_X, mul_comm (pBlowMv m lam)]
        rw [h1, shiftX1_mvPolyToPowerSeries ζ (m - 1)]
        · rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, mul_comm,
            mvPolyToPowerSeries_mul_X, mul_comm]
        · intro e he
          have hne := MvPolynomial.mem_support_iff.mp he
          rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_mul_monomial'] at hne
          split_ifs at hne with hle
          · simp only [mul_one] at hne
            have hb := pBlowMv_support_bound hm lam _ (MvPolynomial.mem_support_iff.mpr hne)
            simp at hb hle; omega
          · exact absurd rfl hne
      have hqB_sh : shiftX1 ζ m (mvPolyToPowerSeries (qBlowMv m lam)) =
          mvPolyToPowerSeries
            (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
              (qBlowMv m lam)) :=
        shiftX1_mvPolyToPowerSeries ζ m _ (qBlowMv_support_bound hm lam)
      have hdg0_bdd : ∀ e, e 0 + (ν + 1) < e 1 → coeff e (psDeriv 0 gTilde) = 0 := fun e he ↦ by
        rw [coeff_psDeriv, hgTilde_bdd _ (by simp; omega), mul_zero]
      have hdg1_bdd : ∀ e, e 0 + ν < e 1 → coeff e (psDeriv 1 gTilde) = 0 := fun e he ↦ by
        rw [coeff_psDeriv, hgTilde_bdd _ (by simp; omega), mul_zero]
      have hqB_bdd' : ∀ e, e 0 + m < e 1 → coeff e (mvPolyToPowerSeries (qBlowMv m lam)) = 0 := by
        intro e he; by_contra hne
        have := qBlowMv_support_bound hm lam e (MvPolynomial.mem_support_iff.mpr hne); omega
      have hK_bdd' : ∀ e, e 0 + m < e 1 →
          coeff e (kTilde - C (ν : ℂ) * mvPolyToPowerSeries (pBlowMv m lam)) = 0 := fun e he ↦ by
        rw [map_sub, coeff_C_mul, hkTilde_bdd e (by omega)]
        have hp : coeff e (mvPolyToPowerSeries (pBlowMv m lam)) = 0 := by
          by_contra hne
          have := pBlowMv_support_bound hm lam e (MvPolynomial.mem_support_iff.mpr hne); omega
        rw [hp, mul_zero, sub_zero]
      rw [shiftX1_add, shiftX1_mul ζ _ _ hK_bdd' hgTilde_bdd] at hsh
      have hterm1 : shiftX1 ζ (m + ν)
          (X 0 * mvPolyToPowerSeries (pBlowMv m lam) * psDeriv 0 gTilde) =
          X 0 * mvPolyToPowerSeries
            (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
              (pBlowMv m lam)) * psDeriv 0 hζ := by
        rw [show m + ν = (m - 1) + (ν + 1) by omega,
          shiftX1_mul ζ _ _ hX0_pB_bdd hdg0_bdd, hX0_pB_sh, ← psDeriv0_shiftX1]
      have hterm2 : shiftX1 ζ (m + ν)
          (mvPolyToPowerSeries (qBlowMv m lam) * psDeriv 1 gTilde) =
          mvPolyToPowerSeries
            (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
              (qBlowMv m lam)) * psDeriv 1 hζ := by
        rw [shiftX1_mul ζ _ _ hqB_bdd' hdg1_bdd, hqB_sh, ← psDeriv1_shiftX1 ζ ν gTilde hgTilde_bdd]
      rw [hterm1, hterm2] at hsh
      exact ⟨shiftX1 ζ m (kTilde - C (ν : ℂ) * mvPolyToPowerSeries (pBlowMv m lam)),
        by rw [mul_comm hζ]; exact hsh⟩
    have hvan_hζ : subst ![X 0, wζ] hζ = 0 := hw_prop hζ hhζ0 hhζ_notX0 hhζ_dvd
    have hvan_g : subst ![X 0, Rof ζ] g = 0 := by
      rw [hR_eq, blow_subst_shiftX1_eq g ν hν_min ζ wζ hw0 hw_only, hvan_hζ, mul_zero]
    have hdvd_R : (X 1 - Rof ζ) ∣ g := subst_X1_sub_R_dvd hR0 hR_only hvan_g
    rcases hdvd_R with ⟨u, rfl⟩
    have hnu_R : ¬ IsUnit (X 1 - Rof ζ) := by
      intro hu
      have h0 := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
      simp only [map_sub, constantCoeff_X, hR0, sub_zero] at h0
      exact zero_ne_one (isUnit_zero_iff.mp h0)
    have hu : IsUnit u := (hgirr.isUnit_or_isUnit rfl).resolve_left hnu_R
    refine ⟨ζ, hζ_mem, ?_⟩
    exact le_antisymm
      (Ideal.span_singleton_le_span_singleton.mpr ⟨↑hu.unit⁻¹, by
        rw [mul_assoc, hu.mul_val_inv, mul_one]⟩)
      (Ideal.span_singleton_le_span_singleton.mpr ⟨u, rfl⟩)

/-! ## Complete Unconditional Proof of Theorem 1.3(2) -/

private lemma FmHom_isReal (m : ℕ) : ∀ e, ((FmHom m).coeff e).im = 0 := by
  have hXmul : ∀ (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ),
      (∀ e, (p.coeff e).im = 0) → ∀ e, ((MvPolynomial.X i * p).coeff e).im = 0 := by
    intro i p hp e
    rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_mul_monomial']
    split_ifs with h
    · simpa using hp (e - Finsupp.single i 1)
    · simp
  have hXpow : ∀ (i : Fin 3) (k : ℕ) (e : Fin 3 →₀ ℕ),
      (((MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) ^ k).coeff e).im = 0 := by
    intro i k
    induction k with
    | zero =>
      intro e
      rw [pow_zero, MvPolynomial.coeff_one]
      split_ifs <;> simp
    | succ k ih =>
      intro e
      rw [pow_succ']
      exact hXmul i _ ih e
  intro e
  unfold FmHom
  have hsub : ∀ e', (((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ^ m -
      MvPolynomial.X 1 ^ m).coeff e').im = 0 := fun e' ↦ by
    rw [MvPolynomial.coeff_sub, Complex.sub_im, hXpow 0 m e', hXpow 1 m e', sub_zero]
  have h2mul : ((2 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ (m + 1)).coeff e).im = 0 := by
    rw [two_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Complex.add_im, hXpow 1 (m + 1) e, add_zero]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Complex.add_im, Complex.add_im,
    hXmul 2 _ hsub e, hXpow 0 (m + 1) e, h2mul]
  ring

/-- **Theorem 1.3(2) (Complete Unconditional Proof)**: For every `m ≥ 2`, there exists a
real saturated degree-`m` foliation `ω = foliationFm m hm lam` on `ℂℙ²` admitting the
real irreducible degree-`(m + 1)` non-dicritical invariant algebraic curve `F = FmHom m`. -/
theorem theorem_1_3_part2_existence_full {m : ℕ} (hm : 2 ≤ m) :
    ∃ (ω : HomogOneForm m) (F : MvPolynomial (Fin 3) ℂ),
      ω.IsSaturated ∧ ω.IsReal ∧ (∀ e, (F.coeff e).im = 0) ∧
      F.IsHomogeneous (m + 1) ∧ Irreducible F ∧ ω.IsNonDicriticalCurve F := by
  obtain ⟨lam, hlam_pos, hlam_lt, hgood⟩ := exists_good_lam_smooth_nondicritical hm
  have hlam0 : lam ≠ 0 := ne_of_gt hlam_pos
  refine ⟨foliationFm m hm lam, FmHom m,
    foliationFm_isSaturated hm hlam0,
    foliationFm_isReal hm lam,
    FmHom_isReal m,
    FmHom_isHomogeneous hm,
    FmHom_irreducible hm,
    (FmHom_irreducible hm).ne_zero,
    (FmHom_irreducible hm).squarefree,
    foliationFm_invariant_FmHom hm lam, ?_⟩
  intro p hpF hsing
  by_cases hp2 : p 2 = 0
  · exact False.elim (foliationFm_Linf_empty hm hlam0 p hsing.1 hp2 hpF hsing.2.1)
  · set x₀ : ℂ := p 0 / p 2
    set y₀ : ℂ := p 1 / p 2
    have hscale : p = p 2 • ![x₀, y₀, 1] := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, x₀]
        exact (mul_div_cancel₀ _ hp2).symm
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul, y₀]
        exact (mul_div_cancel₀ _ hp2).symm
      · simp
    have hF_aff : fmPoly m x₀ y₀ = 0 := by
      have hF_eval : MvPolynomial.eval ![x₀, y₀, 1] (FmHom m) = fmPoly m x₀ y₀ := by
        simp only [FmHom, fmPoly, map_add, map_sub, map_mul, map_pow, map_ofNat,
          MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, one_mul]
        ring
      rw [← hF_eval]
      have hhom := FmHom_isHomogeneous hm
      have hsc : MvPolynomial.eval p (FmHom m) =
          p 2 ^ (m + 1) * MvPolynomial.eval ![x₀, y₀, 1] (FmHom m) := by
        rw [hscale, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hdeg : e 0 + e 1 + e 2 = m + 1 := by
          have h := hhom (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at h
          simpa using h
        rw [Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [← hdeg, pow_add, pow_add]; ring
      rw [hsc] at hpF
      exact (mul_eq_zero.mp hpF).resolve_left (pow_ne_zero _ hp2)
    have hsing_aff : (foliationFm m hm lam).IsSingularAt ![x₀, y₀, 1] := by
      refine ⟨fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
        (by have := congr_fun h0 2; simp at this), ?_, ?_, ?_⟩
      · have hhom := (foliationFm m hm lam).homA
        have hsc : MvPolynomial.eval p (foliationFm m hm lam).A =
            p 2 ^ (m + 1) * MvPolynomial.eval ![x₀, y₀, 1] (foliationFm m hm lam).A := by
          rw [hscale, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hdeg : e 0 + e 1 + e 2 = m + 1 := by
            have h := hhom (MvPolynomial.mem_support_iff.mp he)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at h
            simpa using h
          rw [Fin.prod_univ_three, Fin.prod_univ_three]
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [← hdeg, pow_add, pow_add]; ring
        have hA := hsing.2.1
        rw [hsc] at hA
        exact (mul_eq_zero.mp hA).resolve_left (pow_ne_zero _ hp2)
      · have hhom := (foliationFm m hm lam).homB
        have hsc : MvPolynomial.eval p (foliationFm m hm lam).B =
            p 2 ^ (m + 1) * MvPolynomial.eval ![x₀, y₀, 1] (foliationFm m hm lam).B := by
          rw [hscale, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hdeg : e 0 + e 1 + e 2 = m + 1 := by
            have h := hhom (MvPolynomial.mem_support_iff.mp he)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at h
            simpa using h
          rw [Fin.prod_univ_three, Fin.prod_univ_three]
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [← hdeg, pow_add, pow_add]; ring
        have hB := hsing.2.2.1
        rw [hsc] at hB
        exact (mul_eq_zero.mp hB).resolve_left (pow_ne_zero _ hp2)
      · have hhom := (foliationFm m hm lam).homC
        have hsc : MvPolynomial.eval p (foliationFm m hm lam).C =
            p 2 ^ (m + 1) * MvPolynomial.eval ![x₀, y₀, 1] (foliationFm m hm lam).C := by
          rw [hscale, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hdeg : e 0 + e 1 + e 2 = m + 1 := by
            have h := hhom (MvPolynomial.mem_support_iff.mp he)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at h
            simpa using h
          rw [Fin.prod_univ_three, Fin.prod_univ_three]
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [← hdeg, pow_add, pow_add]; ring
        have hC := hsing.2.2.2
        rw [hsc] at hC
        exact (mul_eq_zero.mp hC).resolve_left (pow_ne_zero _ hp2)
    have hnd_aff : (foliationFm m hm lam).IsNonDicriticalAt ![x₀, y₀, 1] := by
      by_cases hxy : x₀ ≠ 0 ∨ y₀ ≠ 0
      · exact foliationFm_smooth_sing_nondicritical hm hlam0 hgood x₀ y₀ hxy hF_aff hsing_aff
      · push Not at hxy
        rw [hxy.1, hxy.2]
        exact foliationFm_origin_nondicritical hm hlam_pos hlam_lt
    rcases hnd_aff with ⟨M, hMdet, hMcol, hMnd⟩
    refine ⟨p 2 • M, ?_, fun i ↦ ?_, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hp2)).mul hMdet
    · simp only [Matrix.smul_apply, smul_eq_mul, hMcol i]
      have := congr_fun hscale i
      simpa using this.symm
    · have hA_eq : (foliationFm m hm lam).chartA (p 2 • M) =
          C (p 2 ^ (m + 2)) * (foliationFm m hm lam).chartA M := by
        have hlin : ∀ i, chartLinearSubst (p 2 • M) i =
            MvPolynomial.C (p 2) * chartLinearSubst M i := by
          intro i; unfold chartLinearSubst
          simp only [Matrix.smul_apply, smul_eq_mul, map_mul]; ring
        unfold HomogOneForm.chartA
        rw [← mvPolyToPowerSeries_C_mul']
        congr 1
        apply MvPolynomial.funext; intro u
        have hhom_eval : ∀ (P : MvPolynomial (Fin 3) ℂ), P.IsHomogeneous (m + 1) →
            MvPolynomial.eval u (MvPolynomial.aeval (chartLinearSubst (p 2 • M)) P) =
            p 2 ^ (m + 1) * MvPolynomial.eval u (MvPolynomial.aeval (chartLinearSubst M) P) := by
          intro P hP
          have h1 : (fun i ↦ MvPolynomial.eval u (chartLinearSubst (p 2 • M) i)) =
              p 2 • (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i)) := by
            funext i; rw [hlin i]; simp
          rw [eval_aeval_fin2, eval_aeval_fin2, h1, MvPolynomial.eval_eq', MvPolynomial.eval_eq',
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hdeg : e 0 + e 1 + e 2 = m + 1 := by
            have h := hP (MvPolynomial.mem_support_iff.mp he)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at h
            simpa using h
          rw [Fin.prod_univ_three, Fin.prod_univ_three]
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
          rw [← hdeg, pow_add, pow_add]; ring
        simp only [map_add, map_mul, MvPolynomial.eval_C, Matrix.smul_apply, smul_eq_mul,
          hhom_eval _ (foliationFm m hm lam).homA,
          hhom_eval _ (foliationFm m hm lam).homB,
          hhom_eval _ (foliationFm m hm lam).homC, pow_succ]
        ring
      have hB_eq : (foliationFm m hm lam).chartB (p 2 • M) =
          C (p 2 ^ (m + 2)) * (foliationFm m hm lam).chartB M := by
        have hlin : ∀ i, chartLinearSubst (p 2 • M) i =
            MvPolynomial.C (p 2) * chartLinearSubst M i := by
          intro i; unfold chartLinearSubst
          simp only [Matrix.smul_apply, smul_eq_mul, map_mul]; ring
        unfold HomogOneForm.chartB
        rw [← mvPolyToPowerSeries_C_mul']
        congr 1
        apply MvPolynomial.funext; intro u
        have hhom_eval : ∀ (P : MvPolynomial (Fin 3) ℂ), P.IsHomogeneous (m + 1) →
            MvPolynomial.eval u (MvPolynomial.aeval (chartLinearSubst (p 2 • M)) P) =
            p 2 ^ (m + 1) * MvPolynomial.eval u (MvPolynomial.aeval (chartLinearSubst M) P) := by
          intro P hP
          have h1 : (fun i ↦ MvPolynomial.eval u (chartLinearSubst (p 2 • M) i)) =
              p 2 • (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i)) := by
            funext i; rw [hlin i]; simp
          rw [eval_aeval_fin2, eval_aeval_fin2, h1, MvPolynomial.eval_eq', MvPolynomial.eval_eq',
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hdeg : e 0 + e 1 + e 2 = m + 1 := by
            have h := hP (MvPolynomial.mem_support_iff.mp he)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at h
            simpa using h
          rw [Fin.prod_univ_three, Fin.prod_univ_three]
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
          rw [← hdeg, pow_add, pow_add]; ring
        simp only [map_add, map_mul, MvPolynomial.eval_C, Matrix.smul_apply, smul_eq_mul,
          hhom_eval _ (foliationFm m hm lam).homA,
          hhom_eval _ (foliationFm m hm lam).homB,
          hhom_eval _ (foliationFm m hm lam).homC, pow_succ]
        ring
      rw [hA_eq, hB_eq]
      have hu : IsUnit (C (p 2 ^ (m + 2))⁻¹ : MvPowerSeries (Fin 2) ℂ) :=
        (MvPowerSeries.isUnit_iff_constantCoeff).mpr (by
          rw [constantCoeff_C]; exact isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hp2)))
      refine isNonDicriticalGerm_of_unit_mul hu ?_
      rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hp2), map_one,
        one_mul, one_mul]
      exact hMnd

end LogarithmicRigidity
