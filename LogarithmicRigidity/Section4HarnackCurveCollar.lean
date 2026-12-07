/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveCollarGaps

/-!
# Section 4: Even-Degree Outer `SmoothOval` in Q1

Continuation of `Section4HarnackCurveCollarGaps`: constructs the outer `SmoothOval` in Q1
(`evenViroPoly_outer_oval`) using the `S₃`-symmetric outer-collar uniform analytic gaps.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 5. Modular Definitions and Continuity/Derivative Helpers -/

private noncomputable def collarSOpp (m : ℕ) : Finset (ℕ × ℕ) :=
  (evenSupport m).filter (fun q ↦ evenViroSign q.1 q.2 = 1)

private noncomputable def collarSSame (m : ℕ) : Finset (ℕ × ℕ) :=
  (evenSupport m).filter (fun q ↦ evenViroSign q.1 q.2 = -1)

private noncomputable def collarFOpp (m : ℕ) (L : ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ q ∈ collarSOpp m, C (Real.exp (-L * evenQMod m q.1 q.2)) * (X 0) ^ q.1 * (X 1) ^ q.2

private noncomputable def collarFSame (m : ℕ) (L : ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ q ∈ collarSSame m, C (Real.exp (-L * evenQMod m q.1 q.2)) * (X 0) ^ q.1 * (X 1) ^ q.2

private noncomputable def collarPsi {m : ℕ} (B : OuterCollarBase m) (L θ s : ℝ) : ℝ × ℝ :=
  hexLogMap 1 1 L (collarA₀ B θ + s * collarNa B θ) (collarB₀ B θ + s * collarNb B θ)

private noncomputable def collarEval (g : MvPolynomial (Fin 2) ℝ) {m : ℕ}
    (B : OuterCollarBase m) (L θ s : ℝ) : ℝ :=
  MvPolynomial.eval ![(collarPsi B L θ s).1, (collarPsi B L θ s).2] g

private noncomputable def collarDs (g : MvPolynomial (Fin 2) ℝ) {m : ℕ}
    (B : OuterCollarBase m) (L θ s : ℝ) : ℝ :=
  MvPolynomial.eval ![(collarPsi B L θ s).1, (collarPsi B L θ s).2] (pderiv 0 g) *
    ((collarPsi B L θ s).1 * (L * (2 * collarNa B θ + collarNb B θ))) +
  MvPolynomial.eval ![(collarPsi B L θ s).1, (collarPsi B L θ s).2] (pderiv 1 g) *
    ((collarPsi B L θ s).2 * (L * (collarNa B θ + 2 * collarNb B θ)))

private noncomputable def collarDθ (g : MvPolynomial (Fin 2) ℝ) {m : ℕ}
    (B : OuterCollarBase m) (L θ s : ℝ) : ℝ :=
  MvPolynomial.eval ![(collarPsi B L θ s).1, (collarPsi B L θ s).2] (pderiv 0 g) *
    ((collarPsi B L θ s).1 * (L * (2 * (collarA₀' B θ + s * collarNa' B θ) +
      (collarB₀' B θ + s * collarNb' B θ)))) +
  MvPolynomial.eval ![(collarPsi B L θ s).1, (collarPsi B L θ s).2] (pderiv 1 g) *
    ((collarPsi B L θ s).2 * (L * ((collarA₀' B θ + s * collarNa' B θ) +
      2 * (collarB₀' B θ + s * collarNb' B θ))))

private noncomputable def collarPhi {m : ℕ} (B : OuterCollarBase m) (L θ s : ℝ) : ℝ :=
  collarEval (collarFOpp m L) B L θ s / collarEval (collarFSame m L) B L θ s - 1

private noncomputable def collarPhiS {m : ℕ} (B : OuterCollarBase m) (L θ s : ℝ) : ℝ :=
  (collarDs (collarFOpp m L) B L θ s * collarEval (collarFSame m L) B L θ s -
   collarEval (collarFOpp m L) B L θ s * collarDs (collarFSame m L) B L θ s) /
  (collarEval (collarFSame m L) B L θ s) ^ 2

private noncomputable def collarPhiΘ {m : ℕ} (B : OuterCollarBase m) (L θ s : ℝ) : ℝ :=
  (collarDθ (collarFOpp m L) B L θ s * collarEval (collarFSame m L) B L θ s -
   collarEval (collarFOpp m L) B L θ s * collarDθ (collarFSame m L) B L θ s) /
  (collarEval (collarFSame m L) B L θ s) ^ 2

private lemma eval_evenViroPoly_split (m : ℕ) (L : ℝ) :
    evenViroPoly m L = collarFOpp m L - collarFSame m L := by
  unfold evenViroPoly collarFOpp collarFSame
  have hpart : evenSupport m = collarSOpp m ∪ collarSSame m := by
    ext q; simp only [collarSOpp, collarSSame, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      unfold evenViroSign; split_ifs with h
      · exact Or.inl ⟨hq, rfl⟩
      · exact Or.inr ⟨hq, rfl⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj : Disjoint (collarSOpp m) (collarSSame m) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [collarSOpp, collarSSame, Finset.mem_filter] at h1 h2
    linarith [h1.2, h2.2]
  rw [hpart, Finset.sum_union hdisj, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2, one_mul]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2, neg_one_mul, map_neg, neg_mul, neg_mul]

private lemma eval_posSum_hexLogMap11 (m : ℕ) (S : Finset (ℕ × ℕ)) (L α β : ℝ) :
    let fS : MvPolynomial (Fin 2) ℝ :=
      ∑ q ∈ S, C (Real.exp (-L * evenQMod m q.1 q.2)) * (X 0) ^ q.1 * (X 1) ^ q.2
    let p := hexLogMap 1 1 L α β
    MvPolynomial.eval ![p.1, p.2] fS =
      Real.exp (L * hexQ α β) * ∑ q ∈ S, Real.exp (-L * evenEnergy m q α β) := by
  intro fS p
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [map_mul, eval_C, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    p, hexLogMap, one_mul, ← Real.exp_nat_mul]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hsq := hexQ_complete_square (q.1 : ℝ) (q.2 : ℝ) α β
  unfold evenQMod evenEnergy
  linear_combination L * hsq

private lemma pderiv_posSum_hexLogMap11 (m : ℕ) (S : Finset (ℕ × ℕ)) (L α β uA uB : ℝ) :
    let fS : MvPolynomial (Fin 2) ℝ :=
      ∑ q ∈ S, C (Real.exp (-L * evenQMod m q.1 q.2)) * (X 0) ^ q.1 * (X 1) ^ q.2
    let p := hexLogMap 1 1 L α β
    MvPolynomial.eval ![p.1, p.2] (pderiv 0 fS) * (p.1 * (L * (2 * uA + uB))) +
    MvPolynomial.eval ![p.1, p.2] (pderiv 1 fS) * (p.2 * (L * (uA + 2 * uB))) =
      L * Real.exp (L * hexQ α β) *
        ∑ q ∈ S, hexInner (q.1 : ℝ) (q.2 : ℝ) uA uB * Real.exp (-L * evenEnergy m q α β) := by
  intro fS p
  rw [map_sum, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  set c : ℝ := Real.exp (-L * evenQMod m q.1 q.2)
  have hd0 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 0 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) * p.1 =
      (q.1 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    have hx : MvPolynomial.eval ![p.1, p.2] (pderiv 0 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1)) * p.1 =
        (q.1 : ℝ) * p.1 ^ q.1 := by
      induction q.1 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          pderiv_X_self, map_pow, eval_X, map_one, Matrix.cons_val_zero]
        push_cast; linear_combination p.1 * ih
    have hy0 : MvPolynomial.eval ![p.1, p.2] (pderiv 0 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ q.2)) = 0 := by
      induction q.2 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, ih]; ring
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul, eval_C,
      map_add, map_mul, map_mul, hy0, mul_zero, zero_add]
    simp only [map_pow, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination c * p.2 ^ q.2 * hx
  have hd1 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 1 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) * p.2 =
      (q.2 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    have hy : MvPolynomial.eval ![p.1, p.2] (pderiv 1 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ q.2)) * p.2 =
        (q.2 : ℝ) * p.2 ^ q.2 := by
      induction q.2 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          pderiv_X_self, map_pow, eval_X, map_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        push_cast; linear_combination p.2 * ih
    have hx0 : MvPolynomial.eval ![p.1, p.2] (pderiv 1 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1)) = 0 := by
      induction q.1 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, ih]; ring
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul, eval_C,
      map_add, map_mul, map_mul, hx0, mul_zero, add_zero]
    simp only [map_pow, eval_X, Matrix.cons_val_zero]
    linear_combination c * p.1 ^ q.1 * hy
  have hmon : c * p.1 ^ q.1 * p.2 ^ q.2 =
      Real.exp (L * hexQ α β) * Real.exp (-L * evenEnergy m q α β) := by
    dsimp only [c, p, hexLogMap]; simp only [one_mul, ← Real.exp_nat_mul]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; unfold evenQMod evenEnergy
    linear_combination L * hexQ_complete_square (q.1 : ℝ) (q.2 : ℝ) α β
  have h1 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 0 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) *
      (p.1 * (L * (2 * uA + uB))) =
      L * ((q.1 : ℝ) * (2 * uA + uB)) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    linear_combination (L * (2 * uA + uB)) * hd0
  have h2 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 1 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) *
      (p.2 * (L * (uA + 2 * uB))) =
      L * ((q.2 : ℝ) * (uA + 2 * uB)) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    linear_combination (L * (uA + 2 * uB)) * hd1
  rw [h1, h2, hmon]; unfold hexInner; ring

private lemma collar_base_cont {m : ℕ} (B : OuterCollarBase m) :
    Continuous B.r₀ ∧ Continuous (collarA₀ B) ∧ Continuous (collarB₀ B) ∧
    Continuous (collarA₀' B) ∧ Continuous (collarB₀' B) ∧
    Continuous (collarNa B) ∧ Continuous (collarNb B) ∧
    Continuous (collarNa' B) ∧ Continuous (collarNb' B) := by
  have hr₀_c : Continuous B.r₀ :=
    continuous_iff_continuousAt.mpr fun θ ↦ (B.hr₀_deriv θ).continuousAt
  have ha₀_c : Continuous (collarA₀ B) := continuous_const.add (hr₀_c.mul Real.continuous_cos)
  have hb₀_c : Continuous (collarB₀ B) := continuous_const.add (hr₀_c.mul Real.continuous_sin)
  have ha₀'_c : Continuous (collarA₀' B) :=
    (B.hr₀'_cont.mul Real.continuous_cos).sub (hr₀_c.mul Real.continuous_sin)
  have hb₀'_c : Continuous (collarB₀' B) :=
    (B.hr₀'_cont.mul Real.continuous_sin).add (hr₀_c.mul Real.continuous_cos)
  have hpa_c : Continuous (collarPa B) :=
    (Real.continuous_exp.comp (continuous_const.mul ha₀_c)).div_const outerTarget
  have hpb_c : Continuous (collarPb B) :=
    (Real.continuous_exp.comp (continuous_const.mul hb₀_c)).div_const outerTarget
  have hpc_c : Continuous (collarPc B) :=
    (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.sub ha₀_c).sub hb₀_c))).div_const outerTarget
  have hD_c : Continuous (collarDen B) := ((hpa_c.pow 2).add (hpb_c.pow 2)).add (hpc_c.pow 2)
  have hna_c : Continuous (collarNa B) :=
    (continuous_const.sub (continuous_const.mul hpa_c)).div (continuous_const.mul hD_c)
      (fun θ ↦ ne_of_gt (by linarith [collarDen_pos B θ]))
  have hnb_c : Continuous (collarNb B) :=
    (continuous_const.sub (continuous_const.mul hpb_c)).div (continuous_const.mul hD_c)
      (fun θ ↦ ne_of_gt (by linarith [collarDen_pos B θ]))
  have hpa' : Continuous (fun θ ↦ -8 * collarPa B θ * collarA₀' B θ) :=
    (continuous_const.mul hpa_c).mul ha₀'_c
  have hpb' : Continuous (fun θ ↦ -8 * collarPb B θ * collarB₀' B θ) :=
    (continuous_const.mul hpb_c).mul hb₀'_c
  have hpc' : Continuous (fun θ ↦ -8 * collarPc B θ * -(collarA₀' B θ + collarB₀' B θ)) :=
    (continuous_const.mul hpc_c).mul (ha₀'_c.add hb₀'_c).neg
  have hD' : Continuous (fun θ ↦
      2 * collarPa B θ * (-8 * collarPa B θ * collarA₀' B θ) +
      2 * collarPb B θ * (-8 * collarPb B θ * collarB₀' B θ) +
      2 * collarPc B θ * (-8 * collarPc B θ * -(collarA₀' B θ + collarB₀' B θ))) :=
    (((continuous_const.mul hpa_c).mul hpa').add ((continuous_const.mul hpb_c).mul hpb')).add
      ((continuous_const.mul hpc_c).mul hpc')
  have hna'_c : Continuous (collarNa' B) :=
    (((continuous_const.mul hpa').mul (continuous_const.mul hD_c)).sub
      ((continuous_const.sub (continuous_const.mul hpa_c)).mul (continuous_const.mul hD'))).div
      ((continuous_const.mul hD_c).pow 2)
      (fun θ ↦ pow_ne_zero 2 (ne_of_gt (by linarith [collarDen_pos B θ])))
  have hnb'_c : Continuous (collarNb' B) :=
    (((continuous_const.mul hpb').mul (continuous_const.mul hD_c)).sub
      ((continuous_const.sub (continuous_const.mul hpb_c)).mul (continuous_const.mul hD'))).div
      ((continuous_const.mul hD_c).pow 2)
      (fun θ ↦ pow_ne_zero 2 (ne_of_gt (by linarith [collarDen_pos B θ])))
  exact ⟨hr₀_c, ha₀_c, hb₀_c, ha₀'_c, hb₀'_c, hna_c, hnb_c, hna'_c, hnb'_c⟩

private lemma collar_same_pos {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m) (L θ s : ℝ) :
    0 < collarEval (collarFSame m L) B L θ s := by
  unfold collarEval collarFSame collarPsi
  rw [eval_posSum_hexLogMap11]
  apply mul_pos (Real.exp_pos _)
  have h11 : (1, 1) ∈ collarSSame m := Finset.mem_filter.mpr
    ⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨le_rfl, le_rfl, by omega⟩),
     by unfold evenViroSign; rw [ite_eq_right]; rintro ⟨h, _⟩; exact Nat.not_even_one h⟩
  exact Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨(1, 1), h11⟩

private lemma collar_neg0 {m : ℕ} (hm : 4 ≤ m) (heven : Even m) (B : OuterCollarBase m)
    {L : ℝ} (hL : 0 < L) (hL_20 : 1000 * ((m : ℝ) + 1) ^ 3 < Real.exp (L / 20)) (θ : ℝ) :
    collarEval (collarFOpp m L) B L θ 0 < collarEval (collarFSame m L) B L θ 0 := by
  have hS_opp_card : ((collarSOpp m).card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (evenSupport_card_le m)
  obtain ⟨⟨qs, hqs, hqss, hle⟩, _, _⟩ := outer_collar_gaps hm heven B θ
  unfold collarEval collarFOpp collarFSame collarPsi
  simp only [zero_mul, add_zero]
  rw [eval_posSum_hexLogMap11, eval_posSum_hexLogMap11]
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  have hqs_mem : qs ∈ collarSSame m := Finset.mem_filter.mpr ⟨hqs, hqss⟩
  have hsum_same : Real.exp (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)) ≤
      ∑ q ∈ collarSSame m, Real.exp (-L * evenEnergy m q (collarA₀ B θ) (collarB₀ B θ)) :=
    Finset.single_le_sum (f := fun q ↦ Real.exp (-L * evenEnergy m q (collarA₀ B θ) (collarB₀ B θ)))
      (fun q _ ↦ (Real.exp_pos _).le) hqs_mem
  have hsum_opp : ∑ q ∈ collarSOpp m, Real.exp (-L * evenEnergy m q (collarA₀ B θ) (collarB₀ B θ)) ≤
      ((collarSOpp m).card : ℝ) *
        Real.exp (-L * (evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ) + 3 / 40)) := by
    calc ∑ q ∈ collarSOpp m, _ ≤ ∑ _q ∈ collarSOpp m,
          Real.exp (-L * (evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ) + 3 / 40)) :=
          Finset.sum_le_sum fun q hq ↦ Real.exp_le_exp.mpr
            (by nlinarith [hle q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2])
      _ = _ := by simp
  have hfac : Real.exp (-L * (evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ) + 3 / 40)) ≤
      Real.exp (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)) * Real.exp (-(L / 20)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsm : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) < 1 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; nlinarith [hL_20, hm1]
  have h1 : ((collarSOpp m).card : ℝ) *
      Real.exp (-L * (evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ) + 3 / 40)) ≤
      ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) *
        Real.exp (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)) := by
    have h0 := mul_le_mul hS_opp_card hfac (Real.exp_pos _).le (by positivity)
    linarith [show ((m : ℝ) + 1) ^ 2 *
        (Real.exp (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)) * Real.exp (-(L / 20))) =
      ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) *
        Real.exp (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)) by ring]
  have h2 : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) *
      Real.exp (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)) <
      1 * Real.exp (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)) :=
    mul_lt_mul_of_pos_right hsm (Real.exp_pos _)
  linarith

private lemma collar_pos_ge {m : ℕ} (hm : 4 ≤ m) (heven : Even m) (B : OuterCollarBase m)
    {L : ℝ} (hL : 0 < L) (hL_20 : 1000 * ((m : ℝ) + 1) ^ 3 < Real.exp (L / 20))
    (θ s : ℝ) (hs : (27 / 20 : ℝ) ≤ s) :
    collarEval (collarFSame m L) B L θ s < collarEval (collarFOpp m L) B L θ s := by
  have hS_same_card : ((collarSSame m).card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (evenSupport_card_le m)
  obtain ⟨_, ⟨qo, hqo, hqos, hdot, hle⟩, _⟩ := outer_collar_gaps hm heven B θ
  unfold collarEval collarFOpp collarFSame collarPsi
  rw [eval_posSum_hexLogMap11, eval_posSum_hexLogMap11]
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  have hqo_mem : qo ∈ collarSOpp m := Finset.mem_filter.mpr ⟨hqo, hqos⟩
  have hsum_opp : Real.exp (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
        (collarB₀ B θ + s * collarNb B θ)) ≤
      ∑ q ∈ collarSOpp m, Real.exp (-L * evenEnergy m q (collarA₀ B θ + s * collarNa B θ)
        (collarB₀ B θ + s * collarNb B θ)) :=
    Finset.single_le_sum (f := fun q ↦ Real.exp (-L * evenEnergy m q
      (collarA₀ B θ + s * collarNa B θ) (collarB₀ B θ + s * collarNb B θ)))
      (fun q _ ↦ (Real.exp_pos _).le) hqo_mem
  have hstep : ∀ q ∈ collarSSame m,
      evenEnergy m qo (collarA₀ B θ + s * collarNa B θ) (collarB₀ B θ + s * collarNb B θ) + 1 / 5 ≤
        evenEnergy m q (collarA₀ B θ + s * collarNa B θ) (collarB₀ B θ + s * collarNb B θ) := by
    intro q hq
    have h1 := hle q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    have hint := evenSupport_interior_of_sign_neg heven
      (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    have hdot_q : (1 : ℝ) ≤ collarPa B θ * (q.1 : ℝ) + collarPb B θ * (q.2 : ℝ) +
        collarPc B θ * ((m : ℝ) - q.1 - q.2) := by
      have h1' : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hint.1
      have h2' : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hint.2.1
      have h3' : (1 : ℝ) ≤ (m : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) := by
        have : q.1 + q.2 + 1 ≤ m := by omega
        have : (q.1 : ℝ) + (q.2 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      have hps := collarP_sum B θ
      nlinarith [collarPa_pos B θ, collarPb_pos B θ, collarPc_pos B θ]
    have hlin : (evenEnergy m q (collarA₀ B θ + s * collarNa B θ) (collarB₀ B θ + s * collarNb B θ) -
        evenEnergy m qo (collarA₀ B θ + s * collarNa B θ) (collarB₀ B θ + s * collarNb B θ)) -
        (evenEnergy m q (collarA₀ B θ + (27 / 20) * collarNa B θ) (collarB₀ B θ + (27 / 20) * collarNb B θ) -
        evenEnergy m qo (collarA₀ B θ + (27 / 20) * collarNa B θ) (collarB₀ B θ + (27 / 20) * collarNb B θ)) =
        -(s - 27 / 20) * hexInner ((q.1 : ℝ) - (qo.1 : ℝ)) ((q.2 : ℝ) - (qo.2 : ℝ))
          (collarNa B θ) (collarNb B θ) := by
      unfold evenEnergy hexQ hexInner; ring
    have hIn := hexInner_collarN B θ ((q.1 : ℝ) - (qo.1 : ℝ)) ((q.2 : ℝ) - (qo.2 : ℝ))
    have hneg_In : (1 / 10 : ℝ) ≤
        -hexInner ((q.1 : ℝ) - (qo.1 : ℝ)) ((q.2 : ℝ) - (qo.2 : ℝ)) (collarNa B θ) (collarNb B θ) := by
      rw [hIn, neg_div, neg_neg, le_div_iff₀ (collarDen_pos B θ)]
      have hD1 := collarDen_le B θ
      have heq : (collarPa B θ - collarPc B θ) * ((q.1 : ℝ) - (qo.1 : ℝ)) +
          (collarPb B θ - collarPc B θ) * ((q.2 : ℝ) - (qo.2 : ℝ)) =
          (collarPa B θ * (q.1 : ℝ) + collarPb B θ * (q.2 : ℝ) +
            collarPc B θ * ((m : ℝ) - q.1 - q.2)) -
          (collarPa B θ * (qo.1 : ℝ) + collarPb B θ * (qo.2 : ℝ) +
            collarPc B θ * ((m : ℝ) - qo.1 - qo.2)) := by ring
      rw [heq]; linarith
    nlinarith
  have hsum_same : ∑ q ∈ collarSSame m, Real.exp (-L * evenEnergy m q (collarA₀ B θ + s * collarNa B θ)
        (collarB₀ B θ + s * collarNb B θ)) ≤
      ((collarSSame m).card : ℝ) * Real.exp (-L * (evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
        (collarB₀ B θ + s * collarNb B θ) + 1 / 5)) := by
    calc ∑ q ∈ collarSSame m, _ ≤ ∑ _q ∈ collarSSame m,
          Real.exp (-L * (evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
            (collarB₀ B θ + s * collarNb B θ) + 1 / 5)) :=
          Finset.sum_le_sum fun q hq ↦ Real.exp_le_exp.mpr (by nlinarith [hstep q hq])
      _ = _ := by simp
  have hfac : Real.exp (-L * (evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
        (collarB₀ B θ + s * collarNb B θ) + 1 / 5)) ≤
      Real.exp (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
        (collarB₀ B θ + s * collarNb B θ)) * Real.exp (-(L / 20)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsm : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) < 1 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; nlinarith [hL_20, hm1]
  have h1 : ((collarSSame m).card : ℝ) * Real.exp (-L * (evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
        (collarB₀ B θ + s * collarNb B θ) + 1 / 5)) ≤
      ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) *
        Real.exp (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
          (collarB₀ B θ + s * collarNb B θ)) := by
    have h0 := mul_le_mul hS_same_card hfac (Real.exp_pos _).le (by positivity)
    linarith [show ((m : ℝ) + 1) ^ 2 *
        (Real.exp (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
          (collarB₀ B θ + s * collarNb B θ)) * Real.exp (-(L / 20))) =
      ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) *
        Real.exp (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
          (collarB₀ B θ + s * collarNb B θ)) by ring]
  have h2 : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) *
      Real.exp (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
        (collarB₀ B θ + s * collarNb B θ)) <
      1 * Real.exp (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
        (collarB₀ B θ + s * collarNb B θ)) :=
    mul_lt_mul_of_pos_right hsm (Real.exp_pos _)
  linarith

private lemma collar_deriv_pos {m : ℕ} (hm : 4 ≤ m) (heven : Even m) (B : OuterCollarBase m)
    {L : ℝ} (hL : 0 < L) (hL_20 : 1000 * ((m : ℝ) + 1) ^ 3 < Real.exp (L / 20))
    (θ s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (27 / 20)) :
    0 < collarDs (collarFOpp m L) B L θ s * collarEval (collarFSame m L) B L θ s -
        collarEval (collarFOpp m L) B L θ s * collarDs (collarFSame m L) B L θ s := by
  have hS_opp_card : ((collarSOpp m).card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (evenSupport_card_le m)
  obtain ⟨_, _, hbad_gap⟩ := outer_collar_gaps hm heven B θ
  obtain ⟨qo, hqo, hqos, hle⟩ := hbad_gap s hs
  set α := collarA₀ B θ + s * collarNa B θ
  set β := collarB₀ B θ + s * collarNb B θ
  unfold collarEval collarDs collarFOpp collarFSame collarPsi
  rw [eval_posSum_hexLogMap11, eval_posSum_hexLogMap11,
    pderiv_posSum_hexLogMap11, pderiv_posSum_hexLogMap11]
  set w : ℕ × ℕ → ℝ := fun q ↦ Real.exp (-L * evenEnergy m q α β)
  set dotP : ℕ × ℕ → ℝ := fun q ↦
    collarPa B θ * (q.1 : ℝ) + collarPb B θ * (q.2 : ℝ) +
      collarPc B θ * ((m : ℝ) - q.1 - q.2)
  have hIn_dot : ∀ q : ℕ × ℕ, hexInner (q.1 : ℝ) (q.2 : ℝ) (collarNa B θ) (collarNb B θ) =
      (collarPc B θ * (m : ℝ) - dotP q) / collarDen B θ := fun q ↦ by
    rw [hexInner_collarN B θ (q.1 : ℝ) (q.2 : ℝ)]; dsimp only [dotP]; ring
  have hfac :
      (L * Real.exp (L * hexQ α β) * ∑ q ∈ collarSOpp m,
        hexInner (q.1 : ℝ) (q.2 : ℝ) (collarNa B θ) (collarNb B θ) * w q) *
      (Real.exp (L * hexQ α β) * ∑ q' ∈ collarSSame m, w q') -
      (Real.exp (L * hexQ α β) * ∑ q ∈ collarSOpp m, w q) *
      (L * Real.exp (L * hexQ α β) * ∑ q' ∈ collarSSame m,
        hexInner (q'.1 : ℝ) (q'.2 : ℝ) (collarNa B θ) (collarNb B θ) * w q') =
      (L * Real.exp (L * hexQ α β) ^ 2 / collarDen B θ) *
        ((∑ q ∈ collarSOpp m, w q) * (∑ q' ∈ collarSSame m, dotP q' * w q') -
         (∑ q ∈ collarSOpp m, dotP q * w q) * (∑ q' ∈ collarSSame m, w q')) := by
    simp_rw [hIn_dot, sub_div, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      div_mul_eq_mul_div, ← Finset.sum_div]
    have hDne : collarDen B θ ≠ 0 := ne_of_gt (collarDen_pos B θ)
    field_simp [hDne]; ring
  rw [hfac]
  apply mul_pos (div_pos (mul_pos hL (sq_pos_of_pos (Real.exp_pos _))) (collarDen_pos B θ))
  have hsame_ge : ∑ q' ∈ collarSSame m, w q' ≤ ∑ q' ∈ collarSSame m, dotP q' * w q' := by
    refine Finset.sum_le_sum fun q' hq' ↦ ?_
    have hint := evenSupport_interior_of_sign_neg heven
      (Finset.mem_filter.mp hq').1 (Finset.mem_filter.mp hq').2
    have hdot1 : (1 : ℝ) ≤ dotP q' := by
      have h1' : (1 : ℝ) ≤ (q'.1 : ℝ) := by exact_mod_cast hint.1
      have h2' : (1 : ℝ) ≤ (q'.2 : ℝ) := by exact_mod_cast hint.2.1
      have h3' : (1 : ℝ) ≤ (m : ℝ) - (q'.1 : ℝ) - (q'.2 : ℝ) := by
        have : q'.1 + q'.2 + 1 ≤ m := by omega
        have : (q'.1 : ℝ) + (q'.2 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      dsimp only [dotP]
      nlinarith [collarP_sum B θ, collarPa_pos B θ, collarPb_pos B θ, collarPc_pos B θ]
    nlinarith [show 0 < w q' from Real.exp_pos _]
  have hopp_le : ∑ q ∈ collarSOpp m, dotP q * w q < (95 / 100 : ℝ) * ∑ q ∈ collarSOpp m, w q := by
    have hqo_mem : qo ∈ collarSOpp m := Finset.mem_filter.mpr ⟨hqo, hqos⟩
    have hwo_le : w qo ≤ ∑ q ∈ collarSOpp m, w q :=
      Finset.single_le_sum (f := w) (fun q _ ↦ (Real.exp_pos _).le) hqo_mem
    have hsum_le : ∑ q ∈ collarSOpp m, (dotP q - 9 / 10) * w q ≤
        ((collarSOpp m).card : ℝ) * ((m : ℝ) * (w qo * Real.exp (-(L / 20)))) := by
      calc ∑ q ∈ collarSOpp m, (dotP q - 9 / 10) * w q
          ≤ ∑ _q ∈ collarSOpp m, ((m : ℝ) * (w qo * Real.exp (-(L / 20)))) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            by_cases hgood : dotP q ≤ 9 / 10
            · have h1 : (dotP q - 9 / 10) * w q ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
              have h2 : 0 ≤ (m : ℝ) * (w qo * Real.exp (-(L / 20))) := by positivity
              linarith
            · push Not at hgood
              have hgap := hle q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 hgood
              have hw_le : w q ≤ w qo * Real.exp (-(L / 20)) := by
                dsimp only [w]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
              have hdot_le : dotP q - 9 / 10 ≤ (m : ℝ) := by
                have hq_tri := (mem_evenSupport.mp (Finset.mem_filter.mp hq).1).1
                have h1 : (q.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show q.1 ≤ m by omega)
                have h2 : (q.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show q.2 ≤ m by omega)
                have h3 : (m : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) ≤ (m : ℝ) := by
                  linarith [Nat.cast_nonneg (α := ℝ) q.1, Nat.cast_nonneg (α := ℝ) q.2]
                dsimp only [dotP]
                nlinarith [collarP_sum B θ, collarPa_pos B θ, collarPb_pos B θ, collarPc_pos B θ]
              exact mul_le_mul hdot_le hw_le (Real.exp_pos _).le (by positivity)
        _ = _ := by simp
    have hsmall : ((collarSOpp m).card : ℝ) * (m : ℝ) * Real.exp (-(L / 20)) < 1 / 20 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : ((collarSOpp m).card : ℝ) * (m : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by
        nlinarith [hS_opp_card, hm_nn]
      rw [Real.exp_neg]
      have h2 : 20 * ((m : ℝ) + 1) ^ 3 * (Real.exp (L / 20))⁻¹ < 1 := by
        rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
        have hm3 : (0 : ℝ) < ((m : ℝ) + 1) ^ 3 := by positivity
        linarith [hL_20]
      have h3 : ((collarSOpp m).card : ℝ) * (m : ℝ) * (Real.exp (L / 20))⁻¹ ≤
          ((m : ℝ) + 1) ^ 3 * (Real.exp (L / 20))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos _).le)
      linarith
    have hsplit : ∑ q ∈ collarSOpp m, (dotP q - 9 / 10) * w q =
        (∑ q ∈ collarSOpp m, dotP q * w q) - (9 / 10 : ℝ) * ∑ q ∈ collarSOpp m, w q := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit] at hsum_le
    have hwo_pos : 0 < w qo := Real.exp_pos _
    nlinarith
  have hSp_pos : 0 < ∑ q ∈ collarSOpp m, w q := by
    have hqo_mem : qo ∈ collarSOpp m := Finset.mem_filter.mpr ⟨hqo, hqos⟩
    exact Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨qo, hqo_mem⟩
  have hSm_pos : 0 < ∑ q' ∈ collarSSame m, w q' := by
    have h11 : (1, 1) ∈ collarSSame m := Finset.mem_filter.mpr
      ⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨le_rfl, le_rfl, by omega⟩),
       by unfold evenViroSign; rw [ite_eq_right]; rintro ⟨h, _⟩; exact Nat.not_even_one h⟩
    exact Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨(1, 1), h11⟩
  nlinarith

set_option maxHeartbeats 800000 in
-- joint continuity and partial derivatives of collarPhi
private lemma collarPhi_cont_and_derivs {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m) (L : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ collarPsi B L p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ collarPhi B L p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ collarPhiS B L p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ collarPhiΘ B L p.1 p.2) ∧
    (∀ θ s, HasDerivAt (fun u ↦ collarPhi B L θ u) (collarPhiS B L θ s) s) ∧
    (∀ θ s, HasDerivAt (fun t ↦ collarPhi B L t s) (collarPhiΘ B L θ s) θ) := by
  obtain ⟨_, ha₀_c, hb₀_c, ha₀'_c, hb₀'_c, hna_c, hnb_c, hna'_c, hnb'_c⟩ := collar_base_cont B
  have hB_ne : ∀ θ s, collarEval (collarFSame m L) B L θ s ≠ 0 :=
    fun θ s ↦ ne_of_gt (collar_same_pos hm B L θ s)
  have hΨ_cont : Continuous (fun p : ℝ × ℝ ↦ collarPsi B L p.1 p.2) := by
    have hα : Continuous (fun p : ℝ × ℝ ↦ collarA₀ B p.1 + p.2 * collarNa B p.1) :=
      (ha₀_c.comp continuous_fst).add (continuous_snd.mul (hna_c.comp continuous_fst))
    have hβ : Continuous (fun p : ℝ × ℝ ↦ collarB₀ B p.1 + p.2 * collarNb B p.1) :=
      (hb₀_c.comp continuous_fst).add (continuous_snd.mul (hnb_c.comp continuous_fst))
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul hα).add hβ)))).prodMk
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (hα.add (continuous_const.mul hβ)))))
  have hA_cont : Continuous (fun p : ℝ × ℝ ↦ collarEval (collarFOpp m L) B L p.1 p.2) :=
    (continuous_eval_mv2 (collarFOpp m L)).comp hΨ_cont
  have hB_cont : Continuous (fun p : ℝ × ℝ ↦ collarEval (collarFSame m L) B L p.1 p.2) :=
    (continuous_eval_mv2 (collarFSame m L)).comp hΨ_cont
  have hφ_cont : Continuous (fun p : ℝ × ℝ ↦ collarPhi B L p.1 p.2) :=
    (hA_cont.div hB_cont (fun p ↦ hB_ne p.1 p.2)).sub continuous_const
  have hAs_cont : Continuous (fun p : ℝ × ℝ ↦ collarDs (collarFOpp m L) B L p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 (collarFOpp m L))).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 (collarFOpp m L))).comp hΨ_cont
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul (continuous_const.mul
      ((continuous_const.mul (hna_c.comp continuous_fst)).add (hnb_c.comp continuous_fst))))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul (continuous_const.mul
        ((hna_c.comp continuous_fst).add (continuous_const.mul (hnb_c.comp continuous_fst))))))
  have hBs_cont : Continuous (fun p : ℝ × ℝ ↦ collarDs (collarFSame m L) B L p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 (collarFSame m L))).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 (collarFSame m L))).comp hΨ_cont
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul (continuous_const.mul
      ((continuous_const.mul (hna_c.comp continuous_fst)).add (hnb_c.comp continuous_fst))))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul (continuous_const.mul
        ((hna_c.comp continuous_fst).add (continuous_const.mul (hnb_c.comp continuous_fst))))))
  have hAθ_cont : Continuous (fun p : ℝ × ℝ ↦ collarDθ (collarFOpp m L) B L p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 (collarFOpp m L))).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 (collarFOpp m L))).comp hΨ_cont
    have da : Continuous (fun p : ℝ × ℝ ↦ collarA₀' B p.1 + p.2 * collarNa' B p.1) :=
      (ha₀'_c.comp continuous_fst).add (continuous_snd.mul (hna'_c.comp continuous_fst))
    have db : Continuous (fun p : ℝ × ℝ ↦ collarB₀' B p.1 + p.2 * collarNb' B p.1) :=
      (hb₀'_c.comp continuous_fst).add (continuous_snd.mul (hnb'_c.comp continuous_fst))
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul
      (continuous_const.mul ((continuous_const.mul da).add db)))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul
        (continuous_const.mul (da.add (continuous_const.mul db)))))
  have hBθ_cont : Continuous (fun p : ℝ × ℝ ↦ collarDθ (collarFSame m L) B L p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 (collarFSame m L))).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 (collarFSame m L))).comp hΨ_cont
    have da : Continuous (fun p : ℝ × ℝ ↦ collarA₀' B p.1 + p.2 * collarNa' B p.1) :=
      (ha₀'_c.comp continuous_fst).add (continuous_snd.mul (hna'_c.comp continuous_fst))
    have db : Continuous (fun p : ℝ × ℝ ↦ collarB₀' B p.1 + p.2 * collarNb' B p.1) :=
      (hb₀'_c.comp continuous_fst).add (continuous_snd.mul (hnb'_c.comp continuous_fst))
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul
      (continuous_const.mul ((continuous_const.mul da).add db)))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul
        (continuous_const.mul (da.add (continuous_const.mul db)))))
  have hφs_cont : Continuous (fun p : ℝ × ℝ ↦ collarPhiS B L p.1 p.2) :=
    ((hAs_cont.mul hB_cont).sub (hA_cont.mul hBs_cont)).div (hB_cont.pow 2)
      (fun p ↦ pow_ne_zero 2 (hB_ne p.1 p.2))
  have hφθ_cont : Continuous (fun p : ℝ × ℝ ↦ collarPhiΘ B L p.1 p.2) :=
    ((hAθ_cont.mul hB_cont).sub (hA_cont.mul hBθ_cont)).div (hB_cont.pow 2)
      (fun p ↦ pow_ne_zero 2 (hB_ne p.1 p.2))
  have hφ_ds : ∀ θ s, HasDerivAt (fun u ↦ collarPhi B L θ u) (collarPhiS B L θ s) s := fun θ s ↦ by
    have hx : HasDerivAt (fun u ↦ (collarPsi B L θ u).1)
        ((collarPsi B L θ s).1 * (L * (2 * collarNa B θ + collarNb B θ))) s := by
      have h1 := (((hasDerivAt_id s).mul_const (collarNa B θ)).const_add (collarA₀ B θ)).const_mul 2
      have h2 := ((hasDerivAt_id s).mul_const (collarNb B θ)).const_add (collarB₀ B θ)
      have hlin : HasDerivAt (fun u ↦ L * (2 * (collarA₀ B θ + u * collarNa B θ) +
          (collarB₀ B θ + u * collarNb B θ))) (L * (2 * collarNa B θ + collarNb B θ)) s :=
        ((h1.add h2).const_mul L).congr_deriv (by ring)
      exact (hlin.exp.const_mul (1 : ℝ)).congr_deriv (by dsimp only [collarPsi, hexLogMap]; ring)
    have hy : HasDerivAt (fun u ↦ (collarPsi B L θ u).2)
        ((collarPsi B L θ s).2 * (L * (collarNa B θ + 2 * collarNb B θ))) s := by
      have h1 := ((hasDerivAt_id s).mul_const (collarNa B θ)).const_add (collarA₀ B θ)
      have h2 := (((hasDerivAt_id s).mul_const (collarNb B θ)).const_add (collarB₀ B θ)).const_mul 2
      have hlin : HasDerivAt (fun u ↦ L * ((collarA₀ B θ + u * collarNa B θ) +
          2 * (collarB₀ B θ + u * collarNb B θ))) (L * (collarNa B θ + 2 * collarNb B θ)) s :=
        ((h1.add h2).const_mul L).congr_deriv (by ring)
      exact (hlin.exp.const_mul (1 : ℝ)).congr_deriv (by dsimp only [collarPsi, hexLogMap]; ring)
    exact ((hasDerivAt_eval_mv2 (collarFOpp m L) hx hy).div
      (hasDerivAt_eval_mv2 (collarFSame m L) hx hy) (hB_ne θ s)).sub_const 1
  have hφ_dθ : ∀ θ s, HasDerivAt (fun t ↦ collarPhi B L t s) (collarPhiΘ B L θ s) θ := fun θ s ↦ by
    have hαd : HasDerivAt (fun t ↦ collarA₀ B t + s * collarNa B t)
        (collarA₀' B θ + s * collarNa' B θ) θ :=
      (collarA₀_deriv B θ).add ((collarNa_deriv B θ).const_mul s)
    have hβd : HasDerivAt (fun t ↦ collarB₀ B t + s * collarNb B t)
        (collarB₀' B θ + s * collarNb' B θ) θ :=
      (collarB₀_deriv B θ).add ((collarNb_deriv B θ).const_mul s)
    have h1d : HasDerivAt
        (fun t ↦ L * (2 * (collarA₀ B t + s * collarNa B t) + (collarB₀ B t + s * collarNb B t)))
        (L * (2 * (collarA₀' B θ + s * collarNa' B θ) + (collarB₀' B θ + s * collarNb' B θ))) θ :=
      ((hαd.const_mul 2).add hβd).const_mul L
    have hx : HasDerivAt (fun t ↦ (collarPsi B L t s).1)
        ((collarPsi B L θ s).1 * (L * (2 * (collarA₀' B θ + s * collarNa' B θ) +
          (collarB₀' B θ + s * collarNb' B θ)))) θ :=
      (h1d.exp.const_mul (1 : ℝ)).congr_deriv (by dsimp only [collarPsi, hexLogMap]; ring)
    have h2d : HasDerivAt
        (fun t ↦ L * ((collarA₀ B t + s * collarNa B t) + 2 * (collarB₀ B t + s * collarNb B t)))
        (L * ((collarA₀' B θ + s * collarNa' B θ) + 2 * (collarB₀' B θ + s * collarNb' B θ))) θ :=
      (hαd.add (hβd.const_mul 2)).const_mul L
    have hy : HasDerivAt (fun t ↦ (collarPsi B L t s).2)
        ((collarPsi B L θ s).2 * (L * ((collarA₀' B θ + s * collarNa' B θ) +
          2 * (collarB₀' B θ + s * collarNb' B θ)))) θ :=
      (h2d.exp.const_mul (1 : ℝ)).congr_deriv (by dsimp only [collarPsi, hexLogMap]; ring)
    exact ((hasDerivAt_eval_mv2 (collarFOpp m L) hx hy).div
      (hasDerivAt_eval_mv2 (collarFSame m L) hx hy) (hB_ne θ s)).sub_const 1
  exact ⟨hΨ_cont, hφ_cont, hφs_cont, hφθ_cont, hφ_ds, hφ_dθ⟩

private lemma collar_implicit_root_cont_deriv
    (φ φ_θ φ_s : ℝ → ℝ → ℝ) (s_fn : ℝ → ℝ)
    (hφ_cont : Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2))
    (hφs_cont : Continuous (fun p : ℝ × ℝ ↦ φ_s p.1 p.2))
    (hφθ_cont : Continuous (fun p : ℝ × ℝ ↦ φ_θ p.1 p.2))
    (hφ_ds : ∀ θ s, HasDerivAt (fun u ↦ φ θ u) (φ_s θ s) s)
    (hφ_dθ : ∀ θ s, HasDerivAt (fun t ↦ φ t s) (φ_θ θ s) θ)
    (hφs_pos : ∀ θ, ∀ s ∈ Set.Icc (0 : ℝ) (27 / 20), 0 < φ_s θ s)
    (hmono : ∀ θ, StrictMonoOn (fun s ↦ φ θ s) (Set.Icc 0 (27 / 20)))
    (hs_mem : ∀ θ, s_fn θ ∈ Set.Ioo (0 : ℝ) (27 / 20))
    (hs_zero : ∀ θ, φ θ (s_fn θ) = 0) :
    Continuous s_fn ∧
      (∀ θ, HasDerivAt s_fn (-φ_θ θ (s_fn θ) / φ_s θ (s_fn θ)) θ) ∧
      Continuous (fun θ ↦ -φ_θ θ (s_fn θ) / φ_s θ (s_fn θ)) := by
  have hs_cont : Continuous s_fn := by
    rw [continuous_iff_continuousAt]
    intro θ₀; rw [Metric.continuousAt_iff]; intro ε hε
    set s₀ := s_fn θ₀
    set ε' := min (ε / 2) (min s₀ (27 / 20 - s₀))
    have hε'_pos : 0 < ε' := by have h1 := (hs_mem θ₀).1; have h2 := (hs_mem θ₀).2; positivity
    have hm1 : s₀ - ε' ∈ Set.Icc (0 : ℝ) (27 / 20) :=
      ⟨by linarith [min_le_right (ε / 2) (min s₀ (27 / 20 - s₀)), min_le_left s₀ (27 / 20 - s₀)],
       by linarith [(hs_mem θ₀).2]⟩
    have hm2 : s₀ + ε' ∈ Set.Icc (0 : ℝ) (27 / 20) :=
      ⟨by linarith [(hs_mem θ₀).1],
       by linarith [min_le_right (ε / 2) (min s₀ (27 / 20 - s₀)), min_le_right s₀ (27 / 20 - s₀)]⟩
    have hlo_lt : φ θ₀ (s₀ - ε') < 0 := by
      have := hmono θ₀ hm1 ⟨le_of_lt (hs_mem θ₀).1, le_of_lt (hs_mem θ₀).2⟩ (by linarith)
      dsimp only at this; rwa [hs_zero θ₀] at this
    have hhi_gt : 0 < φ θ₀ (s₀ + ε') := by
      have := hmono θ₀ ⟨le_of_lt (hs_mem θ₀).1, le_of_lt (hs_mem θ₀).2⟩ hm2 (by linarith)
      dsimp only at this; rwa [hs_zero θ₀] at this
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp
      ((hφ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually (gt_mem_nhds hlo_lt))
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp
      ((hφ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually (lt_mem_nhds hhi_gt))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ ↦ ?_⟩
    have hlo' : φ θ (s₀ - ε') < 0 := h1 (lt_of_lt_of_le hθ (min_le_left _ _))
    have hhi' : 0 < φ θ (s₀ + ε') := h2 (lt_of_lt_of_le hθ (min_le_right _ _))
    have hlt1 : s₀ - ε' < s_fn θ := by
      by_contra hge; push Not at hge
      have := (hmono θ).monotoneOn ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩ hm1 hge
      rw [hs_zero θ] at this; linarith
    have hlt2 : s_fn θ < s₀ + ε' := by
      by_contra hge; push Not at hge
      have := (hmono θ).monotoneOn hm2 ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩ hge
      rw [hs_zero θ] at this; linarith
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith
  have hs_deriv : ∀ θ, HasDerivAt s_fn (-φ_θ θ (s_fn θ) / φ_s θ (s_fn θ)) θ := fun θ ↦
    hasDerivAt_implicit_1d (fun p : ℝ × ℝ ↦ φ p.1 p.2) (fun p : ℝ × ℝ ↦ φ_θ p.1 p.2)
      (fun p : ℝ × ℝ ↦ φ_s p.1 p.2) s_fn θ (Filter.Eventually.of_forall hs_zero)
      (hφ_dθ θ (s_fn θ)) (Filter.Eventually.of_forall fun p ↦ hφ_ds p.1 p.2) hφs_cont.continuousAt
      (ne_of_gt (hφs_pos θ (s_fn θ) ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩))
      hs_cont.continuousAt
  have hs'_cont : Continuous (fun θ ↦ -φ_θ θ (s_fn θ) / φ_s θ (s_fn θ)) :=
    (hφθ_cont.comp (continuous_id.prodMk hs_cont)).neg.div
      (hφs_cont.comp (continuous_id.prodMk hs_cont))
      (fun θ ↦ ne_of_gt (hφs_pos θ (s_fn θ) ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩))
  exact ⟨hs_cont, hs_deriv, hs'_cont⟩

private lemma collar_root_exists {m : ℕ} (hm : 4 ≤ m) (heven : Even m) (B : OuterCollarBase m)
    {L : ℝ} (hL : 0 < L) (hL_20 : 1000 * ((m : ℝ) + 1) ^ 3 < Real.exp (L / 20)) :
    ∃ s_fn s_fn' : ℝ → ℝ,
      (∀ θ, s_fn θ ∈ Set.Ioo (0 : ℝ) (27 / 20)) ∧
      (∀ θ, collarPhi B L θ (s_fn θ) = 0) ∧
      (∀ θ s, s ∈ Set.Icc (0 : ℝ) (27 / 20) → collarPhi B L θ s = 0 → s = s_fn θ) ∧
      (∀ θ, s_fn (θ + 2 * Real.pi) = s_fn θ) ∧
      Continuous s_fn ∧
      (∀ θ, HasDerivAt s_fn (s_fn' θ) θ) ∧
      Continuous s_fn' := by
  obtain ⟨_, hφ_cont, hφs_cont, hφθ_cont, hφ_ds, hφ_dθ⟩ := collarPhi_cont_and_derivs hm B L
  have hφs_pos : ∀ θ, ∀ s ∈ Set.Icc (0 : ℝ) (27 / 20), 0 < collarPhiS B L θ s := fun θ s hs ↦
    div_pos (collar_deriv_pos hm heven B hL hL_20 θ s hs)
      (sq_pos_of_pos (collar_same_pos hm B L θ s))
  have hmono : ∀ θ, StrictMonoOn (fun s ↦ collarPhi B L θ s) (Set.Icc 0 (27 / 20)) := fun θ ↦ by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (27 / 20))
    · exact (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    · intro s hs; rw [interior_Icc] at hs; rw [(hφ_ds θ s).deriv]
      exact hφs_pos θ s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hex_s : ∀ θ : ℝ, ∃ s ∈ Set.Ioo (0 : ℝ) (27 / 20), collarPhi B L θ s = 0 := fun θ ↦ by
    have hlo : collarPhi B L θ 0 < 0 := by
      unfold collarPhi; rw [sub_neg, div_lt_one (collar_same_pos hm B L θ 0)]
      exact collar_neg0 hm heven B hL hL_20 θ
    have hhi : 0 < collarPhi B L θ (27 / 20) := by
      unfold collarPhi; rw [sub_pos, one_lt_div (collar_same_pos hm B L θ (27 / 20))]
      exact collar_pos_ge hm heven B hL hL_20 θ (27 / 20) le_rfl
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (by norm_num)
      (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn ⟨le_of_lt hlo, le_of_lt hhi⟩
    have hs_eq' : collarPhi B L θ s = 0 := hs_eq
    have hne0 : (0 : ℝ) ≠ s := fun h0 ↦ by rw [← h0] at hs_eq'; linarith
    have hne1 : s ≠ 27 / 20 := fun h0 ↦ by rw [h0] at hs_eq'; linarith
    exact ⟨s, ⟨lt_of_le_of_ne hs_mem.1 hne0, lt_of_le_of_ne hs_mem.2 hne1⟩, hs_eq⟩
  choose s_fn hs_mem hs_zero using hex_s
  have hs_uniq : ∀ θ s, s ∈ Set.Icc (0 : ℝ) (27 / 20) → collarPhi B L θ s = 0 → s = s_fn θ :=
    fun θ s hs h0 ↦
      (hmono θ).injOn hs ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩ (h0.trans (hs_zero θ).symm)
  have ha₀_per : ∀ θ, collarA₀ B (θ + 2 * Real.pi) = collarA₀ B θ := fun θ ↦ by
    simp [collarA₀, B.hr₀_per, Real.cos_add_two_pi]
  have hb₀_per : ∀ θ, collarB₀ B (θ + 2 * Real.pi) = collarB₀ B θ := fun θ ↦ by
    simp [collarB₀, B.hr₀_per, Real.sin_add_two_pi]
  have hna_per : ∀ θ, collarNa B (θ + 2 * Real.pi) = collarNa B θ := fun θ ↦ by
    simp [collarNa, collarDen, collarPa, collarPb, collarPc, collarC₀, ha₀_per, hb₀_per]
  have hnb_per : ∀ θ, collarNb B (θ + 2 * Real.pi) = collarNb B θ := fun θ ↦ by
    simp [collarNb, collarDen, collarPa, collarPb, collarPc, collarC₀, ha₀_per, hb₀_per]
  have hs_per : ∀ θ, s_fn (θ + 2 * Real.pi) = s_fn θ := fun θ ↦ by
    refine (hs_uniq (θ + 2 * Real.pi) (s_fn θ) ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩ ?_).symm
    have hΨ_per : collarPsi B L (θ + 2 * Real.pi) (s_fn θ) = collarPsi B L θ (s_fn θ) := by
      simp only [collarPsi, ha₀_per, hb₀_per, hna_per, hnb_per]
    simp only [collarPhi, collarEval, hΨ_per]; exact hs_zero θ
  obtain ⟨hs_cont, hs_deriv, hs'_cont⟩ := collar_implicit_root_cont_deriv
    (collarPhi B L) (collarPhiΘ B L) (collarPhiS B L) s_fn
    hφ_cont hφs_cont hφθ_cont hφ_ds hφ_dθ hφs_pos hmono hs_mem hs_zero
  exact ⟨s_fn, fun θ ↦ -collarPhiΘ B L θ (s_fn θ) / collarPhiS B L θ (s_fn θ),
    hs_mem, hs_zero, hs_uniq, hs_per, hs_cont, hs_deriv, hs'_cont⟩

set_option maxHeartbeats 800000 in
-- signed area homotopy comparison along the collar
private lemma collar_signed_area_neg {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m)
    {L : ℝ} (hL : 0 < L) (s_fn s_fn' : ℝ → ℝ)
    (hs_pos : ∀ θ, 0 < s_fn θ)
    (hs_per : ∀ θ, s_fn (θ + 2 * Real.pi) = s_fn θ)
    (hs_cont : Continuous s_fn)
    (hs_deriv : ∀ θ, HasDerivAt s_fn (s_fn' θ) θ)
    (hs'_cont : Continuous s_fn') :
    let γ : ℝ → ℝ × ℝ := fun θ ↦ collarPsi B L θ (s_fn θ)
    let α' : ℝ → ℝ := fun θ ↦ collarA₀' B θ + (s_fn' θ * collarNa B θ + s_fn θ * collarNa' B θ)
    let β' : ℝ → ℝ := fun θ ↦ collarB₀' B θ + (s_fn' θ * collarNb B θ + s_fn θ * collarNb' B θ)
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ).2 * ((γ θ).1 * (L * (2 * α' θ + β' θ)))) < 0 := by
  intro γ α' β'
  obtain ⟨hr₀_c, _, _, ha₀'_c, hb₀'_c, hna_c, hnb_c, hna'_c, hnb'_c⟩ := collar_base_cont B
  have ha₀_per : ∀ θ, collarA₀ B (θ + 2 * Real.pi) = collarA₀ B θ := fun θ ↦ by
    simp [collarA₀, B.hr₀_per, Real.cos_add_two_pi]
  have hb₀_per : ∀ θ, collarB₀ B (θ + 2 * Real.pi) = collarB₀ B θ := fun θ ↦ by
    simp [collarB₀, B.hr₀_per, Real.sin_add_two_pi]
  have hna_per : ∀ θ, collarNa B (θ + 2 * Real.pi) = collarNa B θ := fun θ ↦ by
    simp [collarNa, collarDen, collarPa, collarPb, collarPc, collarC₀, ha₀_per, hb₀_per]
  have hnb_per : ∀ θ, collarNb B (θ + 2 * Real.pi) = collarNb B θ := fun θ ↦ by
    simp [collarNb, collarDen, collarPa, collarPb, collarPc, collarC₀, ha₀_per, hb₀_per]
  let dα : ℝ → ℝ := fun θ ↦ s_fn θ * collarNa B θ
  let dβ : ℝ → ℝ := fun θ ↦ s_fn θ * collarNb B θ
  let dα' : ℝ → ℝ := fun θ ↦ s_fn' θ * collarNa B θ + s_fn θ * collarNa' B θ
  let dβ' : ℝ → ℝ := fun θ ↦ s_fn' θ * collarNb B θ + s_fn θ * collarNb' B θ
  let I_scale : ℝ → ℝ := fun c ↦
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (hexLogMap 1 1 L ((m : ℝ) / 3 + c * (B.r₀ θ * Real.cos θ))
        ((m : ℝ) / 3 + c * (B.r₀ θ * Real.sin θ))).2 *
      ((hexLogMap 1 1 L ((m : ℝ) / 3 + c * (B.r₀ θ * Real.cos θ))
        ((m : ℝ) / 3 + c * (B.r₀ θ * Real.sin θ))).1 *
        (L * (2 * (c * collarA₀' B θ) + c * collarB₀' B θ)))
  have hI_lt : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → I_scale c₂ < I_scale c₁ := fun c₁ c₂ hc₁ hlt ↦ by
    have h := hexLogMap_collar_signedArea_lt hL
      (fun θ ↦ (m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.cos θ)) (fun θ ↦ c₁ * collarA₀' B θ)
      (fun θ ↦ (m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.sin θ)) (fun θ ↦ c₁ * collarB₀' B θ)
      (fun θ ↦ (c₂ - c₁) * (B.r₀ θ * Real.cos θ)) (fun θ ↦ (c₂ - c₁) * collarA₀' B θ)
      (fun θ ↦ (c₂ - c₁) * (B.r₀ θ * Real.sin θ)) (fun θ ↦ (c₂ - c₁) * collarB₀' B θ)
      (fun θ ↦ by simp [B.hr₀_per, Real.cos_add_two_pi])
      (fun θ ↦ by simp [B.hr₀_per, Real.sin_add_two_pi])
      (fun θ ↦ by simp [B.hr₀_per, Real.cos_add_two_pi])
      (fun θ ↦ by simp [B.hr₀_per, Real.sin_add_two_pi])
      (fun θ ↦ ((((B.hr₀_deriv θ).mul (Real.hasDerivAt_cos θ)).const_mul c₁).const_add
        ((m : ℝ) / 3)).congr_deriv (by unfold collarA₀'; ring))
      (fun θ ↦ ((((B.hr₀_deriv θ).mul (Real.hasDerivAt_sin θ)).const_mul c₁).const_add
        ((m : ℝ) / 3)).congr_deriv (by unfold collarB₀'; ring))
      (fun θ ↦ (((B.hr₀_deriv θ).mul (Real.hasDerivAt_cos θ)).const_mul (c₂ - c₁)).congr_deriv
        (by unfold collarA₀'; ring))
      (fun θ ↦ (((B.hr₀_deriv θ).mul (Real.hasDerivAt_sin θ)).const_mul (c₂ - c₁)).congr_deriv
        (by unfold collarB₀'; ring))
      (continuous_const.mul ha₀'_c) (continuous_const.mul hb₀'_c)
      (continuous_const.mul ha₀'_c) (continuous_const.mul hb₀'_c)
      (fun t ht θ ↦ by
        have hdet : ((c₂ - c₁) * (B.r₀ θ * Real.cos θ)) *
            (c₁ * collarB₀' B θ + t * ((c₂ - c₁) * collarB₀' B θ)) -
            ((c₂ - c₁) * (B.r₀ θ * Real.sin θ)) *
            (c₁ * collarA₀' B θ + t * ((c₂ - c₁) * collarA₀' B θ)) =
            (c₂ - c₁) * (c₁ + t * (c₂ - c₁)) * B.r₀ θ ^ 2 := by
          unfold collarA₀' collarB₀'
          linear_combination (c₂ - c₁) * (c₁ + t * (c₂ - c₁)) * B.r₀ θ ^ 2 *
            Real.cos_sq_add_sin_sq θ
        rw [hdet]
        have h1 : 0 < c₂ - c₁ := by linarith
        have h2 : 0 < c₁ + t * (c₂ - c₁) := by nlinarith [ht.1]
        have h3 : 0 < B.r₀ θ ^ 2 := sq_pos_of_pos (B.hr₀_pos θ)
        positivity)
    have hlhs : I_scale c₂ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (hexLogMap 1 1 L (((m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.cos θ)) + 1 * ((c₂ - c₁) * (B.r₀ θ * Real.cos θ)))
            (((m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.sin θ)) + 1 * ((c₂ - c₁) * (B.r₀ θ * Real.sin θ)))).2 *
          ((hexLogMap 1 1 L (((m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.cos θ)) + 1 * ((c₂ - c₁) * (B.r₀ θ * Real.cos θ)))
            (((m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.sin θ)) + 1 * ((c₂ - c₁) * (B.r₀ θ * Real.sin θ)))).1 *
            (L * (2 * (c₁ * collarA₀' B θ + 1 * ((c₂ - c₁) * collarA₀' B θ)) +
              (c₁ * collarB₀' B θ + 1 * ((c₂ - c₁) * collarB₀' B θ))))) := by
      dsimp only [I_scale]; congr 1; ext θ
      have e1 : (m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.cos θ) + 1 * ((c₂ - c₁) * (B.r₀ θ * Real.cos θ)) =
          (m : ℝ) / 3 + c₂ * (B.r₀ θ * Real.cos θ) := by ring
      have e2 : (m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.sin θ) + 1 * ((c₂ - c₁) * (B.r₀ θ * Real.sin θ)) =
          (m : ℝ) / 3 + c₂ * (B.r₀ θ * Real.sin θ) := by ring
      have e3 : 2 * (c₁ * collarA₀' B θ + 1 * ((c₂ - c₁) * collarA₀' B θ)) +
          (c₁ * collarB₀' B θ + 1 * ((c₂ - c₁) * collarB₀' B θ)) =
          2 * (c₂ * collarA₀' B θ) + c₂ * collarB₀' B θ := by ring
      rw [e1, e2, e3]
    have hrhs : I_scale c₁ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (hexLogMap 1 1 L (((m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.cos θ)) + 0 * ((c₂ - c₁) * (B.r₀ θ * Real.cos θ)))
            (((m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.sin θ)) + 0 * ((c₂ - c₁) * (B.r₀ θ * Real.sin θ)))).2 *
          ((hexLogMap 1 1 L (((m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.cos θ)) + 0 * ((c₂ - c₁) * (B.r₀ θ * Real.cos θ)))
            (((m : ℝ) / 3 + c₁ * (B.r₀ θ * Real.sin θ)) + 0 * ((c₂ - c₁) * (B.r₀ θ * Real.sin θ)))).1 *
            (L * (2 * (c₁ * collarA₀' B θ + 0 * ((c₂ - c₁) * collarA₀' B θ)) +
              (c₁ * collarB₀' B θ + 0 * ((c₂ - c₁) * collarB₀' B θ))))) := by
      dsimp only [I_scale]; congr 1; ext θ; simp only [zero_mul, add_zero]
    rw [hlhs, hrhs]; exact h
  have hI_cont : Continuous I_scale := by
    have h2 : Continuous (fun p : ℝ × ℝ ↦
        (hexLogMap 1 1 L ((m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.cos p.2))
          ((m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.sin p.2))).2 *
        ((hexLogMap 1 1 L ((m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.cos p.2))
          ((m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.sin p.2))).1 *
          (L * (2 * (p.1 * collarA₀' B p.2) + p.1 * collarB₀' B p.2)))) := by
      have ha : Continuous (fun p : ℝ × ℝ ↦ (m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.cos p.2)) :=
        continuous_const.add (continuous_fst.mul
          ((hr₀_c.comp continuous_snd).mul (Real.continuous_cos.comp continuous_snd)))
      have hb : Continuous (fun p : ℝ × ℝ ↦ (m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.sin p.2)) :=
        continuous_const.add (continuous_fst.mul
          ((hr₀_c.comp continuous_snd).mul (Real.continuous_sin.comp continuous_snd)))
      have hx : Continuous (fun p : ℝ × ℝ ↦
          1 * Real.exp (L * (2 * ((m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.cos p.2)) +
            ((m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.sin p.2))))) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_const.mul ha).add hb)))
      have hy : Continuous (fun p : ℝ × ℝ ↦
          1 * Real.exp (L * (((m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.cos p.2)) +
            2 * ((m : ℝ) / 3 + p.1 * (B.r₀ p.2 * Real.sin p.2))))) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (ha.add (continuous_const.mul hb))))
      have hu : Continuous (fun p : ℝ × ℝ ↦
          L * (2 * (p.1 * collarA₀' B p.2) + p.1 * collarB₀' B p.2)) :=
        continuous_const.mul ((continuous_const.mul (continuous_fst.mul
          (ha₀'_c.comp continuous_snd))).add (continuous_fst.mul (hb₀'_c.comp continuous_snd)))
      exact hy.mul (hx.mul hu)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 (2 * Real.pi)
  have hI0 : I_scale 0 = 0 := by simp [I_scale]
  have hI_half_le : I_scale (1 / 2) ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hev := (hI_cont.continuousAt.eventually (gt_mem_nhds (by rwa [hI0] : I_scale 0 < I_scale (1 / 2))))
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp hev
    let c := min (δ / 2) (1 / 4)
    have hc_pos : 0 < c := by positivity
    have hc_lt : c < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hc_ball : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]; linarith [min_le_left (δ / 2) (1 / 4)]
    linarith [hmem hc_ball, hI_lt c (1 / 2) hc_pos hc_lt]
  have hI1_neg : I_scale 1 < 0 := lt_of_lt_of_le (hI_lt (1 / 2) 1 (by norm_num) (by norm_num)) hI_half_le
  have h2 := hexLogMap_collar_signedArea_lt hL
    (collarA₀ B) (collarA₀' B) (collarB₀ B) (collarB₀' B)
    dα dα' dβ dβ'
    ha₀_per hb₀_per
    (fun θ ↦ by simp only [dα, hs_per, hna_per])
    (fun θ ↦ by simp only [dβ, hs_per, hnb_per])
    (collarA₀_deriv B) (collarB₀_deriv B)
    (fun θ ↦ (hs_deriv θ).mul (collarNa_deriv B θ))
    (fun θ ↦ (hs_deriv θ).mul (collarNb_deriv B θ))
    ha₀'_c hb₀'_c
    ((hs'_cont.mul hna_c).add (hs_cont.mul hna'_c))
    ((hs'_cont.mul hnb_c).add (hs_cont.mul hnb'_c))
    (fun t ht θ ↦ by
      have hdet : dα θ * (collarB₀' B θ + t * dβ' θ) - dβ θ * (collarA₀' B θ + t * dα' θ) =
          s_fn θ * ((collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ) +
            t * s_fn θ * (collarNa B θ * collarNb' B θ - collarNb B θ * collarNa' B θ)) := by
        dsimp only [dα, dβ, dα', dβ']; ring
      rw [hdet]
      have hspos := hs_pos θ
      have hpos1 := collar_det_base_pos hm B θ
      have hnn2 := collar_det_deriv_nonneg hm B θ
      have ht0 := ht.1
      exact mul_pos hspos
        (add_pos_of_pos_of_nonneg hpos1 (mul_nonneg (mul_nonneg ht0 hspos.le) hnn2)))
  have h2_lhs : (∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ).2 * ((γ θ).1 * (L * (2 * α' θ + β' θ)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (hexLogMap 1 1 L (collarA₀ B θ + 1 * dα θ) (collarB₀ B θ + 1 * dβ θ)).2 *
        ((hexLogMap 1 1 L (collarA₀ B θ + 1 * dα θ) (collarB₀ B θ + 1 * dβ θ)).1 *
          (L * (2 * (collarA₀' B θ + 1 * dα' θ) + (collarB₀' B θ + 1 * dβ' θ)))) := by
    congr 1; ext θ; simp only [γ, collarPsi, α', β', dα, dβ, dα', dβ', one_mul]
  have h2_rhs : I_scale 1 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (hexLogMap 1 1 L (collarA₀ B θ + 0 * dα θ) (collarB₀ B θ + 0 * dβ θ)).2 *
        ((hexLogMap 1 1 L (collarA₀ B θ + 0 * dα θ) (collarB₀ B θ + 0 * dβ θ)).1 *
          (L * (2 * (collarA₀' B θ + 0 * dα' θ) + (collarB₀' B θ + 0 * dβ' θ)))) := by
    dsimp only [I_scale]; congr 1; ext θ
    simp only [collarA₀, collarB₀, one_mul, zero_mul, add_zero]
  have h2' :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (hexLogMap 1 1 L (collarA₀ B θ + 1 * dα θ) (collarB₀ B θ + 1 * dβ θ)).2 *
        ((hexLogMap 1 1 L (collarA₀ B θ + 1 * dα θ) (collarB₀ B θ + 1 * dβ θ)).1 *
          (L * (2 * (collarA₀' B θ + 1 * dα' θ) + (collarB₀' B θ + 1 * dβ' θ))))) <
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (hexLogMap 1 1 L (collarA₀ B θ + 0 * dα θ) (collarB₀ B θ + 0 * dβ θ)).2 *
        ((hexLogMap 1 1 L (collarA₀ B θ + 0 * dα θ) (collarB₀ B θ + 0 * dβ θ)).1 *
          (L * (2 * (collarA₀' B θ + 0 * dα' θ) + (collarB₀' B θ + 0 * dβ' θ))))) := h2
  rw [h2_lhs]; rw [← h2_rhs] at h2'; linarith

/-! ## 6. Main Outer-Oval Theorem in Q1 -/

set_option maxHeartbeats 800000 in
-- outer-collar SmoothOval assembly with opaque OuterCollarBase parameter
private lemma evenViroPoly_outer_oval_of_base {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (B : OuterCollarBase m) {L : ℝ}
    (hL_ge : 200 * (1000 * ((m : ℝ) + 1) ^ 3 + 1) ≤ L) :
    ∃ O : SmoothOval (evenViroPoly m L),
      O.W = {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧
        outerTarget < phiTri m (hexLogInv L q.1 q.2).1 (hexLogInv L q.1 q.2).2} := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hL : 0 < L := by linarith [show (0 : ℝ) < 200 * (1000 * ((m : ℝ) + 1) ^ 3 + 1) by positivity]
  have hL_200 : 1000 * ((m : ℝ) + 1) ^ 3 < Real.exp (L / 200) := by
    have h1 := Real.add_one_lt_exp (show L / 200 ≠ 0 by positivity)
    linarith
  have hL_20 : 1000 * ((m : ℝ) + 1) ^ 3 < Real.exp (L / 20) :=
    lt_of_lt_of_le hL_200 (Real.exp_le_exp.mpr (by linarith))
  have hf_eq : evenViroPoly m L = collarFOpp m L - collarFSame m L := eval_evenViroPoly_split m L
  obtain ⟨_, _, _, ha₀'_c, hb₀'_c, hna_c, hnb_c, hna'_c, hnb'_c⟩ := collar_base_cont B
  obtain ⟨hΨ_cont, _, _, _, _, _⟩ := collarPhi_cont_and_derivs hm B L
  obtain ⟨s_fn, s_fn', hs_mem, hs_zero, hs_uniq, hs_per, hs_cont, hs_deriv, hs'_cont⟩ :=
    collar_root_exists hm heven B hL hL_20
  have ha₀_per : ∀ θ, collarA₀ B (θ + 2 * Real.pi) = collarA₀ B θ := fun θ ↦ by
    simp [collarA₀, B.hr₀_per, Real.cos_add_two_pi]
  have hb₀_per : ∀ θ, collarB₀ B (θ + 2 * Real.pi) = collarB₀ B θ := fun θ ↦ by
    simp [collarB₀, B.hr₀_per, Real.sin_add_two_pi]
  have hna_per : ∀ θ, collarNa B (θ + 2 * Real.pi) = collarNa B θ := fun θ ↦ by
    simp [collarNa, collarDen, collarPa, collarPb, collarPc, collarC₀, ha₀_per, hb₀_per]
  have hnb_per : ∀ θ, collarNb B (θ + 2 * Real.pi) = collarNb B θ := fun θ ↦ by
    simp [collarNb, collarDen, collarPa, collarPb, collarPc, collarC₀, ha₀_per, hb₀_per]
  let γ : ℝ → ℝ × ℝ := fun θ ↦ collarPsi B L θ (s_fn θ)
  let α' : ℝ → ℝ := fun θ ↦ collarA₀' B θ + (s_fn' θ * collarNa B θ + s_fn θ * collarNa' B θ)
  let β' : ℝ → ℝ := fun θ ↦ collarB₀' B θ + (s_fn' θ * collarNb B θ + s_fn θ * collarNb' B θ)
  let γ' : ℝ → ℝ × ℝ := fun θ ↦
    ((γ θ).1 * (L * (2 * α' θ + β' θ)), (γ θ).2 * (L * (α' θ + 2 * β' θ)))
  let W : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧
    outerTarget < phiTri m (hexLogInv L q.1 q.2).1 (hexLogInv L q.1 q.2).2}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hc1 : ContinuousAt (fun p : ℝ × ℝ ↦ p.1) q := continuous_fst.continuousAt
    have hc2 : ContinuousAt (fun p : ℝ × ℝ ↦ p.2) q := continuous_snd.continuousAt
    have hcPhi : ContinuousAt (fun p : ℝ × ℝ ↦
        phiTri m (hexLogInv L p.1 p.2).1 (hexLogInv L p.1 p.2).2) q :=
      (continuous_phiTri m).continuousAt.comp (continuous_hexLogInv hL (ne_of_gt hq.1) (ne_of_gt hq.2.1))
    filter_upwards [hc1.eventually (lt_mem_nhds hq.1), hc2.eventually (lt_mem_nhds hq.2.1),
      hcPhi.eventually (lt_mem_nhds hq.2.2)] with p hp1 hp2 hp3
    exact ⟨hp1, hp2, hp3⟩
  have hAB_eq : ∀ θ, collarEval (collarFOpp m L) B L θ (s_fn θ) =
      collarEval (collarFSame m L) B L θ (s_fn θ) := fun θ ↦
    (div_eq_one_iff_eq (ne_of_gt (collar_same_pos hm B L θ (s_fn θ)))).mp (sub_eq_zero.mp (hs_zero θ))
  have harea_neg := collar_signed_area_neg hm B hL s_fn s_fn'
    (fun θ ↦ (hs_mem θ).1) hs_per hs_cont hs_deriv hs'_cont
  refine ⟨{
    T := 2 * Real.pi
    hT := by linarith [Real.pi_pos]
    γ := γ
    γ' := γ'
    hper := fun θ ↦ by simp only [γ, collarPsi, ha₀_per, hb₀_per, hna_per, hnb_per, hs_per]
    hderiv := fun θ ↦ by
      have hαd : HasDerivAt (fun t ↦ collarA₀ B t + s_fn t * collarNa B t) (α' θ) θ :=
        (collarA₀_deriv B θ).add ((hs_deriv θ).mul (collarNa_deriv B θ))
      have hβd : HasDerivAt (fun t ↦ collarB₀ B t + s_fn t * collarNb B t) (β' θ) θ :=
        (collarB₀_deriv B θ).add ((hs_deriv θ).mul (collarNb_deriv B θ))
      have h1d : HasDerivAt
          (fun t ↦ L * (2 * (collarA₀ B t + s_fn t * collarNa B t) + (collarB₀ B t + s_fn t * collarNb B t)))
          (L * (2 * α' θ + β' θ)) θ :=
        ((hαd.const_mul 2).add hβd).const_mul L
      have hx : HasDerivAt (fun t ↦ (γ t).1) ((γ θ).1 * (L * (2 * α' θ + β' θ))) θ :=
        (h1d.exp.const_mul (1 : ℝ)).congr_deriv (by dsimp only [γ, collarPsi, hexLogMap]; ring)
      have h2d : HasDerivAt
          (fun t ↦ L * ((collarA₀ B t + s_fn t * collarNa B t) + 2 * (collarB₀ B t + s_fn t * collarNb B t)))
          (L * (α' θ + 2 * β' θ)) θ :=
        (hαd.add (hβd.const_mul 2)).const_mul L
      have hy : HasDerivAt (fun t ↦ (γ t).2) ((γ θ).2 * (L * (α' θ + 2 * β' θ))) θ :=
        (h2d.exp.const_mul (1 : ℝ)).congr_deriv (by dsimp only [γ, collarPsi, hexLogMap]; ring)
      exact hx.prodMk hy
    hcont' := by
      have hα'_c : Continuous α' := ha₀'_c.add ((hs'_cont.mul hna_c).add (hs_cont.mul hna'_c))
      have hβ'_c : Continuous β' := hb₀'_c.add ((hs'_cont.mul hnb_c).add (hs_cont.mul hnb'_c))
      have hγ_c : Continuous γ := hΨ_cont.comp (continuous_id.prodMk hs_cont)
      exact ((continuous_fst.comp hγ_c).mul
        (continuous_const.mul ((continuous_const.mul hα'_c).add hβ'_c))).prodMk
        ((continuous_snd.comp hγ_c).mul
          (continuous_const.mul (hα'_c.add (continuous_const.mul hβ'_c))))
    hγ'_ne := fun θ h0 ↦ by
      have h1 := congr_arg Prod.fst h0
      have h2 := congr_arg Prod.snd h0
      dsimp only [γ'] at h1 h2
      have hx_ne : (γ θ).1 ≠ 0 := ne_of_gt (by dsimp only [γ, collarPsi, hexLogMap]; positivity)
      have hy_ne : (γ θ).2 ≠ 0 := ne_of_gt (by dsimp only [γ, collarPsi, hexLogMap]; positivity)
      have hA : 2 * α' θ + β' θ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx_ne)).resolve_left (ne_of_gt hL)
      have hB : α' θ + 2 * β' θ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hy_ne)).resolve_left (ne_of_gt hL)
      have hα'0 : α' θ = 0 := by linarith
      have hβ'0 : β' θ = 0 := by linarith
      have hdet : collarNa B θ * β' θ - collarNb B θ * α' θ =
          (collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ) +
          s_fn θ * (collarNa B θ * collarNb' B θ - collarNb B θ * collarNa' B θ) := by
        dsimp only [α', β']; ring
      rw [hα'0, hβ'0, mul_zero, mul_zero, sub_zero] at hdet
      have hpos1 := collar_det_base_pos hm B θ
      have hnn2 := collar_det_deriv_nonneg hm B θ
      have hspos := (hs_mem θ).1
      linarith [mul_nonneg hspos.le hnn2]
    hinj := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
      have hEq' : (fun p : ℝ × ℝ ↦ hexLogMap 1 1 L p.1 p.2)
            (collarA₀ B t₁ + s_fn t₁ * collarNa B t₁, collarB₀ B t₁ + s_fn t₁ * collarNb B t₁) =
          (fun p : ℝ × ℝ ↦ hexLogMap 1 1 L p.1 p.2)
            (collarA₀ B t₂ + s_fn t₂ * collarNa B t₂, collarB₀ B t₂ + s_fn t₂ * collarNb B t₂) := hEq
      have hinj_log := hexLogMap_injective (by norm_num) (by norm_num) hL hEq'
      exact (collar_map_injective hm B (hs_mem t₁).1 (hs_mem t₂).1 ht₁ ht₂ hinj_log).1
    hon := fun θ ↦ by
      have hab := hAB_eq θ
      change MvPolynomial.eval ![(γ θ).1, (γ θ).2] (collarFOpp m L) =
        MvPolynomial.eval ![(γ θ).1, (γ θ).2] (collarFSame m L) at hab
      rw [hf_eq, map_sub, hab, sub_self]
    hgrad := fun θ ↦ by
      by_contra h; push Not at h
      have hdp := collar_deriv_pos hm heven B hL hL_20 θ (s_fn θ)
        ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩
      have hab := hAB_eq θ
      have h0eq : MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 0 (collarFOpp m L)) =
          MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 0 (collarFSame m L)) := by
        have h' := h.1; rw [hf_eq, map_sub, map_sub] at h'
        exact sub_eq_zero.mp h'
      have h1eq : MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 1 (collarFOpp m L)) =
          MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 1 (collarFSame m L)) := by
        have h' := h.2; rw [hf_eq, map_sub, map_sub] at h'
        exact sub_eq_zero.mp h'
      dsimp only [γ, collarEval, collarDs] at h0eq h1eq hab hdp
      rw [h0eq, h1eq, hab] at hdp; linarith
    harea := ne_of_lt harea_neg
    W := W
    hW_open := hW_open
    hγW := fun p hp ↦ by
      rcases hp with ⟨θ, rfl⟩
      refine ⟨by dsimp only [γ, collarPsi, hexLogMap]; positivity,
        by dsimp only [γ, collarPsi, hexLogMap]; positivity, ?_⟩
      dsimp only [γ, collarPsi]
      rw [hexLogInv_hexLogMap (by norm_num) (by norm_num) hL]
      exact phiTri_collar_gt hm B θ (s_fn θ) (hs_mem θ).1
    hW_isol := fun p hp hf0 ↦ by
      set α := (hexLogInv L p.1 p.2).1
      set β := (hexLogInv L p.1 p.2).2
      have hp_eq : p = hexLogMap 1 1 L α β :=
        (hexLogMap_hexLogInv (Or.inl rfl) (Or.inl rfl) hL (by linarith [hp.1]) (by linarith [hp.2.1])).symm
      obtain ⟨s, hs_pos, θ, hα_eq, hβ_eq⟩ := collar_map_surjective hm B α β hp.2.2
      have hAB : collarEval (collarFOpp m L) B L θ s = collarEval (collarFSame m L) B L θ s := by
        have h0 := hf0; rw [hf_eq, map_sub] at h0
        dsimp only [collarEval, collarPsi]; rw [← hα_eq, ← hβ_eq, ← hp_eq]
        exact sub_eq_zero.mp h0
      have hs_lt : s < 27 / 20 := by
        by_contra hge; push Not at hge
        linarith [collar_pos_ge hm heven B hL hL_20 θ s hge]
      have hφ0 : collarPhi B L θ s = 0 := by
        unfold collarPhi
        rw [hAB, div_self (ne_of_gt (collar_same_pos hm B L θ s)), sub_self]
      have hseq : s = s_fn θ := hs_uniq θ s ⟨le_of_lt hs_pos, le_of_lt hs_lt⟩ hφ0
      exact ⟨θ, by simp only [γ, collarPsi, ← hseq, ← hα_eq, ← hβ_eq, hp_eq]⟩
  }, rfl⟩

/-- **Main Outer-Oval Theorem**: for every even `m ≥ 4` and `L ≥ 200 * (1000 * (m + 1)^3 + 1)`,
`evenViroPoly m L` carries a `SmoothOval` in the first quadrant `(0, ∞)²` isolated by
`W = {q ∈ (0, ∞)² | outerTarget < phiTri m (hexLogInv L q.1 q.2)}`. -/
theorem evenViroPoly_outer_oval {m : ℕ} (hm : 4 ≤ m) (heven : Even m) {L : ℝ}
    (hL_ge : 200 * (1000 * ((m : ℝ) + 1) ^ 3 + 1) ≤ L) :
    ∃ O : SmoothOval (evenViroPoly m L),
      O.W = {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧
        outerTarget < phiTri m (hexLogInv L q.1 q.2).1 (hexLogInv L q.1 q.2).2} :=
  evenViroPoly_outer_oval_of_base hm heven (buildOuterCollarBase hm) hL_ge

end LogarithmicRigidity
