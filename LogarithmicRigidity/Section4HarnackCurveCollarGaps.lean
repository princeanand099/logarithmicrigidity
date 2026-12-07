/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveCollarBase

/-!
# Section 4: Even-Degree Outer Collar Uniform Analytic Gaps

Continuation of `Section4HarnackCurveCollarBase`: proves the `S₃`-symmetric outer-collar
uniform analytic gaps (`outer_collar_gaps`).
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 4. `S₃`-Symmetric Outer-Collar Uniform Analytic Gaps -/

/-- Modified energy `E(q, a, b) = hexQ(q.1 - a, q.2 - b) + evenBdyBump m q.1 q.2`. -/
noncomputable def evenEnergy (m : ℕ) (q : ℕ × ℕ) (a b : ℝ) : ℝ :=
  hexQ ((q.1 : ℝ) - a) ((q.2 : ℝ) - b) + evenBdyBump m q.1 q.2

private lemma hexQ_split (x y : ℝ) :
    hexQ x y = (3 / 4 : ℝ) * x ^ 2 + (y + x / 2) ^ 2 := by
  unfold hexQ; ring

private lemma mem_even0 {m : ℕ} (k : ℕ) (hk : 2 * k ≤ m) :
    (0, 2 * k) ∈ evenSupport m ∧ evenViroSign 0 (2 * k) = 1 := by
  refine ⟨mem_evenSupport.mpr ⟨by omega, fun _ ↦ even_two_mul k, fun _ ↦ ⟨0, rfl⟩,
    fun _ ↦ ⟨0, rfl⟩⟩, ?_⟩
  unfold evenViroSign; rw [ite_eq_left ⟨⟨0, rfl⟩, even_two_mul k⟩]

private lemma evenEnergy_zero_even (m k : ℕ) (a b : ℝ) :
    evenEnergy m (0, 2 * k) a b =
      (3 / 4 : ℝ) * a ^ 2 + (((2 * k : ℕ) : ℝ) - (b + a / 2)) ^ 2 + 1 / 4 := by
  unfold evenEnergy evenBdyBump
  rw [ite_eq_left (Or.inl rfl), hexQ_split]; push_cast; ring

/-- Outer-collar gap bundle at base point `(a₀, b₀)` with third coordinate `c₀ = m - a₀ - b₀`. -/
private def OuterGapsAt (m : ℕ) (a₀ b₀ : ℝ) : Prop :=
  let c₀ := (m : ℝ) - a₀ - b₀
  let pa := Real.exp (-8 * a₀) / outerTarget
  let pb := Real.exp (-8 * b₀) / outerTarget
  let pc := Real.exp (-8 * c₀) / outerTarget
  let D := pa ^ 2 + pb ^ 2 + pc ^ 2
  let na := (1 - 3 * pa) / (3 * D)
  let nb := (1 - 3 * pb) / (3 * D)
  (∃ qs ∈ evenSupport m, evenViroSign qs.1 qs.2 = -1 ∧
    ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
      evenEnergy m qs a₀ b₀ + 3 / 40 ≤ evenEnergy m q a₀ b₀) ∧
  (∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
    pa * (qo.1 : ℝ) + pb * (qo.2 : ℝ) + pc * ((m : ℝ) - qo.1 - qo.2) ≤ 9 / 10 ∧
    ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = -1 →
      evenEnergy m qo (a₀ + (27 / 20) * na) (b₀ + (27 / 20) * nb) + 1 / 5 ≤
        evenEnergy m q (a₀ + (27 / 20) * na) (b₀ + (27 / 20) * nb)) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) (27 / 20),
    ∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
      ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
        9 / 10 < pa * (q.1 : ℝ) + pb * (q.2 : ℝ) + pc * ((m : ℝ) - q.1 - q.2) →
        evenEnergy m qo (a₀ + s * na) (b₀ + s * nb) + 1 / 20 ≤
          evenEnergy m q (a₀ + s * na) (b₀ + s * nb))

/-- Bundled scalar bounds for ordered barycentric coordinates `a₀ ≤ b₀ ≤ c₀` on the barrier curve. -/
private structure OrderedCollarBounds (m : ℕ) (a₀ b₀ c₀ : ℝ) : Prop where
  hmR : (4 : ℝ) ≤ (m : ℝ)
  hpa_pos : 0 < Real.exp (-8 * a₀) / outerTarget
  hpb_pos : 0 < Real.exp (-8 * b₀) / outerTarget
  hpc_pos : 0 < Real.exp (-8 * c₀) / outerTarget
  hpsum : Real.exp (-8 * a₀) / outerTarget + Real.exp (-8 * b₀) / outerTarget +
      Real.exp (-8 * c₀) / outerTarget = 1
  hpa_ge_pb : Real.exp (-8 * b₀) / outerTarget ≤ Real.exp (-8 * a₀) / outerTarget
  hpb_ge_pc : Real.exp (-8 * c₀) / outerTarget ≤ Real.exp (-8 * b₀) / outerTarget
  ha0_gt : (11 / 20 : ℝ) < a₀
  ha0_lt_64 : a₀ < 16 / 25
  hpc_lt : Real.exp (-8 * c₀) / outerTarget < 1 / 1000
  hpc_m_lt : (Real.exp (-8 * c₀) / outerTarget) * (m : ℝ) < 1 / 100
  hpa_ge_half : (499 / 1000 : ℝ) < Real.exp (-8 * a₀) / outerTarget
  hpb_le_half : Real.exp (-8 * b₀) / outerTarget < 501 / 1000
  hpa_le1 : Real.exp (-8 * a₀) / outerTarget ≤ 1
  hD_ge : (49 / 100 : ℝ) <
      (Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
      (Real.exp (-8 * c₀) / outerTarget) ^ 2
  hD_le : (Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
      (Real.exp (-8 * c₀) / outerTarget) ^ 2 ≤ 1
  hna_le : (1 - 3 * (Real.exp (-8 * a₀) / outerTarget)) /
      (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
        (Real.exp (-8 * c₀) / outerTarget) ^ 2)) ≤ -(3 / 10 : ℝ)
  hna_ge : -(4 / 5 : ℝ) < (1 - 3 * (Real.exp (-8 * a₀) / outerTarget)) /
      (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
        (Real.exp (-8 * c₀) / outerTarget) ^ 2))

private lemma orderedCollarBounds_mk {m : ℕ} (hm : 4 ≤ m)
    {a₀ b₀ c₀ : ℝ} (hc₀ : c₀ = (m : ℝ) - a₀ - b₀)
    (hord1 : a₀ ≤ b₀) (hord2 : b₀ ≤ c₀)
    (hphi : Real.exp (-8 * a₀) + Real.exp (-8 * b₀) + Real.exp (-8 * c₀) = outerTarget) :
    OrderedCollarBounds m a₀ b₀ c₀ := by
  set pa := Real.exp (-8 * a₀) / outerTarget
  set pb := Real.exp (-8 * b₀) / outerTarget
  set pc := Real.exp (-8 * c₀) / outerTarget
  set D := pa ^ 2 + pb ^ 2 + pc ^ 2
  set na := (1 - 3 * pa) / (3 * D)
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hTpos : 0 < outerTarget := outerTarget_pos
  have hpa_pos : 0 < pa := div_pos (Real.exp_pos _) hTpos
  have hpb_pos : 0 < pb := div_pos (Real.exp_pos _) hTpos
  have hpc_pos : 0 < pc := div_pos (Real.exp_pos _) hTpos
  have hpsum : pa + pb + pc = 1 := by
    dsimp only [pa, pb, pc]; rw [← add_div, ← add_div, hphi, div_self (ne_of_gt hTpos)]
  have hpa_ge_pb : pb ≤ pa := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hTpos.le
  have hpb_ge_pc : pc ≤ pb := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hTpos.le
  have ha0_gt : (11 / 20 : ℝ) < a₀ := by
    have hlt : Real.exp (-8 * a₀) < Real.exp (-22 / 5) := by
      unfold outerTarget at hphi; linarith [Real.exp_pos (-8 * b₀), Real.exp_pos (-8 * c₀)]
    linarith [Real.exp_lt_exp.mp hlt]
  have ha0_le_710 : a₀ < 7 / 10 := by
    have hge : Real.exp (-22 / 5) ≤ 3 * Real.exp (-8 * a₀) := by
      have h1 : Real.exp (-8 * b₀) ≤ Real.exp (-8 * a₀) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-8 * c₀) ≤ Real.exp (-8 * a₀) := Real.exp_le_exp.mpr (by linarith)
      unfold outerTarget at hphi; linarith
    have h3 : (3 : ℝ) < Real.exp (6 / 5) := by
      have hpow := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 6 / 5) 8 (by norm_num)
      have hnum : (3 : ℝ) < (1 + (6 / 5 : ℝ) / (8 : ℕ)) ^ 8 := by norm_num
      linarith
    have hlt : Real.exp (-8 * (7 / 10)) < Real.exp (-8 * a₀) := by
      have hsp : Real.exp (-22 / 5) = Real.exp (6 / 5) * Real.exp (-8 * (7 / 10)) := by
        rw [← Real.exp_add]; congr 1; norm_num
      nlinarith only [hge, h3, hsp, Real.exp_pos (-8 * (7 / 10))]
    linarith [Real.exp_lt_exp.mp hlt]
  have hc0_gt : ((m : ℝ) - 7 / 10) / 2 < c₀ := by linarith
  have hc0_gt_165 : (165 / 100 : ℝ) < c₀ := by linarith
  have hpc_lt : pc < 1 / 1000 := by
    dsimp only [pc]; unfold outerTarget
    rw [div_lt_iff₀ (Real.exp_pos _)]
    have h1 : Real.exp (-8 * c₀) < Real.exp (-8 * (165 / 100)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-22 / 5) = Real.exp (88 / 10) * Real.exp (-8 * (165 / 100)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [h2]; nlinarith only [h1, exp_88_10_gt, Real.exp_pos (-8 * (165 / 100))]
  have hpc_m_lt : pc * (m : ℝ) < 1 / 100 := by
    dsimp only [pc]; unfold outerTarget
    have h1 : Real.exp (-8 * c₀) / Real.exp (-22 / 5) = Real.exp (-8 * (c₀ - 11 / 20)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h1]
    have h2 : 8 * (c₀ - 11 / 20) > 88 / 10 + 4 * ((m : ℝ) - 4) := by linarith
    have h3 : Real.exp (8 * (c₀ - 11 / 20)) > 1000 * (1 + 4 * ((m : ℝ) - 4)) := by
      have ha : Real.exp (88 / 10 + 4 * ((m : ℝ) - 4)) < Real.exp (8 * (c₀ - 11 / 20)) :=
        Real.exp_lt_exp.mpr h2
      rw [Real.exp_add] at ha
      have hb : 1 + 4 * ((m : ℝ) - 4) ≤ Real.exp (4 * ((m : ℝ) - 4)) := by
        linarith [Real.add_one_le_exp (4 * ((m : ℝ) - 4))]
      have hpos : 0 < 1 + 4 * ((m : ℝ) - 4) := by linarith
      nlinarith only [ha, hb, hpos, exp_88_10_gt]
    have h4 : 100 * (m : ℝ) < Real.exp (8 * (c₀ - 11 / 20)) := by linarith
    have h5 : Real.exp (-8 * (c₀ - 11 / 20)) = (Real.exp (8 * (c₀ - 11 / 20)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h5, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]; linarith
  have ha0_lt_64 : a₀ < 16 / 25 := by
    have h2pa : (999 / 1000 : ℝ) < 2 * pa := by linarith
    have hlt : Real.exp (-8 * (16 / 25)) < Real.exp (-8 * a₀) := by
      have h1 : Real.exp (-22 / 5) = Real.exp (72 / 100) * Real.exp (-8 * (16 / 25)) := by
        rw [← Real.exp_add]; congr 1; norm_num
      have h2 : (999 / 2000 : ℝ) * Real.exp (-22 / 5) < Real.exp (-8 * a₀) := by
        dsimp only [pa] at h2pa; unfold outerTarget at h2pa
        have hmul := mul_lt_mul_of_pos_right h2pa (Real.exp_pos (-22 / 5))
        have hne : Real.exp (-22 / 5) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hcancel : 2 * (Real.exp (-8 * a₀) / Real.exp (-22 / 5)) * Real.exp (-22 / 5) =
            2 * Real.exp (-8 * a₀) := by rw [mul_assoc, div_mul_cancel₀ _ hne]
        rw [hcancel] at hmul; linarith
      rw [h1] at h2
      nlinarith only [h2, exp_72_100_gt, Real.exp_pos (-8 * (16 / 25))]
    linarith [Real.exp_lt_exp.mp hlt]
  have hpa_ge_half : (499 / 1000 : ℝ) < pa := by linarith
  have hpb_le_half : pb < 501 / 1000 := by linarith
  have hpa_le1 : pa ≤ 1 := by linarith only [hpsum, hpb_pos, hpc_pos]
  have hD_ge : (49 / 100 : ℝ) < D := by
    dsimp only [D]; nlinarith only [sq_nonneg (pa - pb), hpsum, hpc_lt, hpc_pos, hpa_ge_half, hpb_pos]
  have hD_le : D ≤ 1 := by
    dsimp only [D]; nlinarith only [hpsum, hpa_pos, hpb_pos, hpc_pos]
  have hD_ub : D ≤ pa ^ 2 + (1 - pa) ^ 2 := by
    dsimp only [D]; nlinarith only [hpsum, hpb_pos, hpc_pos]
  have hna_le : na ≤ -(3 / 10 : ℝ) := by
    dsimp only [na]; rw [div_le_iff₀ (by linarith only [hD_ge])]
    nlinarith only [hD_ub, hpa_ge_half, hpa_le1]
  have hna_ge : -(4 / 5 : ℝ) < na := by
    dsimp only [na, D]; rw [lt_div_iff₀ (by linarith only [hD_ge])]
    nlinarith only [sq_nonneg (pa - 5 / 8), sq_nonneg pb, sq_nonneg pc]
  exact ⟨hmR, hpa_pos, hpb_pos, hpc_pos, hpsum, hpa_ge_pb, hpb_ge_pc, ha0_gt, ha0_lt_64,
    hpc_lt, hpc_m_lt, hpa_ge_half, hpb_le_half, hpa_le1, hD_ge, hD_le, hna_le, hna_ge⟩

/-- Part 1 of `outer_gaps_ordered`: `in_gap ≥ 3/40` at `s = 0`. -/
private lemma outer_gaps_ordered_part1 {m : ℕ} (hm : 4 ≤ m)
    {a₀ b₀ c₀ : ℝ} (hc₀ : c₀ = (m : ℝ) - a₀ - b₀) (hord1 : a₀ ≤ b₀) (hord2 : b₀ ≤ c₀)
    (hB : OrderedCollarBounds m a₀ b₀ c₀) :
    ∃ qs ∈ evenSupport m, evenViroSign qs.1 qs.2 = -1 ∧
      ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
        evenEnergy m qs a₀ b₀ + 3 / 40 ≤ evenEnergy m q a₀ b₀ := by
  have ha0_gt := hB.ha0_gt
  have ha0_lt_64 := hB.ha0_lt_64
  have hmR := hB.hmR
  have hb0_le_m2 : b₀ - (1 - a₀) / 2 ≤ ((m - 2 : ℕ) : ℝ) := by
    have : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [this]; linarith
  by_cases hmid : (1 / 2 : ℝ) ≤ b₀ - (1 - a₀) / 2
  · obtain ⟨j₁, hj₁_ge, hj₁_le, hj₁_dist⟩ := exists_nat_abs_sub_le_half hmid hb0_le_m2
    have hqs_mem : (1, j₁) ∈ evenSupport m :=
      hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨le_rfl, hj₁_ge, by omega⟩)
    have hqs_sign : evenViroSign 1 j₁ = -1 := by
      unfold evenViroSign; rw [ite_eq_right]; rintro ⟨h, _⟩; exact Nat.not_even_one h
    refine ⟨(1, j₁), hqs_mem, hqs_sign, fun q hq hq1 ↦ ?_⟩
    have hqs_E : evenEnergy m (1, j₁) a₀ b₀ ≤ (3 / 4 : ℝ) * (1 - a₀) ^ 2 + 1 / 4 := by
      unfold evenEnergy
      rw [evenBdyBump_interior le_rfl hj₁_ge (by omega), add_zero, hexQ_split]
      have hsq : ((j₁ : ℝ) - b₀ + (1 - a₀) / 2) ^ 2 ≤ 1 / 4 := by
        have h1 : (j₁ : ℝ) - b₀ + (1 - a₀) / 2 = (j₁ : ℝ) - (b₀ - (1 - a₀) / 2) := by ring
        rw [h1, ← sq_abs]; nlinarith only [hj₁_dist, abs_nonneg ((j₁ : ℝ) - (b₀ - (1 - a₀) / 2))]
      push_cast; linarith
    have hq_even : Even q.1 ∧ Even q.2 := by
      unfold evenViroSign at hq1; split_ifs at hq1 with h
      · exact h
      · norm_num at hq1
    by_cases hq0 : q.1 = 0
    · have hq_E : (3 / 4 : ℝ) * a₀ ^ 2 + 1 / 4 ≤ evenEnergy m q a₀ b₀ := by
        unfold evenEnergy evenBdyBump
        rw [ite_eq_left (Or.inl hq0), hexQ_split, hq0]
        push_cast; nlinarith only [sq_nonneg ((q.2 : ℝ) - b₀ + (0 - a₀) / 2)]
      nlinarith only [hqs_E, hq_E, ha0_gt]
    · have hq_ge2 : (2 : ℝ) ≤ (q.1 : ℝ) := by
        rcases hq_even.1 with ⟨t, ht⟩
        exact_mod_cast (show 2 ≤ q.1 by omega)
      have hq_E : (3 / 4 : ℝ) * (2 - a₀) ^ 2 ≤ evenEnergy m q a₀ b₀ := by
        unfold evenEnergy; rw [hexQ_split]
        nlinarith only [hq_ge2, ha0_lt_64, evenBdyBump_nonneg m q.1 q.2,
          sq_nonneg ((q.2 : ℝ) - b₀ + ((q.1 : ℝ) - a₀) / 2)]
      nlinarith only [hqs_E, hq_E, ha0_lt_64]
  · push Not at hmid
    have hqs_mem : (1, 1) ∈ evenSupport m :=
      hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨le_rfl, le_rfl, by omega⟩)
    have hqs_sign : evenViroSign 1 1 = -1 := by
      unfold evenViroSign; rw [ite_eq_right]; rintro ⟨h, _⟩; exact Nat.not_even_one h
    refine ⟨(1, 1), hqs_mem, hqs_sign, fun q hq hq1 ↦ ?_⟩
    have hqs_E : evenEnergy m (1, 1) a₀ b₀ = hexQ (1 - a₀) (1 - b₀) := by
      unfold evenEnergy; rw [evenBdyBump_interior le_rfl le_rfl (by omega), add_zero]; push_cast; rfl
    have hq_even : Even q.1 ∧ Even q.2 := by
      unfold evenViroSign at hq1; split_ifs at hq1 with h
      · exact h
      · norm_num at hq1
    by_cases hq0 : q.1 = 0
    · by_cases hqj0 : q.2 = 0
      · have hq_E : evenEnergy m q a₀ b₀ = hexQ a₀ b₀ + 1 / 4 := by
          unfold evenEnergy evenBdyBump; rw [ite_eq_left (Or.inl hq0), hq0, hqj0]
          push_cast; unfold hexQ; ring
        rw [hqs_E, hq_E]; unfold hexQ; nlinarith only [ha0_gt, hord1]
      · have hqj2 : (2 : ℝ) ≤ (q.2 : ℝ) := by
          rcases hq_even.2 with ⟨t, ht⟩
          exact_mod_cast (show 2 ≤ q.2 by omega)
        have hq_E : (3 / 4 : ℝ) * a₀ ^ 2 + 1 + 1 / 4 ≤ evenEnergy m q a₀ b₀ := by
          unfold evenEnergy evenBdyBump; rw [ite_eq_left (Or.inl hq0), hexQ_split, hq0]
          push_cast; nlinarith only [hqj2, ha0_gt, hord1, hmid]
        have hqs_ub : hexQ (1 - a₀) (1 - b₀) ≤ 61 / 100 := by
          unfold hexQ; nlinarith only [ha0_gt, ha0_lt_64, hord1, hmid]
        rw [hqs_E]; nlinarith only [hq_E, hqs_ub, ha0_gt]
    · have hq_ge2 : (2 : ℝ) ≤ (q.1 : ℝ) := by
        rcases hq_even.1 with ⟨t, ht⟩
        exact_mod_cast (show 2 ≤ q.1 by omega)
      have hq_E : (3 / 4 : ℝ) * (2 - a₀) ^ 2 ≤ evenEnergy m q a₀ b₀ := by
        unfold evenEnergy; rw [hexQ_split]
        nlinarith only [hq_ge2, ha0_lt_64, evenBdyBump_nonneg m q.1 q.2,
          sq_nonneg ((q.2 : ℝ) - b₀ + ((q.1 : ℝ) - a₀) / 2)]
      have hqs_ub : hexQ (1 - a₀) (1 - b₀) ≤ 61 / 100 := by
        unfold hexQ; nlinarith only [ha0_gt, ha0_lt_64, hord1, hmid]
      rw [hqs_E]; nlinarith only [hq_E, hqs_ub, ha0_lt_64]

/-- Part 2 of `outer_gaps_ordered`: `out_gap ≥ 1/5` at `s = 27/20`. -/
private lemma outer_gaps_ordered_part2 {m : ℕ} (_hm : 4 ≤ m) (heven : Even m)
    {a₀ b₀ c₀ : ℝ} (hc₀ : c₀ = (m : ℝ) - a₀ - b₀) (hord1 : a₀ ≤ b₀) (hord2 : b₀ ≤ c₀)
    (hB : OrderedCollarBounds m a₀ b₀ c₀) :
    let pa := Real.exp (-8 * a₀) / outerTarget
    let pb := Real.exp (-8 * b₀) / outerTarget
    let pc := Real.exp (-8 * c₀) / outerTarget
    let D := pa ^ 2 + pb ^ 2 + pc ^ 2
    let na := (1 - 3 * pa) / (3 * D)
    let nb := (1 - 3 * pb) / (3 * D)
    ∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
      pa * (qo.1 : ℝ) + pb * (qo.2 : ℝ) + pc * ((m : ℝ) - qo.1 - qo.2) ≤ 9 / 10 ∧
      ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = -1 →
        evenEnergy m qo (a₀ + (27 / 20) * na) (b₀ + (27 / 20) * nb) + 1 / 5 ≤
          evenEnergy m q (a₀ + (27 / 20) * na) (b₀ + (27 / 20) * nb) := by
  intro pa pb pc D na nb
  have hmR := hB.hmR
  have hpa_pos : 0 < pa := hB.hpa_pos
  have hpb_pos : 0 < pb := hB.hpb_pos
  have hpc_pos : 0 < pc := hB.hpc_pos
  have hpsum : pa + pb + pc = 1 := hB.hpsum
  have hpa_ge_pb : pb ≤ pa := hB.hpa_ge_pb
  have ha0_gt := hB.ha0_gt
  have ha0_lt_64 := hB.ha0_lt_64
  have hpc_lt : pc < 1 / 1000 := hB.hpc_lt
  have hpc_m_lt : pc * (m : ℝ) < 1 / 100 := hB.hpc_m_lt
  have hpa_ge_half : (499 / 1000 : ℝ) < pa := hB.hpa_ge_half
  have hpa_le1 : pa ≤ 1 := hB.hpa_le1
  have hD_ge : (49 / 100 : ℝ) < D := hB.hD_ge
  have hna_le : na ≤ -(3 / 10 : ℝ) := hB.hna_le
  have hna_ge : -(4 / 5 : ℝ) < na := hB.hna_ge
  set a₁ := a₀ + (27 / 20) * na
  set b₁ := b₀ + (27 / 20) * nb
  by_cases hpa34 : (3 / 4 : ℝ) ≤ pa
  · have ha0_ub : a₀ < 592 / 1000 := by
      have hlt : Real.exp (-8 * (592 / 1000)) < Real.exp (-8 * a₀) := by
        have h1 : Real.exp (-22 / 5) = Real.exp (336 / 1000) * Real.exp (-8 * (592 / 1000)) := by
          rw [← Real.exp_add]; congr 1; norm_num
        have h2 : (3 / 4 : ℝ) * Real.exp (-22 / 5) ≤ Real.exp (-8 * a₀) := by
          dsimp only [pa] at hpa34; unfold outerTarget at hpa34
          rwa [le_div_iff₀ (Real.exp_pos _)] at hpa34
        have h3 : (4 / 3 : ℝ) < Real.exp (336 / 1000) := by
          linarith [Real.add_one_lt_exp (by norm_num : (336 / 1000 : ℝ) ≠ 0)]
        rw [h1] at h2; nlinarith only [h2, h3, Real.exp_pos (-8 * (592 / 1000))]
      linarith [Real.exp_lt_exp.mp hlt]
    have hna_le23 : na ≤ -(2 / 3 : ℝ) := by
      dsimp only [na, D]
      rw [div_le_iff₀ (by linarith only [hD_ge])]
      have hpbpc : pb ^ 2 + pc ^ 2 ≤ (1 - pa) ^ 2 := by nlinarith only [hpsum, hpb_pos, hpc_pos]
      nlinarith only [hpbpc, hpa34, hpa_le1]
    have ha1_lt : a₁ < -(308 / 1000 : ℝ) := by dsimp only [a₁]; linarith
    have ha1_gt : -(53 / 100 : ℝ) < a₁ := by dsimp only [a₁]; linarith
    have hnb_nn : 0 ≤ nb := by
      dsimp only [nb]; exact div_nonneg (by linarith) (by linarith)
    have hD916 : (9 / 16 : ℝ) ≤ D := by
      dsimp only [D]; nlinarith only [hpa34, sq_nonneg pb, sq_nonneg pc]
    have hnb_ub : nb ≤ 16 / 27 := by
      dsimp only [nb]; rw [div_le_iff₀ (by linarith only [hD916])]; linarith only [hD916, hpb_pos]
    have hb1_ge : (11 / 20 : ℝ) < b₁ := by dsimp only [b₁]; linarith
    have hb1_le : b₁ ≤ (m : ℝ) / 2 + 81 / 100 := by dsimp only [b₁]; linarith
    have hu_lo : (0 : ℝ) ≤ b₁ + a₁ / 2 := by linarith
    have hu_hi : b₁ + a₁ / 2 ≤ (m : ℝ) := by linarith
    obtain ⟨k, hk_le, hk_dist⟩ := exists_even_nat_abs_sub_le_one heven hu_lo hu_hi
    have hdot : pa * ((0 : ℕ) : ℝ) + pb * ((2 * k : ℕ) : ℝ) +
        pc * ((m : ℝ) - (0 : ℕ) - (2 * k : ℕ)) ≤ 9 / 10 := by
      have hk_ub : ((2 * k : ℕ) : ℝ) ≤ b₁ + a₁ / 2 + 1 := by linarith [(abs_le.mp hk_dist).2]
      have hpb_k : pb * ((2 * k : ℕ) : ℝ) < 8 / 10 := by
        by_cases hb0_small : b₀ ≤ 17 / 20
        · have hk_le3 : ((2 * k : ℕ) : ℝ) ≤ 25 / 10 := by
            dsimp only [b₁] at hk_ub; linarith only [hk_ub, hb0_small, hnb_ub, ha1_lt]
          nlinarith only [hpa34, hpsum, hpc_pos, hk_le3]
        · push Not at hb0_small
          have hpb_exp : pb = Real.exp (-8 * (b₀ - 11 / 20)) := by
            dsimp only [pb]; unfold outerTarget; rw [← Real.exp_sub]; congr 1; ring
          have h1 : 11 * (1 + 8 * (b₀ - 17 / 20)) < Real.exp (8 * (b₀ - 11 / 20)) := by
            have hsp : Real.exp (8 * (b₀ - 11 / 20)) =
                Real.exp (24 / 10) * Real.exp (8 * (b₀ - 17 / 20)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hsp]
            have h2 := Real.add_one_le_exp (8 * (b₀ - 17 / 20))
            nlinarith only [h2, exp_24_10_gt, hb0_small]
          have hk_le_b0 : ((2 * k : ℕ) : ℝ) ≤ b₀ + 2 := by
            dsimp only [b₁] at hk_ub; linarith only [hk_ub, hnb_ub, ha1_lt]
          have hinv : pb = (Real.exp (8 * (b₀ - 11 / 20)))⁻¹ := by
            rw [hpb_exp, ← Real.exp_neg]; congr 1; ring
          rw [hinv, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]
          linarith
      have hpc_term : pc * ((m : ℝ) - (0 : ℕ) - (2 * k : ℕ)) ≤ pc * (m : ℝ) := by
        have hle' : (m : ℝ) - (0 : ℕ) - (2 * k : ℕ) ≤ (m : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
        nlinarith only [hle', hpc_pos]
      simp only [Nat.cast_zero, mul_zero, zero_add] at hpc_term ⊢
      linarith
    refine ⟨(0, 2 * k), (mem_even0 k hk_le).1, (mem_even0 k hk_le).2, hdot, fun q hq hqneg ↦ ?_⟩
    have hint := evenSupport_interior_of_sign_neg heven hq hqneg
    rw [evenEnergy_zero_even m k a₁ b₁]
    by_cases hi1 : q.1 = 1
    · have hqE : evenEnergy m q a₁ b₁ =
          (3 / 4 : ℝ) * (1 - a₁) ^ 2 + ((q.2 : ℝ) - (b₁ + a₁ / 2) + 1 / 2) ^ 2 := by
        unfold evenEnergy
        rw [evenBdyBump_interior hint.1 hint.2.1 hint.2.2, add_zero, hexQ_split, hi1]
        push_cast; ring
      rw [hqE]
      have hsq := sq_sub_even_ge_neg_three_quarters (b₁ + a₁ / 2) k q.2 hk_dist
      nlinarith only [hsq, ha1_lt]
    · have hi2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (show 2 ≤ q.1 by omega)
      have hqE : (3 / 4 : ℝ) * (2 - a₁) ^ 2 ≤ evenEnergy m q a₁ b₁ := by
        unfold evenEnergy; rw [hexQ_split]
        nlinarith only [hi2, ha1_lt, evenBdyBump_nonneg m q.1 q.2,
          sq_nonneg ((q.2 : ℝ) - b₁ + ((q.1 : ℝ) - a₁) / 2)]
      have hk_sq : (((2 * k : ℕ) : ℝ) - (b₁ + a₁ / 2)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith only [hk_dist, abs_nonneg (((2 * k : ℕ) : ℝ) - (b₁ + a₁ / 2))]
      nlinarith only [hqE, hk_sq, ha1_lt, ha1_gt]
  · push Not at hpa34
    -- Corner regime `pa < 3/4`: witness `(0, 0)`!
    have hpb_gt : (6 / 25 : ℝ) < pb := by linarith
    have hb0_lt : b₀ < 3 / 4 := by
      have hlt : Real.exp (-8 * (3 / 4)) < Real.exp (-8 * b₀) := by
        have h1 : Real.exp (-22 / 5) = Real.exp (16 / 10) * Real.exp (-8 * (3 / 4)) := by
          rw [← Real.exp_add]; congr 1; norm_num
        have h2 : (6 / 25 : ℝ) * Real.exp (-22 / 5) < Real.exp (-8 * b₀) := by
          dsimp only [pb] at hpb_gt; unfold outerTarget at hpb_gt
          rwa [lt_div_iff₀ (Real.exp_pos _)] at hpb_gt
        rw [h1] at h2; nlinarith only [h2, exp_16_10_gt, Real.exp_pos (-8 * (3 / 4))]
      linarith [Real.exp_lt_exp.mp hlt]
    have hD_le_63 : D ≤ 63 / 100 := by
      dsimp only [D]
      nlinarith only [hpa34, hpa_ge_half, hpsum, hpb_pos, hpc_pos]
    have hnab_le : na + nb ≤ -(52 / 100 : ℝ) := by
      have hsum_n : na + nb = (3 * pc - 1) / (3 * D) := by
        dsimp only [na, nb]; rw [← add_div]; congr 1; linarith
      rw [hsum_n, div_le_iff₀ (by linarith only [hD_ge])]; linarith only [hpc_lt, hD_le_63]
    have ha1_lt : a₁ < 1 / 4 := by dsimp only [a₁]; linarith
    have hb1_lt : b₁ < 26 / 25 := by
      have hnb_ub : nb < 20 / 100 := by
        dsimp only [nb]; rw [div_lt_iff₀ (by linarith only [hD_ge])]; linarith only [hpb_gt, hD_ge]
      dsimp only [b₁]; linarith
    have hab1_lt : a₁ + b₁ < 7 / 10 := by dsimp only [a₁, b₁]; linarith
    have hdot0 : pa * ((0 : ℕ) : ℝ) + pb * ((0 : ℕ) : ℝ) +
        pc * ((m : ℝ) - (0 : ℕ) - (0 : ℕ)) ≤ 9 / 10 := by
      simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero]; linarith
    refine ⟨(0, 0), (mem_even0 0 (Nat.zero_le m)).1, (mem_even0 0 (Nat.zero_le m)).2, hdot0,
      fun q hq hqneg ↦ ?_⟩
    have hint := evenSupport_interior_of_sign_neg heven hq hqneg
    have hdiff : evenEnergy m q a₁ b₁ - evenEnergy m (0, 0) a₁ b₁ =
        (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) -
        (2 * (q.1 : ℝ) + (q.2 : ℝ)) * a₁ - ((q.1 : ℝ) + 2 * (q.2 : ℝ)) * b₁ - 1 / 4 := by
      unfold evenEnergy
      rw [evenBdyBump_interior hint.1 hint.2.1 hint.2.2]
      unfold evenBdyBump; rw [ite_eq_left (Or.inl rfl)]
      push_cast; unfold hexQ; ring
    have hi1 : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hint.1
    have hj1 : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hint.2.1
    by_cases h11 : q.1 = 1 ∧ q.2 = 1
    · rw [h11.1, h11.2] at hdiff; push_cast at hdiff; linarith
    · have hij3 : (3 : ℝ) ≤ (q.1 : ℝ) + (q.2 : ℝ) := by
        exact_mod_cast (show 3 ≤ q.1 + q.2 by omega)
      have hlin : (2 * (q.1 : ℝ) + (q.2 : ℝ)) * a₁ + ((q.1 : ℝ) + 2 * (q.2 : ℝ)) * b₁ ≤
          (95 / 100 : ℝ) * (q.1 : ℝ) + (174 / 100 : ℝ) * (q.2 : ℝ) := by
        have : (2 * (q.1 : ℝ) + (q.2 : ℝ)) * a₁ + ((q.1 : ℝ) + 2 * (q.2 : ℝ)) * b₁ =
            ((q.1 : ℝ) + (q.2 : ℝ)) * (a₁ + b₁) + (q.1 : ℝ) * a₁ + (q.2 : ℝ) * b₁ := by ring
        rw [this]; nlinarith only [hij3, hi1, hj1, hab1_lt, ha1_lt, hb1_lt]
      have hquad : (1 / 5 : ℝ) ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) -
          (95 / 100 : ℝ) * (q.1 : ℝ) - (174 / 100 : ℝ) * (q.2 : ℝ) - 1 / 4 := by
        by_cases hj2 : (2 : ℝ) ≤ (q.2 : ℝ)
        · nlinarith only [hi1, hj2]
        · have hq2_le1 : q.2 ≤ 1 := by
            by_contra h; exact hj2 (by exact_mod_cast (show 2 ≤ q.2 by omega))
          have hi2 : (2 : ℝ) ≤ (q.1 : ℝ) := by
            exact_mod_cast (show 2 ≤ q.1 by omega)
          nlinarith only [hi2, hj1]
      linarith

set_option maxHeartbeats 800000 in
-- algebraic/analytic elaboration budget
/-- Part 3 of `outer_gaps_ordered`: `bad_opp_gap ≥ 1/20` on `s ∈ [0, 27/20]`. -/
private lemma outer_gaps_ordered_part3 {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {a₀ b₀ c₀ : ℝ} (hc₀ : c₀ = (m : ℝ) - a₀ - b₀) (hord1 : a₀ ≤ b₀) (hord2 : b₀ ≤ c₀)
    (hB : OrderedCollarBounds m a₀ b₀ c₀) :
    let pa := Real.exp (-8 * a₀) / outerTarget
    let pb := Real.exp (-8 * b₀) / outerTarget
    let pc := Real.exp (-8 * c₀) / outerTarget
    let D := pa ^ 2 + pb ^ 2 + pc ^ 2
    let na := (1 - 3 * pa) / (3 * D)
    let nb := (1 - 3 * pb) / (3 * D)
    ∀ s ∈ Set.Icc (0 : ℝ) (27 / 20),
      ∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
        ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
          9 / 10 < pa * (q.1 : ℝ) + pb * (q.2 : ℝ) + pc * ((m : ℝ) - q.1 - q.2) →
          evenEnergy m qo (a₀ + s * na) (b₀ + s * nb) + 1 / 20 ≤
            evenEnergy m q (a₀ + s * na) (b₀ + s * nb) := by
  intro pa pb pc D na nb s hs
  have hmR := hB.hmR
  have hpa_pos : 0 < pa := hB.hpa_pos
  have hpb_pos : 0 < pb := hB.hpb_pos
  have hpc_pos : 0 < pc := hB.hpc_pos
  have hpsum : pa + pb + pc = 1 := hB.hpsum
  have ha0_gt := hB.ha0_gt
  have ha0_lt_64 := hB.ha0_lt_64
  have hpc_lt : pc < 1 / 1000 := hB.hpc_lt
  have hpc_m_lt : pc * (m : ℝ) < 1 / 100 := hB.hpc_m_lt
  have hD_ge : (49 / 100 : ℝ) < D := hB.hD_ge
  have hna_le : na ≤ -(3 / 10 : ℝ) := hB.hna_le
  have hna_ge : -(4 / 5 : ℝ) < na := hB.hna_ge
  have hnb_ge : -(4 / 5 : ℝ) < nb := by
    dsimp only [nb, D]; rw [lt_div_iff₀ (by linarith only [hD_ge])]
    nlinarith only [sq_nonneg (pb - 5 / 8), sq_nonneg pa, sq_nonneg pc]
  have hnb_ub : nb < 69 / 100 := by
    dsimp only [nb]; rw [div_lt_iff₀ (by linarith only [hD_ge])]; linarith only [hD_ge, hpb_pos]
  set a := a₀ + s * na
  set b := b₀ + s * nb
  have ha_le : a ≤ a₀ := by dsimp only [a]; nlinarith only [hs.1, hna_le]
  have ha_gt : -(53 / 100 : ℝ) < a := by dsimp only [a]; nlinarith only [hs.1, hs.2, hna_ge, ha0_gt]
  have hu_hi : b + a / 2 ≤ (m : ℝ) := by
    dsimp only [a, b]; nlinarith only [hs.1, hs.2, hnb_ub, hna_le, hord1, hord2, hc₀, ha0_gt, hmR]
  -- Choose witness `(0, 2k)` as closest even integer in `[0, m]` to `max 0 (b + a/2)`.
  obtain ⟨k, hk_le, hk_dist⟩ := exists_even_nat_abs_sub_le_one heven
    (le_max_left (0 : ℝ) (b + a / 2)) (max_le (by positivity) hu_hi)
  have hk_sq_le : (((2 * k : ℕ) : ℝ) - (b + a / 2)) ^ 2 ≤
      if b + a / 2 < 0 then (b + a / 2) ^ 2 else 1 := by
    split_ifs with hu_neg
    · have hmax : max (0 : ℝ) (b + a / 2) = 0 := max_eq_left (le_of_lt hu_neg)
      rw [hmax] at hk_dist
      have hk0 : k = 0 := by
        have h1 := (abs_le.mp hk_dist).2
        have : (2 * k : ℕ) ≤ 1 := by exact_mod_cast (by linarith : ((2 * k : ℕ) : ℝ) ≤ 1)
        omega
      subst hk0; simp; exact le_of_eq (by ring)
    · push Not at hu_neg
      have hmax : max (0 : ℝ) (b + a / 2) = b + a / 2 := max_eq_right hu_neg
      rw [hmax] at hk_dist
      rw [← sq_abs]; nlinarith only [hk_dist, abs_nonneg (((2 * k : ℕ) : ℝ) - (b + a / 2))]
  refine ⟨(0, 2 * k), (mem_even0 k hk_le).1, (mem_even0 k hk_le).2, fun q hq hq1 hbad ↦ ?_⟩
  have hq_even : Even q.1 ∧ Even q.2 := by
    unfold evenViroSign at hq1; split_ifs at hq1 with h
    · exact h
    · norm_num at hq1
  by_cases hq0 : q.1 = 0
  · -- `q = (0, j)` with `j` even and `pb * j + pc * (m - j) > 9/10`.
    have hpb_j : (89 / 100 : ℝ) < pb * (q.2 : ℝ) := by
      have hpc_le : pc * ((m : ℝ) - (q.1 : ℝ) - (q.2 : ℝ)) ≤ pc * (m : ℝ) := by
        have hle' : (m : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) ≤ (m : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) q.1, Nat.cast_nonneg (α := ℝ) q.2]
        nlinarith only [hle', hpc_pos]
      rw [hq0] at hbad hpc_le; simp only [Nat.cast_zero, mul_zero, zero_add] at hbad hpc_le
      linarith
    have hqj2 : (2 : ℝ) ≤ (q.2 : ℝ) := by
      rcases hq_even.2 with ⟨t, ht⟩
      have hne0 : q.2 ≠ 0 := by intro h0; rw [h0] at hpb_j; simp at hpb_j; linarith
      exact_mod_cast (show 2 ≤ q.2 by omega)
    have hqE : evenEnergy m q a b =
        (3 / 4 : ℝ) * a ^ 2 + ((q.2 : ℝ) - (b + a / 2)) ^ 2 + 1 / 4 := by
      unfold evenEnergy evenBdyBump; rw [ite_eq_left (Or.inl hq0), hexQ_split, hq0]; push_cast; ring
    rw [evenEnergy_zero_even m k a b, hqE]
    by_cases hu_neg : b + a / 2 < 0
    · rw [ite_eq_left hu_neg] at hk_sq_le
      nlinarith only [hk_sq_le, hqj2, hu_neg]
    · push Not at hu_neg
      rw [ite_eq_right (not_lt_of_ge hu_neg)] at hk_sq_le
      by_cases hb0_sm : b₀ ≤ 17 / 20
      · by_cases hqj_eq2 : q.2 = 2
        · have hpb_gt445 : (445 / 1000 : ℝ) < pb := by rw [hqj_eq2] at hpb_j; push_cast at hpb_j; linarith
          have hnb_neg : nb < 0 := by
            dsimp only [nb]; exact div_neg_of_neg_of_pos (by linarith) (by linarith only [hD_ge])
          have hb_le_b0 : b ≤ b₀ := by dsimp only [b]; nlinarith only [hs.1, hnb_neg]
          have hb0_lt66 : b₀ < 66 / 100 := by
            have hlt : Real.exp (-8 * (66 / 100)) < Real.exp (-8 * b₀) := by
              have h1 : Real.exp (-22 / 5) = Real.exp (88 / 100) * Real.exp (-8 * (66 / 100)) := by
                rw [← Real.exp_add]; congr 1; norm_num
              have h2 : (445 / 1000 : ℝ) * Real.exp (-22 / 5) < Real.exp (-8 * b₀) := by
                dsimp only [pb] at hpb_gt445; unfold outerTarget at hpb_gt445
                rwa [lt_div_iff₀ (Real.exp_pos _)] at hpb_gt445
              have h3 : (225 / 100 : ℝ) < Real.exp (88 / 100) := by
                have hpow := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 88 / 100) 16 (by norm_num)
                have hnum : (225 / 100 : ℝ) < (1 + (88 / 100 : ℝ) / (16 : ℕ)) ^ 16 := by norm_num
                linarith
              rw [h1] at h2; nlinarith only [h2, h3, Real.exp_pos (-8 * (66 / 100))]
            linarith [Real.exp_lt_exp.mp hlt]
          have hu_lt : b + a / 2 < 98 / 100 := by linarith
          have hk0 : k = 0 := by
            rw [max_eq_right hu_neg] at hk_dist
            have h2k_lt : ((2 * k : ℕ) : ℝ) < 198 / 100 := by linarith [(abs_le.mp hk_dist).2]
            have h2k_r : ((2 * k : ℕ) : ℝ) < ((2 : ℕ) : ℝ) := lt_trans h2k_lt (by norm_num)
            have : 2 * k < 2 := by exact_mod_cast h2k_r
            omega
          subst hk0; rw [hqj_eq2]; push_cast; nlinarith only [hu_neg, hu_lt]
        · have hqj4 : (4 : ℝ) ≤ (q.2 : ℝ) := by
            have hqj2n : 2 ≤ q.2 := by exact_mod_cast hqj2
            rcases hq_even.2 with ⟨t, ht⟩; exact_mod_cast (show 4 ≤ q.2 by omega)
          have hu_ub : b + a / 2 < 211 / 100 := by
            dsimp only [b]; nlinarith only [hs.1, hs.2, hnb_ub, hb0_sm, ha_le, ha0_lt_64]
          nlinarith only [hk_sq_le, hqj4, hu_ub]
      · push Not at hb0_sm
        have hpb_exp : pb = (Real.exp (8 * (b₀ - 11 / 20)))⁻¹ := by
          dsimp only [pb]; unfold outerTarget; rw [← Real.exp_sub, ← Real.exp_neg]; congr 1; ring
        have h1 : 11 * (1 + 8 * (b₀ - 17 / 20)) < Real.exp (8 * (b₀ - 11 / 20)) := by
          have hsp : Real.exp (8 * (b₀ - 11 / 20)) =
              Real.exp (24 / 10) * Real.exp (8 * (b₀ - 17 / 20)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsp]
          have h2 := Real.add_one_le_exp (8 * (b₀ - 17 / 20))
          nlinarith only [h2, exp_24_10_gt, hb0_sm]
        have hqj_gt : (89 / 100 : ℝ) * (11 * (1 + 8 * (b₀ - 17 / 20))) < (q.2 : ℝ) := by
          rw [hpb_exp, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)] at hpb_j
          nlinarith only [hpb_j, h1]
        have hu_ub : b + a / 2 < b₀ + 126 / 100 := by
          dsimp only [b]; nlinarith only [hs.1, hs.2, hnb_ub, ha_le, ha0_lt_64]
        nlinarith only [hk_sq_le, hqj_gt, hu_ub, hb0_sm]
  · -- `q.1 ≥ 2` (even).
    have hqi2 : (2 : ℝ) ≤ (q.1 : ℝ) := by
      rcases hq_even.1 with ⟨t, ht⟩; exact_mod_cast (show 2 ≤ q.1 by omega)
    rw [evenEnergy_zero_even m k a b]
    by_cases ha_le55 : a ≤ 11 / 20
    · have hqE : (3 / 4 : ℝ) * (2 - a) ^ 2 ≤ evenEnergy m q a b := by
        unfold evenEnergy; rw [hexQ_split]
        nlinarith only [hqi2, ha_le55, evenBdyBump_nonneg m q.1 q.2,
          sq_nonneg ((q.2 : ℝ) - b + ((q.1 : ℝ) - a) / 2)]
      by_cases hu_neg : b + a / 2 < 0
      · rw [ite_eq_left hu_neg] at hk_sq_le
        have hqE2 : (3 / 4 : ℝ) * (2 - a) ^ 2 + (1 - (b + a / 2)) ^ 2 ≤ evenEnergy m q a b := by
          unfold evenEnergy; rw [hexQ_split]
          have h1 : (1 : ℝ) - (b + a / 2) ≤ (q.2 : ℝ) - b + ((q.1 : ℝ) - a) / 2 := by
            have : (0 : ℝ) ≤ (q.2 : ℝ) := by positivity
            linarith
          nlinarith only [hqi2, ha_le55, h1, hu_neg, evenBdyBump_nonneg m q.1 q.2]
        nlinarith only [hqE2, hk_sq_le, ha_le55, ha_gt, hu_neg]
      · push Not at hu_neg
        rw [ite_eq_right (not_lt_of_ge hu_neg)] at hk_sq_le
        nlinarith only [hqE, hk_sq_le, ha_le55, ha_gt]
    · push Not at ha_le55
      have hs_lt310 : s < 3 / 10 := by
        dsimp only [a] at ha_le55; nlinarith only [ha_le55, ha0_lt_64, hna_le]
      by_cases hpa910 : (9 / 10 : ℝ) ≤ pa
      · have ha0_lt564 : a₀ < 564 / 1000 := by
          have hlt : Real.exp (-8 * (564 / 1000)) < Real.exp (-8 * a₀) := by
            have h1 : Real.exp (-22 / 5) = Real.exp (112 / 1000) * Real.exp (-8 * (564 / 1000)) := by
              rw [← Real.exp_add]; congr 1; norm_num
            have h2 : (9 / 10 : ℝ) * Real.exp (-22 / 5) ≤ Real.exp (-8 * a₀) := by
              dsimp only [pa] at hpa910; unfold outerTarget at hpa910
              rwa [le_div_iff₀ (Real.exp_pos _)] at hpa910
            have h3 : (10 / 9 : ℝ) < Real.exp (112 / 1000) := by
              linarith [Real.add_one_lt_exp (by norm_num : (112 / 1000 : ℝ) ≠ 0)]
            rw [h1] at h2; nlinarith only [h2, h3, Real.exp_pos (-8 * (564 / 1000))]
          linarith [Real.exp_lt_exp.mp hlt]
        have ha_lt564 : a < 564 / 1000 := by linarith
        have hu_nn : (0 : ℝ) ≤ b + a / 2 := by
          have hnb_nn : 0 ≤ nb := by
            dsimp only [nb]; exact div_nonneg (by linarith) (by linarith only [hD_ge])
          dsimp only [b]; nlinarith only [hs.1, hnb_nn, ha0_gt, hord1, ha_le55]
        rw [ite_eq_right (not_lt_of_ge hu_nn)] at hk_sq_le
        have hqE : (3 / 4 : ℝ) * (2 - a) ^ 2 ≤ evenEnergy m q a b := by
          unfold evenEnergy; rw [hexQ_split]
          nlinarith only [hqi2, ha_lt564, evenBdyBump_nonneg m q.1 q.2,
            sq_nonneg ((q.2 : ℝ) - b + ((q.1 : ℝ) - a) / 2)]
        nlinarith only [hqE, hk_sq_le, ha_lt564, ha_le55]
      · push Not at hpa910
        have hpb_gt : (99 / 1000 : ℝ) < pb := by linarith
        have hb0_lt : b₀ < 865 / 1000 := by
          have hlt : Real.exp (-8 * (865 / 1000)) < Real.exp (-8 * b₀) := by
            have h1 : Real.exp (-22 / 5) = Real.exp (252 / 100) * Real.exp (-8 * (865 / 1000)) := by
              rw [← Real.exp_add]; congr 1; norm_num
            have h2 : (99 / 1000 : ℝ) * Real.exp (-22 / 5) < Real.exp (-8 * b₀) := by
              dsimp only [pb] at hpb_gt; unfold outerTarget at hpb_gt
              rwa [lt_div_iff₀ (Real.exp_pos _)] at hpb_gt
            have h3 : (11 : ℝ) < Real.exp (252 / 100) :=
              lt_trans exp_24_10_gt (Real.exp_lt_exp.mpr (by norm_num))
            rw [h1] at h2; nlinarith only [h2, h3, Real.exp_pos (-8 * (865 / 1000))]
          linarith [Real.exp_lt_exp.mp hlt]
        have hb_lt : b < 1075 / 1000 := by
          dsimp only [b]; nlinarith only [hs.1, hs_lt310, hnb_ub, hb0_lt]
        have hb_gt : (3 / 10 : ℝ) < b := by
          dsimp only [b]; nlinarith only [hs.1, hs_lt310, hnb_ge, ha0_gt, hord1]
        have hu_pos : (0 : ℝ) < b + a / 2 := by linarith
        have hu_lt : b + a / 2 < 14 / 10 := by linarith
        by_cases hqj0 : q.2 = 0
        · have hqE : evenEnergy m q a b =
              (3 / 4 : ℝ) * ((q.1 : ℝ) - a) ^ 2 + (-b + ((q.1 : ℝ) - a) / 2) ^ 2 + 1 / 4 := by
            unfold evenEnergy evenBdyBump
            rw [ite_eq_left (Or.inr (Or.inl hqj0)), hexQ_split, hqj0]; push_cast; ring
          rw [hqE]
          by_cases hqi_eq2 : q.1 = 2
          · rw [hqi_eq2]; push_cast
            by_cases hu1 : b + a / 2 ≤ 1
            · have hkeq : (((2 * k : ℕ) : ℝ) - (b + a / 2)) ^ 2 = (b + a / 2) ^ 2 := by
                rw [max_eq_right (le_of_lt hu_pos)] at hk_dist
                by_cases hk0 : k = 0
                · rw [hk0]; simp; ring
                · have hk2 : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
                    exact_mod_cast (show 2 ≤ 2 * k by omega)
                  have h2k_le : ((2 * k : ℕ) : ℝ) ≤ 2 := by linarith [(abs_le.mp hk_dist).2]
                  have h2k_eq : ((2 * k : ℕ) : ℝ) = 2 := le_antisymm h2k_le hk2
                  have hu_eq : b + a / 2 = 1 := by linarith [(abs_le.mp hk_dist).2]
                  rw [h2k_eq, hu_eq]; norm_num
              push_cast at hkeq
              rw [hkeq]; nlinarith only [ha_le55, ha_le, ha0_lt_64, hb_gt, hb_lt, hu1]
            · push Not at hu1
              have hk1 : k = 1 := by
                rw [max_eq_right (le_of_lt hu_pos)] at hk_dist
                have h1 : ((2 * k : ℕ) : ℝ) > 0 := by linarith [(abs_le.mp hk_dist).1]
                have h2 : ((2 * k : ℕ) : ℝ) < 24 / 10 := by linarith [(abs_le.mp hk_dist).2]
                have h1n : 0 < 2 * k := by exact_mod_cast h1
                have h2r : ((2 * k : ℕ) : ℝ) < ((3 : ℕ) : ℝ) := lt_trans h2 (by norm_num)
                have h2n : 2 * k < 3 := by exact_mod_cast h2r
                omega
              rw [hk1]; push_cast; nlinarith only [ha_le55, ha_le, ha0_lt_64, hb_gt, hb_lt, hu1, hu_lt]
          · have hqi4 : (4 : ℝ) ≤ (q.1 : ℝ) := by
              rcases hq_even.1 with ⟨t, ht⟩; exact_mod_cast (show 4 ≤ q.1 by omega)
            rw [ite_eq_right (not_lt_of_ge (le_of_lt hu_pos))] at hk_sq_le
            nlinarith only [hqi4, ha_le, ha0_lt_64, hk_sq_le, sq_nonneg (-b + ((q.1 : ℝ) - a) / 2)]
        · have hqj2 : (2 : ℝ) ≤ (q.2 : ℝ) := by
            rcases hq_even.2 with ⟨t, ht⟩; exact_mod_cast (show 2 ≤ q.2 by omega)
          rw [ite_eq_right (not_lt_of_ge (le_of_lt hu_pos))] at hk_sq_le
          have hqE : (3 / 4 : ℝ) * (2 - a) ^ 2 + (3 - (b + a / 2)) ^ 2 ≤ evenEnergy m q a b := by
            unfold evenEnergy; rw [hexQ_split]
            have h1 : 3 - (b + a / 2) ≤ (q.2 : ℝ) - b + ((q.1 : ℝ) - a) / 2 := by linarith
            nlinarith only [hqi2, ha_le, ha0_lt_64, h1, hu_lt, evenBdyBump_nonneg m q.1 q.2]
          nlinarith only [hqE, hk_sq_le, ha_le, ha0_lt_64, hu_lt]

/-- Core ordered-coordinate (`a₀ ≤ b₀ ≤ c₀`) outer-collar gaps. -/
private lemma outer_gaps_ordered {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {a₀ b₀ c₀ : ℝ} (hc₀ : c₀ = (m : ℝ) - a₀ - b₀)
    (hord1 : a₀ ≤ b₀) (hord2 : b₀ ≤ c₀)
    (hphi : Real.exp (-8 * a₀) + Real.exp (-8 * b₀) + Real.exp (-8 * c₀) = outerTarget) :
    let pa := Real.exp (-8 * a₀) / outerTarget
    let pb := Real.exp (-8 * b₀) / outerTarget
    let pc := Real.exp (-8 * c₀) / outerTarget
    let D := pa ^ 2 + pb ^ 2 + pc ^ 2
    let na := (1 - 3 * pa) / (3 * D)
    let nb := (1 - 3 * pb) / (3 * D)
    (∃ qs ∈ evenSupport m, evenViroSign qs.1 qs.2 = -1 ∧
      ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
        evenEnergy m qs a₀ b₀ + 3 / 40 ≤ evenEnergy m q a₀ b₀) ∧
    (∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
      pa * (qo.1 : ℝ) + pb * (qo.2 : ℝ) + pc * ((m : ℝ) - qo.1 - qo.2) ≤ 9 / 10 ∧
      ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = -1 →
        evenEnergy m qo (a₀ + (27 / 20) * na) (b₀ + (27 / 20) * nb) + 1 / 5 ≤
          evenEnergy m q (a₀ + (27 / 20) * na) (b₀ + (27 / 20) * nb)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) (27 / 20),
      ∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
        ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
          9 / 10 < pa * (q.1 : ℝ) + pb * (q.2 : ℝ) + pc * ((m : ℝ) - q.1 - q.2) →
          evenEnergy m qo (a₀ + s * na) (b₀ + s * nb) + 1 / 20 ≤
            evenEnergy m q (a₀ + s * na) (b₀ + s * nb)) := by
  have hB := orderedCollarBounds_mk hm hc₀ hord1 hord2 hphi
  exact ⟨outer_gaps_ordered_part1 hm hc₀ hord1 hord2 hB,
    outer_gaps_ordered_part2 hm heven hc₀ hord1 hord2 hB,
    outer_gaps_ordered_part3 hm heven hc₀ hord1 hord2 hB⟩

/-- `S₃`-symmetry transport of `outer_gaps_ordered` to ANY `θ : ℝ` on the barrier level curve. -/
lemma outer_collar_gaps {m : ℕ} (hm : 4 ≤ m) (heven : Even m) (B : OuterCollarBase m) (θ : ℝ) :
    (∃ qs ∈ evenSupport m, evenViroSign qs.1 qs.2 = -1 ∧
      ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
        evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ) + 3 / 40 ≤
          evenEnergy m q (collarA₀ B θ) (collarB₀ B θ)) ∧
    (∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
      collarPa B θ * (qo.1 : ℝ) + collarPb B θ * (qo.2 : ℝ) +
        collarPc B θ * ((m : ℝ) - qo.1 - qo.2) ≤ 9 / 10 ∧
      ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = -1 →
        evenEnergy m qo (collarA₀ B θ + (27 / 20) * collarNa B θ)
          (collarB₀ B θ + (27 / 20) * collarNb B θ) + 1 / 5 ≤
        evenEnergy m q (collarA₀ B θ + (27 / 20) * collarNa B θ)
          (collarB₀ B θ + (27 / 20) * collarNb B θ)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) (27 / 20),
      ∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
        ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
          9 / 10 < collarPa B θ * (q.1 : ℝ) + collarPb B θ * (q.2 : ℝ) +
            collarPc B θ * ((m : ℝ) - q.1 - q.2) →
          evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
            (collarB₀ B θ + s * collarNb B θ) + 1 / 20 ≤
          evenEnergy m q (collarA₀ B θ + s * collarNa B θ)
            (collarB₀ B θ + s * collarNb B θ)) := by
  have hord_at : ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ → b₀ ≤ (m : ℝ) - a₀ - b₀ →
      Real.exp (-8 * a₀) + Real.exp (-8 * b₀) + Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) = outerTarget →
      OuterGapsAt m a₀ b₀ := fun a₀ b₀ h1 h2 hphi ↦
    outer_gaps_ordered hm heven rfl h1 h2 hphi
  have hswap12 : ∀ a₀ b₀ : ℝ, OuterGapsAt m b₀ a₀ → OuterGapsAt m a₀ b₀ := by
    intro a₀ b₀ ⟨h1, h2, h3⟩
    have hc_eq : (m : ℝ) - b₀ - a₀ = (m : ℝ) - a₀ - b₀ := by ring
    have hD_eq : (Real.exp (-8 * b₀) / outerTarget) ^ 2 + (Real.exp (-8 * a₀) / outerTarget) ^ 2 +
        (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2 =
        (Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
        (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2 := by ring
    dsimp only [OuterGapsAt] at h1 h2 h3 ⊢
    rw [hc_eq, hD_eq] at h2 h3
    have hmem : ∀ p : ℕ × ℕ, p ∈ evenSupport m → (p.2, p.1) ∈ evenSupport m := fun p hp ↦ by
      rw [mem_evenSupport] at hp ⊢
      refine ⟨by omega, hp.2.2.1, hp.2.1, fun h ↦ ?_⟩
      have h1' : Even p.1 := hp.2.2.2 (by omega)
      rcases heven with ⟨k, hk⟩; rcases h1' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
    have hsign : ∀ p : ℕ × ℕ, evenViroSign p.2 p.1 = evenViroSign p.1 p.2 := fun p ↦ by
      unfold evenViroSign; simp [and_comm]
    have hE : ∀ p : ℕ × ℕ, ∀ x y : ℝ, evenEnergy m (p.2, p.1) x y = evenEnergy m p y x := fun p x y ↦ by
      unfold evenEnergy hexQ evenBdyBump
      have hiff : (p.2 = 0 ∨ p.1 = 0 ∨ p.2 + p.1 = m) ↔ (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m) := by omega
      simp only [hiff]; ring
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with ⟨qs, hqs, hqss, hle⟩
      exact ⟨(qs.2, qs.1), hmem qs hqs, by rwa [hsign], fun q hq hq1 ↦ by
        rw [hE qs, ← hE q]; exact hle (q.2, q.1) (hmem q hq) (by rwa [hsign])⟩
    · rcases h2 with ⟨qo, hqo, hqos, hdot, hle⟩
      refine ⟨(qo.2, qo.1), hmem qo hqo, by rwa [hsign], by dsimp only; linarith, fun q hq hq1 ↦ ?_⟩
      rw [hE qo, ← hE q]
      exact hle (q.2, q.1) (hmem q hq) (by rwa [hsign])
    · intro s hs
      rcases h3 s hs with ⟨qo, hqo, hqos, hle⟩
      refine ⟨(qo.2, qo.1), hmem qo hqo, by rwa [hsign], fun q hq hq1 hbad ↦ ?_⟩
      rw [hE qo, ← hE q]
      exact hle (q.2, q.1) (hmem q hq) (by rwa [hsign]) (by dsimp only; linarith)
  have hcyc : ∀ a₀ b₀ : ℝ,
      Real.exp (-8 * a₀) + Real.exp (-8 * b₀) + Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) = outerTarget →
      OuterGapsAt m b₀ ((m : ℝ) - a₀ - b₀) → OuterGapsAt m a₀ b₀ := by
    intro a₀ b₀ hphi ⟨h1, h2, h3⟩
    have hc_eq : (m : ℝ) - b₀ - ((m : ℝ) - a₀ - b₀) = a₀ := by ring
    have hD_eq : (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
        (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2 +
        (Real.exp (-8 * a₀) / outerTarget) ^ 2 =
        (Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
        (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2 := by ring
    dsimp only [OuterGapsAt] at h1 h2 h3 ⊢
    rw [hc_eq, hD_eq] at h2 h3
    have hsum_n : (1 - 3 * (Real.exp (-8 * a₀) / outerTarget)) /
        (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
          (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2)) +
        (1 - 3 * (Real.exp (-8 * b₀) / outerTarget)) /
        (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
          (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2)) +
        (1 - 3 * (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget)) /
        (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
          (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2)) = 0 := by
      have hp : Real.exp (-8 * a₀) / outerTarget + Real.exp (-8 * b₀) / outerTarget +
          Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget = 1 := by
        rw [← add_div, ← add_div, hphi, div_self (ne_of_gt outerTarget_pos)]
      rw [← add_div, ← add_div]; rw [show 1 - 3 * (Real.exp (-8 * a₀) / outerTarget) +
        (1 - 3 * (Real.exp (-8 * b₀) / outerTarget)) +
        (1 - 3 * (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget)) = 0 by linarith]; simp
    have hφ_mem : ∀ p ∈ evenSupport m, (p.2, m - p.1 - p.2) ∈ evenSupport m := fun p hp ↦ by
      rw [mem_evenSupport] at hp ⊢
      refine ⟨by omega, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · have h1' : Even p.1 := hp.2.2.1 h0
        rcases heven with ⟨k, hk⟩; rcases h1' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
      · have h1' : Even p.1 := hp.2.2.2 (by omega)
        rcases heven with ⟨k, hk⟩; rcases h1' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
      · exact hp.2.1 (by omega)
    have hψ_mem : ∀ p ∈ evenSupport m, (m - p.1 - p.2, p.1) ∈ evenSupport m := fun p hp ↦ by
      rw [mem_evenSupport] at hp ⊢
      refine ⟨by omega, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · exact hp.2.2.2 (by omega)
      · have h2' : Even p.2 := hp.2.1 h0
        rcases heven with ⟨k, hk⟩; rcases h2' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
      · have h1' : Even p.1 := hp.2.2.1 (by omega)
        rcases heven with ⟨k, hk⟩; rcases h1' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
    have hφ_sign : ∀ p ∈ evenSupport m, evenViroSign p.2 (m - p.1 - p.2) = evenViroSign p.1 p.2 :=
      fun p hp ↦ by
        rw [mem_evenSupport] at hp
        unfold evenViroSign
        have hiff : (Even p.2 ∧ Even (m - p.1 - p.2)) ↔ (Even p.1 ∧ Even p.2) := by
          rcases heven with ⟨k, hk⟩
          constructor
          · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩; exact ⟨⟨k - b - c, by omega⟩, ⟨b, hb⟩⟩
          · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨⟨b, hb⟩, ⟨k - a - b, by omega⟩⟩
        simp only [hiff]
    have hψ_sign : ∀ p ∈ evenSupport m, evenViroSign (m - p.1 - p.2) p.1 = evenViroSign p.1 p.2 :=
      fun p hp ↦ by
        rw [mem_evenSupport] at hp
        unfold evenViroSign
        have hiff : (Even (m - p.1 - p.2) ∧ Even p.1) ↔ (Even p.1 ∧ Even p.2) := by
          rcases heven with ⟨k, hk⟩
          constructor
          · rintro ⟨⟨c, hc⟩, ⟨a, ha⟩⟩; exact ⟨⟨a, ha⟩, ⟨k - a - c, by omega⟩⟩
          · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨⟨k - a - b, by omega⟩, ⟨a, ha⟩⟩
        simp only [hiff]
    have hE_φ : ∀ p ∈ evenSupport m, ∀ x y : ℝ,
        evenEnergy m (p.2, m - p.1 - p.2) y ((m : ℝ) - x - y) = evenEnergy m p x y := by
      intro p hp x y
      rw [mem_evenSupport] at hp
      unfold evenEnergy hexQ evenBdyBump
      have hcast : ((m - p.1 - p.2 : ℕ) : ℝ) = (m : ℝ) - (p.1 : ℝ) - (p.2 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hiff : (p.2 = 0 ∨ m - p.1 - p.2 = 0 ∨ p.2 + (m - p.1 - p.2) = m) ↔
          (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m) := by omega
      simp only [hcast, hiff]; ring
    have hE_ψ : ∀ p ∈ evenSupport m, ∀ x y : ℝ,
        evenEnergy m (m - p.1 - p.2, p.1) x y = evenEnergy m p y ((m : ℝ) - x - y) := by
      intro p hp x y
      rw [mem_evenSupport] at hp
      unfold evenEnergy hexQ evenBdyBump
      have hcast : ((m - p.1 - p.2 : ℕ) : ℝ) = (m : ℝ) - (p.1 : ℝ) - (p.2 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hiff : (m - p.1 - p.2 = 0 ∨ p.1 = 0 ∨ m - p.1 - p.2 + p.1 = m) ↔
          (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m) := by omega
      simp only [hcast, hiff]; ring
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with ⟨qs, hqs, hqss, hle⟩
      refine ⟨(m - qs.1 - qs.2, qs.1), hψ_mem qs hqs, by rwa [hψ_sign qs hqs], fun q hq hq1 ↦ ?_⟩
      rw [hE_ψ qs hqs, ← hE_φ q hq]
      exact hle (q.2, m - q.1 - q.2) (hφ_mem q hq) (by rwa [hφ_sign q hq])
    · rcases h2 with ⟨qo, hqo, hqos, hdot, hle⟩
      have hcast_qo : ((m - qo.1 - qo.2 : ℕ) : ℝ) = (m : ℝ) - (qo.1 : ℝ) - (qo.2 : ℝ) := by
        rw [mem_evenSupport] at hqo; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      refine ⟨(m - qo.1 - qo.2, qo.1), hψ_mem qo hqo, by rwa [hψ_sign qo hqo],
        by dsimp only; rw [hcast_qo]; linarith, fun q hq hq1 ↦ ?_⟩
      have hnc : ((m : ℝ) - a₀ - b₀) + (27 / 20 : ℝ) *
          ((1 - 3 * (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget)) /
            (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
              (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2))) =
          (m : ℝ) - (a₀ + (27 / 20 : ℝ) * ((1 - 3 * (Real.exp (-8 * a₀) / outerTarget)) /
            (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
              (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2)))) -
          (b₀ + (27 / 20 : ℝ) * ((1 - 3 * (Real.exp (-8 * b₀) / outerTarget)) /
            (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
              (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2)))) := by
        linear_combination (27 / 20 : ℝ) * hsum_n
      rw [hE_ψ qo hqo, ← hE_φ q hq, ← hnc]
      exact hle (q.2, m - q.1 - q.2) (hφ_mem q hq) (by rwa [hφ_sign q hq])
    · intro s hs
      rcases h3 s hs with ⟨qo, hqo, hqos, hle⟩
      refine ⟨(m - qo.1 - qo.2, qo.1), hψ_mem qo hqo, by rwa [hψ_sign qo hqo],
        fun q hq hq1 hbad ↦ ?_⟩
      have hnc : ((m : ℝ) - a₀ - b₀) + s *
          ((1 - 3 * (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget)) /
            (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
              (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2))) =
          (m : ℝ) - (a₀ + s * ((1 - 3 * (Real.exp (-8 * a₀) / outerTarget)) /
            (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
              (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2)))) -
          (b₀ + s * ((1 - 3 * (Real.exp (-8 * b₀) / outerTarget)) /
            (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
              (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2)))) := by
        linear_combination s * hsum_n
      have hcast_q : ((m - q.1 - q.2 : ℕ) : ℝ) = (m : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) := by
        rw [mem_evenSupport] at hq; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      rw [hE_ψ qo hqo, ← hE_φ q hq, ← hnc]
      exact hle (q.2, m - q.1 - q.2) (hφ_mem q hq) (by rwa [hφ_sign q hq])
        (by dsimp only; rw [hcast_q]; linarith)
  -- Dispatch the 6 orderings of `(a₀, b₀, c₀)` via `hswap12` and `hcyc`.
  change OuterGapsAt m (collarA₀ B θ) (collarB₀ B θ)
  set a₀ := collarA₀ B θ
  set b₀ := collarB₀ B θ
  set c₀ := (m : ℝ) - a₀ - b₀
  have hphi : Real.exp (-8 * a₀) + Real.exp (-8 * b₀) + Real.exp (-8 * c₀) = outerTarget :=
    B.hr₀_eq θ
  have hphi_ba : Real.exp (-8 * b₀) + Real.exp (-8 * a₀) + Real.exp (-8 * ((m : ℝ) - b₀ - a₀)) =
      outerTarget := by rw [show (m : ℝ) - b₀ - a₀ = c₀ by dsimp only [c₀]; ring]; linarith
  have hphi_bc : Real.exp (-8 * b₀) + Real.exp (-8 * c₀) + Real.exp (-8 * ((m : ℝ) - b₀ - c₀)) =
      outerTarget := by rw [show (m : ℝ) - b₀ - c₀ = a₀ by dsimp only [c₀]; ring]; linarith
  have hphi_cb : Real.exp (-8 * c₀) + Real.exp (-8 * b₀) + Real.exp (-8 * ((m : ℝ) - c₀ - b₀)) =
      outerTarget := by rw [show (m : ℝ) - c₀ - b₀ = a₀ by dsimp only [c₀]; ring]; linarith
  have hphi_ca : Real.exp (-8 * c₀) + Real.exp (-8 * a₀) + Real.exp (-8 * ((m : ℝ) - c₀ - a₀)) =
      outerTarget := by rw [show (m : ℝ) - c₀ - a₀ = b₀ by dsimp only [c₀]; ring]; linarith
  have hphi_ac : Real.exp (-8 * a₀) + Real.exp (-8 * c₀) + Real.exp (-8 * ((m : ℝ) - a₀ - c₀)) =
      outerTarget := by rw [show (m : ℝ) - a₀ - c₀ = b₀ by dsimp only [c₀]; ring]; linarith
  rcases le_total a₀ b₀ with hab | hba <;>
  rcases le_total b₀ c₀ with hbc | hcb <;>
  rcases le_total a₀ c₀ with hac | hca
  · exact hord_at a₀ b₀ hab hbc hphi
  · exact hord_at a₀ b₀ hab hbc hphi
  · have hba_c : (m : ℝ) - b₀ - a₀ = c₀ := by dsimp only [c₀]; ring
    exact hswap12 a₀ b₀ (hcyc b₀ a₀ hphi_ba (hba_c.symm ▸ hord_at a₀ c₀ (by linarith) (by linarith) hphi_ac))
  · have hbc_a : (m : ℝ) - b₀ - c₀ = a₀ := by dsimp only [c₀]; ring
    exact hcyc a₀ b₀ hphi (hcyc b₀ c₀ hphi_bc (hbc_a.symm ▸ hord_at c₀ a₀ hca (by linarith) hphi_ca))
  · exact hswap12 a₀ b₀ (hord_at b₀ a₀ hba (by linarith) hphi_ba)
  · exact hcyc a₀ b₀ hphi (hord_at b₀ c₀ hbc (by linarith) hphi_bc)
  · exact hswap12 a₀ b₀ (hord_at b₀ a₀ hba (by linarith) hphi_ba)
  · exact hcyc a₀ b₀ hphi (hswap12 b₀ c₀ (hord_at c₀ b₀ hcb (by linarith) hphi_cb))

end LogarithmicRigidity
