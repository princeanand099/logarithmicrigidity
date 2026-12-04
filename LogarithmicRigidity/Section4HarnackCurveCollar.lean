/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveCollarBase

/-!
# Section 4: Even-Degree Outer Collar Analytic Gaps and Outer `SmoothOval`

Continuation of `Section4HarnackCurveCollarBase`: proves the `S₃`-symmetric outer-collar
uniform analytic gaps (`outer_collar_gaps`) and constructs the outer `SmoothOval` in Q1
(`evenViroPoly_outer_oval`).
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

set_option maxHeartbeats 1200000 in
-- Three uniform analytic gap estimates across ordered barycentric coordinates
/-- Core ordered-coordinate (`a₀ ≤ b₀ ≤ c₀`) outer-collar gaps:
1. At `s = 0`, `∃ q_s ∈ S_same` beating every `q ∈ S_opp` by `3/40`.
2. At `s = 27/20`, `∃ q_o ∈ S_opp` with `dot(q_o) ≤ 9/10` beating every `q ∈ S_same` by `1/5`.
3. For all `s ∈ [0, 27/20]`, `∃ q_o ∈ S_opp` beating every `q ∈ S_opp` with `dot(q) > 9/10` by `1/20`. -/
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
  intro pa pb pc D na nb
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
      nlinarith [Real.exp_pos (-8 * (7 / 10))]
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
    rw [h2]; nlinarith [exp_88_10_gt, Real.exp_pos (-8 * (165 / 100))]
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
      nlinarith [exp_88_10_gt]
    have h4 : 100 * (m : ℝ) < Real.exp (8 * (c₀ - 11 / 20)) := by linarith
    have h5 : Real.exp (-8 * (c₀ - 11 / 20)) = (Real.exp (8 * (c₀ - 11 / 20)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h5]
    have hmul : (Real.exp (8 * (c₀ - 11 / 20)))⁻¹ * (m : ℝ) < 1 / 100 := by
      rw [inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]; linarith
    exact hmul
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
        rw [hcancel] at hmul
        linarith
      rw [h1] at h2
      nlinarith [exp_72_100_gt, Real.exp_pos (-8 * (16 / 25))]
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
    dsimp only [na]
    rw [div_le_iff₀ (by linarith only [hD_ge])]
    nlinarith only [hD_ub, hpa_ge_half, hpa_le1]
  have hna_ge : -(4 / 5 : ℝ) < na := by
    dsimp only [na, D]
    rw [lt_div_iff₀ (by linarith only [hD_ge])]
    nlinarith only [sq_nonneg (pa - 5 / 8), sq_nonneg pb, sq_nonneg pc]
  have hnb_le : nb ≤ 1 / (3 * D) := by
    dsimp only [nb]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hmem_even0 : ∀ k : ℕ, 2 * k ≤ m → (0, 2 * k) ∈ evenSupport m ∧ evenViroSign 0 (2 * k) = 1 :=
    fun k hk ↦ by
      refine ⟨mem_evenSupport.mpr ⟨by omega, fun _ ↦ even_two_mul k, fun _ ↦ ⟨0, rfl⟩,
        fun _ ↦ ⟨0, rfl⟩⟩, ?_⟩
      unfold evenViroSign; rw [if_pos ⟨⟨0, rfl⟩, even_two_mul k⟩]
  -- Helper: `(0, 2k)` has `bump = 1/4`.
  have hE_0 : ∀ k : ℕ, ∀ a b : ℝ,
      evenEnergy m (0, 2 * k) a b =
        (3 / 4 : ℝ) * a ^ 2 + (((2 * k : ℕ) : ℝ) - (b + a / 2)) ^ 2 + 1 / 4 := fun k a b ↦ by
    unfold evenEnergy evenBdyBump
    rw [if_pos (Or.inl rfl), hexQ_split]; push_cast; ring
  -- Part 1: `in_gap ≥ 3/40` at `s = 0`.
  have hPart1 : ∃ qs ∈ evenSupport m, evenViroSign qs.1 qs.2 = -1 ∧
      ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
        evenEnergy m qs a₀ b₀ + 3 / 40 ≤ evenEnergy m q a₀ b₀ := by
    have hb0_le_m2 : b₀ - (1 - a₀) / 2 ≤ ((m - 2 : ℕ) : ℝ) := by
      have : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [this]; linarith
    by_cases hmid : (1 / 2 : ℝ) ≤ b₀ - (1 - a₀) / 2
    · obtain ⟨j₁, hj₁_ge, hj₁_le, hj₁_dist⟩ := exists_nat_abs_sub_le_half hmid hb0_le_m2
      have hqs_mem : (1, j₁) ∈ evenSupport m :=
        hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨le_rfl, hj₁_ge, by omega⟩)
      have hqs_sign : evenViroSign 1 j₁ = -1 := by
        unfold evenViroSign; rw [if_neg]; rintro ⟨h, _⟩; exact Nat.not_even_one h
      refine ⟨(1, j₁), hqs_mem, hqs_sign, fun q hq hq1 ↦ ?_⟩
      have hqs_E : evenEnergy m (1, j₁) a₀ b₀ ≤ (3 / 4 : ℝ) * (1 - a₀) ^ 2 + 1 / 4 := by
        unfold evenEnergy
        rw [evenBdyBump_interior le_rfl hj₁_ge (by omega), add_zero, hexQ_split]
        have hsq : ((j₁ : ℝ) - b₀ + (1 - a₀) / 2) ^ 2 ≤ 1 / 4 := by
          have h1 : (j₁ : ℝ) - b₀ + (1 - a₀) / 2 = (j₁ : ℝ) - (b₀ - (1 - a₀) / 2) := by ring
          rw [h1, ← sq_abs]; nlinarith [abs_nonneg ((j₁ : ℝ) - (b₀ - (1 - a₀) / 2))]
        push_cast; linarith
      have hq_even : Even q.1 ∧ Even q.2 := by
        unfold evenViroSign at hq1; split_ifs at hq1 with h
        · exact h
        · norm_num at hq1
      by_cases hq0 : q.1 = 0
      · have hq_E : (3 / 4 : ℝ) * a₀ ^ 2 + 1 / 4 ≤ evenEnergy m q a₀ b₀ := by
          unfold evenEnergy evenBdyBump
          rw [if_pos (Or.inl hq0), hexQ_split, hq0]
          push_cast; nlinarith [sq_nonneg ((q.2 : ℝ) - b₀ + (0 - a₀) / 2)]
        nlinarith
      · have hq_ge2 : (2 : ℝ) ≤ (q.1 : ℝ) := by
          rcases hq_even.1 with ⟨t, ht⟩
          have : 2 ≤ q.1 := by omega
          exact_mod_cast this
        have hq_E : (3 / 4 : ℝ) * (2 - a₀) ^ 2 ≤ evenEnergy m q a₀ b₀ := by
          unfold evenEnergy; rw [hexQ_split]
          nlinarith [evenBdyBump_nonneg m q.1 q.2, sq_nonneg ((q.2 : ℝ) - b₀ + ((q.1 : ℝ) - a₀) / 2)]
        nlinarith
    · push Not at hmid
      have hqs_mem : (1, 1) ∈ evenSupport m :=
        hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨le_rfl, le_rfl, by omega⟩)
      have hqs_sign : evenViroSign 1 1 = -1 := by
        unfold evenViroSign; rw [if_neg]; rintro ⟨h, _⟩; exact Nat.not_even_one h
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
            unfold evenEnergy evenBdyBump; rw [if_pos (Or.inl hq0), hq0, hqj0]
            push_cast; unfold hexQ; ring
          rw [hqs_E, hq_E]; unfold hexQ; nlinarith
        · have hqj2 : (2 : ℝ) ≤ (q.2 : ℝ) := by
            rcases hq_even.2 with ⟨t, ht⟩; have : 2 ≤ q.2 := by omega; exact_mod_cast this
          have hq_E : (3 / 4 : ℝ) * a₀ ^ 2 + 1 + 1 / 4 ≤ evenEnergy m q a₀ b₀ := by
            unfold evenEnergy evenBdyBump; rw [if_pos (Or.inl hq0), hexQ_split, hq0]
            push_cast; nlinarith
          have hqs_ub : hexQ (1 - a₀) (1 - b₀) ≤ 61 / 100 := by unfold hexQ; nlinarith
          rw [hqs_E]; nlinarith
      · have hq_ge2 : (2 : ℝ) ≤ (q.1 : ℝ) := by
          rcases hq_even.1 with ⟨t, ht⟩; have : 2 ≤ q.1 := by omega; exact_mod_cast this
        have hq_E : (3 / 4 : ℝ) * (2 - a₀) ^ 2 ≤ evenEnergy m q a₀ b₀ := by
          unfold evenEnergy; rw [hexQ_split]
          nlinarith [evenBdyBump_nonneg m q.1 q.2, sq_nonneg ((q.2 : ℝ) - b₀ + ((q.1 : ℝ) - a₀) / 2)]
        have hqs_ub : hexQ (1 - a₀) (1 - b₀) ≤ 61 / 100 := by unfold hexQ; nlinarith
        rw [hqs_E]; nlinarith
  -- Part 2: `out_gap ≥ 1/5` at `s = 27/20`.
  have hPart2 : ∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
      pa * (qo.1 : ℝ) + pb * (qo.2 : ℝ) + pc * ((m : ℝ) - qo.1 - qo.2) ≤ 9 / 10 ∧
      ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = -1 →
        evenEnergy m qo (a₀ + (27 / 20) * na) (b₀ + (27 / 20) * nb) + 1 / 5 ≤
          evenEnergy m q (a₀ + (27 / 20) * na) (b₀ + (27 / 20) * nb) := by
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
          rw [h1] at h2; nlinarith [Real.exp_pos (-8 * (592 / 1000))]
        linarith [Real.exp_lt_exp.mp hlt]
      have hna_le23 : na ≤ -(2 / 3 : ℝ) := by
        dsimp only [na, D]
        rw [div_le_iff₀ (by linarith)]
        have hpbpc : pb ^ 2 + pc ^ 2 ≤ (1 - pa) ^ 2 := by nlinarith
        nlinarith
      have ha1_lt : a₁ < -(308 / 1000 : ℝ) := by dsimp only [a₁]; linarith
      have ha1_gt : -(53 / 100 : ℝ) < a₁ := by dsimp only [a₁]; linarith
      have hnb_nn : 0 ≤ nb := by
        dsimp only [nb]; exact div_nonneg (by linarith) (by linarith)
      have hb1_ge : (11 / 20 : ℝ) < b₁ := by dsimp only [b₁]; linarith
      have hb1_le : b₁ ≤ (m : ℝ) / 2 + 81 / 100 := by
        have hD916 : (9 / 16 : ℝ) ≤ D := by dsimp only [D]; nlinarith
        have hnb_ub : nb ≤ 16 / 27 := by
          dsimp only [nb]; rw [div_le_iff₀ (by linarith)]; linarith
        dsimp only [b₁]; linarith
      have hu_lo : (0 : ℝ) ≤ b₁ + a₁ / 2 := by linarith
      have hu_hi : b₁ + a₁ / 2 ≤ (m : ℝ) := by linarith
      obtain ⟨k, hk_le, hk_dist⟩ := exists_even_nat_abs_sub_le_one heven hu_lo hu_hi
      have hdot : pa * ((0 : ℕ) : ℝ) + pb * ((2 * k : ℕ) : ℝ) +
          pc * ((m : ℝ) - (0 : ℕ) - (2 * k : ℕ)) ≤ 9 / 10 := by
        have hk_ub : ((2 * k : ℕ) : ℝ) ≤ b₁ + a₁ / 2 + 1 := by linarith [(abs_le.mp hk_dist).2]
        have hpb_k : pb * ((2 * k : ℕ) : ℝ) < 8 / 10 := by
          by_cases hb0_small : b₀ ≤ 17 / 20
          · have hnb_ub : nb ≤ 16 / 27 := by
              have hD916 : (9 / 16 : ℝ) ≤ D := by dsimp only [D]; nlinarith
              dsimp only [nb]; rw [div_le_iff₀ (by linarith)]; linarith
            have hk_le3 : ((2 * k : ℕ) : ℝ) ≤ 25 / 10 := by dsimp only [b₁]; linarith
            nlinarith
          · push Not at hb0_small
            have hpb_exp : pb = Real.exp (-8 * (b₀ - 11 / 20)) := by
              dsimp only [pb]; unfold outerTarget; rw [← Real.exp_sub]; congr 1; ring
            have h1 : 11 * (1 + 8 * (b₀ - 17 / 20)) < Real.exp (8 * (b₀ - 11 / 20)) := by
              have hsp : Real.exp (8 * (b₀ - 11 / 20)) =
                  Real.exp (24 / 10) * Real.exp (8 * (b₀ - 17 / 20)) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hsp]
              have h2 := Real.add_one_le_exp (8 * (b₀ - 17 / 20))
              nlinarith [exp_24_10_gt]
            have hnb_ub : nb ≤ 16 / 27 := by
              have hD916 : (9 / 16 : ℝ) ≤ D := by dsimp only [D]; nlinarith
              dsimp only [nb]; rw [div_le_iff₀ (by linarith)]; linarith
            have hk_le_b0 : ((2 * k : ℕ) : ℝ) ≤ b₀ + 2 := by dsimp only [b₁]; linarith
            have hinv : pb = (Real.exp (8 * (b₀ - 11 / 20)))⁻¹ := by
              rw [hpb_exp, ← Real.exp_neg]; congr 1; ring
            rw [hinv, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]
            linarith
        have hpc_term : pc * ((m : ℝ) - (0 : ℕ) - (2 * k : ℕ)) ≤ pc * (m : ℝ) := by
          have : (m : ℝ) - (0 : ℕ) - (2 * k : ℕ) ≤ (m : ℝ) := by positivity
          nlinarith
        simp only [Nat.cast_zero, mul_zero, zero_add] at hpc_term ⊢
        linarith
      refine ⟨(0, 2 * k), (hmem_even0 k hk_le).1, (hmem_even0 k hk_le).2, hdot, fun q hq hqneg ↦ ?_⟩
      have hint := evenSupport_interior_of_sign_neg heven hq hqneg
      rw [hE_0 k a₁ b₁]
      by_cases hi1 : q.1 = 1
      · have hqE : evenEnergy m q a₁ b₁ =
            (3 / 4 : ℝ) * (1 - a₁) ^ 2 + ((q.2 : ℝ) - (b₁ + a₁ / 2) + 1 / 2) ^ 2 := by
          unfold evenEnergy
          rw [evenBdyBump_interior hint.1 hint.2.1 hint.2.2, add_zero, hexQ_split, hi1]
          push_cast; ring
        rw [hqE]
        have hsq := sq_sub_even_ge_neg_three_quarters (b₁ + a₁ / 2) k q.2 hk_dist
        nlinarith
      · have hi2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (show 2 ≤ q.1 by omega)
        have hqE : (3 / 4 : ℝ) * (2 - a₁) ^ 2 ≤ evenEnergy m q a₁ b₁ := by
          unfold evenEnergy; rw [hexQ_split]
          nlinarith [evenBdyBump_nonneg m q.1 q.2, sq_nonneg ((q.2 : ℝ) - b₁ + ((q.1 : ℝ) - a₁) / 2)]
        have hk_sq : (((2 * k : ℕ) : ℝ) - (b₁ + a₁ / 2)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (((2 * k : ℕ) : ℝ) - (b₁ + a₁ / 2))]
        nlinarith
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
          rw [h1] at h2; nlinarith [exp_16_10_gt, Real.exp_pos (-8 * (3 / 4))]
        linarith [Real.exp_lt_exp.mp hlt]
      have hD_le_63 : D ≤ 63 / 100 := by
        dsimp only [D]; nlinarith [sq_nonneg (pa - 3 / 4)]
      have hnab_le : na + nb ≤ -(52 / 100 : ℝ) := by
        have hsum_n : na + nb = (3 * pc - 1) / (3 * D) := by
          dsimp only [na, nb]; rw [← add_div]; congr 1; linarith
        rw [hsum_n, div_le_iff₀ (by linarith)]; linarith
      have ha1_lt : a₁ < 1 / 4 := by dsimp only [a₁]; linarith
      have hb1_lt : b₁ < 26 / 25 := by
        have hnb_ub : nb < 20 / 100 := by
          dsimp only [nb]; rw [div_lt_iff₀ (by linarith)]; linarith
        dsimp only [b₁]; linarith
      have hab1_lt : a₁ + b₁ < 7 / 10 := by dsimp only [a₁, b₁]; linarith
      have hdot0 : pa * ((0 : ℕ) : ℝ) + pb * ((0 : ℕ) : ℝ) +
          pc * ((m : ℝ) - (0 : ℕ) - (0 : ℕ)) ≤ 9 / 10 := by
        simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero]; linarith
      refine ⟨(0, 0), (hmem_even0 0 (Nat.zero_le m)).1, (hmem_even0 0 (Nat.zero_le m)).2, hdot0,
        fun q hq hqneg ↦ ?_⟩
      have hint := evenSupport_interior_of_sign_neg heven hq hqneg
      have hdiff : evenEnergy m q a₁ b₁ - evenEnergy m (0, 0) a₁ b₁ =
          (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) -
          (2 * (q.1 : ℝ) + (q.2 : ℝ)) * a₁ - ((q.1 : ℝ) + 2 * (q.2 : ℝ)) * b₁ - 1 / 4 := by
        unfold evenEnergy evenBdyBump
        rw [if_pos (Or.inl rfl), evenBdyBump_interior hint.1 hint.2.1 hint.2.2]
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
          rw [this]; nlinarith
        have hquad : (1 / 5 : ℝ) ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) -
            (95 / 100 : ℝ) * (q.1 : ℝ) - (174 / 100 : ℝ) * (q.2 : ℝ) - 1 / 4 := by
          by_cases hj2 : (2 : ℝ) ≤ (q.2 : ℝ)
          · nlinarith
          · have hi2 : (2 : ℝ) ≤ (q.1 : ℝ) := by linarith
            nlinarith
        linarith
  -- Part 3: `bad_opp_gap ≥ 1/20` on `s ∈ [0, 27/20]`.
  have hPart3 : ∀ s ∈ Set.Icc (0 : ℝ) (27 / 20),
      ∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
        ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
          9 / 10 < pa * (q.1 : ℝ) + pb * (q.2 : ℝ) + pc * ((m : ℝ) - q.1 - q.2) →
          evenEnergy m qo (a₀ + s * na) (b₀ + s * nb) + 1 / 20 ≤
            evenEnergy m q (a₀ + s * na) (b₀ + s * nb) := by
    intro s hs
    set a := a₀ + s * na
    set b := b₀ + s * nb
    have ha_le : a ≤ a₀ := by dsimp only [a]; nlinarith [hs.1]
    have ha_gt : -(53 / 100 : ℝ) < a := by dsimp only [a]; nlinarith [hs.1, hs.2]
    have hb_ge : (11 / 20 : ℝ) - 27 / 20 * (4 / 5) < b := by
      have hnb_ge : -(4 / 5 : ℝ) < nb := by
        dsimp only [nb, D]; rw [lt_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg (pb - 5 / 8), sq_nonneg pa, sq_nonneg pc]
      dsimp only [b]; nlinarith [hs.1, hs.2]
    have hu_hi : b + a / 2 ≤ (m : ℝ) := by
      have hnb_ub : nb < 69 / 100 := by
        dsimp only [nb]; rw [div_lt_iff₀ (by linarith)]; linarith
      dsimp only [a, b]; linarith [hs.1, hs.2]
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
        subst hk0; simp
      · push Not at hu_neg
        have hmax : max (0 : ℝ) (b + a / 2) = b + a / 2 := max_eq_right hu_neg
        rw [hmax] at hk_dist
        rw [← sq_abs]; nlinarith [abs_nonneg (((2 * k : ℕ) : ℝ) - (b + a / 2))]
    -- In fact if `b + a/2 < 0`, `k = 0` and witness `(0, 0)` has `((0 - u)^2) = u^2`,
    -- and for any `q = (0, j)` with `j ≥ 2`, `(j - u)^2 - u^2 = j^2 - 2 j u ≥ 4`.
    refine ⟨(0, 2 * k), (hmem_even0 k hk_le).1, (hmem_even0 k hk_le).2, fun q hq hq1 hbad ↦ ?_⟩
    have hq_even : Even q.1 ∧ Even q.2 := by
      unfold evenViroSign at hq1; split_ifs at hq1 with h
      · exact h
      · norm_num at hq1
    by_cases hq0 : q.1 = 0
    · -- `q = (0, j)` with `j` even and `pb * j + pc * (m - j) > 9/10`.
      have hpb_j : (89 / 100 : ℝ) < pb * (q.2 : ℝ) := by
        have hpc_le : pc * ((m : ℝ) - (q.1 : ℝ) - (q.2 : ℝ)) ≤ pc * (m : ℝ) := by
          have : (m : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) ≤ (m : ℝ) := by positivity
          nlinarith
        rw [hq0] at hbad hpc_le; simp only [Nat.cast_zero, mul_zero, zero_add] at hbad
        linarith
      have hqj2 : (2 : ℝ) ≤ (q.2 : ℝ) := by
        rcases hq_even.2 with ⟨t, ht⟩
        have hne0 : q.2 ≠ 0 := by intro h0; rw [h0] at hpb_j; simp at hpb_j; linarith
        exact_mod_cast (show 2 ≤ q.2 by omega)
      have hqE : evenEnergy m q a b =
          (3 / 4 : ℝ) * a ^ 2 + ((q.2 : ℝ) - (b + a / 2)) ^ 2 + 1 / 4 := by
        unfold evenEnergy evenBdyBump; rw [if_pos (Or.inl hq0), hexQ_split, hq0]; push_cast; ring
      rw [hE_0 k a b, hqE]
      by_cases hu_neg : b + a / 2 < 0
      · rw [if_pos hu_neg] at hk_sq_le
        nlinarith
      · push Not at hu_neg
        rw [if_neg (not_lt_of_ge hu_neg)] at hk_sq_le
        by_cases hb0_sm : b₀ ≤ 17 / 20
        · by_cases hqj_eq2 : q.2 = 2
          · have hpb_gt445 : (445 / 1000 : ℝ) < pb := by rw [hqj_eq2] at hpb_j; push_cast at hpb_j; linarith
            have hnb_neg : nb < 0 := by
              dsimp only [nb]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
            have hb_le_b0 : b ≤ b₀ := by dsimp only [b]; nlinarith [hs.1]
            have hb0_lt65 : b₀ < 65 / 100 := by
              have hlt : Real.exp (-8 * (65 / 100)) < Real.exp (-8 * b₀) := by
                have h1 : Real.exp (-22 / 5) = Real.exp (8 / 10) * Real.exp (-8 * (65 / 100)) := by
                  rw [← Real.exp_add]; congr 1; norm_num
                have h2 : (445 / 1000 : ℝ) * Real.exp (-22 / 5) < Real.exp (-8 * b₀) := by
                  dsimp only [pb] at hpb_gt445; unfold outerTarget at hpb_gt445
                  rwa [lt_div_iff₀ (Real.exp_pos _)] at hpb_gt445
                have h3 : (225 / 100 : ℝ) < Real.exp (8 / 10) := by
                  have hpow := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 8 / 10) 16 (by norm_num)
                  have hnum : (225 / 100 : ℝ) < (1 + (8 / 10 : ℝ) / (16 : ℕ)) ^ 16 := by norm_num
                  linarith
                rw [h1] at h2; nlinarith [Real.exp_pos (-8 * (65 / 100))]
              linarith [Real.exp_lt_exp.mp hlt]
            have hu_lt : b + a / 2 < 97 / 100 := by linarith
            -- Since `0 ≤ u < 0.97`, closest even integer `2k` to `u` is `0`!
            have hk0 : k = 0 := by
              rw [max_eq_right hu_neg] at hk_dist
              have h2k_lt : ((2 * k : ℕ) : ℝ) < 197 / 100 := by linarith [(abs_le.mp hk_dist).2]
              have : 2 * k < 2 := by exact_mod_cast (by linarith : ((2 * k : ℕ) : ℝ) < (2 : ℕ))
              omega
            subst hk0; rw [hqj_eq2]; push_cast; nlinarith
          · have hqj4 : (4 : ℝ) ≤ (q.2 : ℝ) := by
              rcases hq_even.2 with ⟨t, ht⟩; exact_mod_cast (show 4 ≤ q.2 by omega)
            have hnb_ub : nb < 69 / 100 := by
              dsimp only [nb]; rw [div_lt_iff₀ (by linarith)]; linarith
            have hu_ub : b + a / 2 < 211 / 100 := by dsimp only [b]; linarith [hs.2]
            nlinarith
        · push Not at hb0_sm
          have hpb_exp : pb = (Real.exp (8 * (b₀ - 11 / 20)))⁻¹ := by
            dsimp only [pb]; unfold outerTarget; rw [← Real.exp_sub, ← Real.exp_neg]; congr 1; ring
          have h1 : 11 * (1 + 8 * (b₀ - 17 / 20)) < Real.exp (8 * (b₀ - 11 / 20)) := by
            have hsp : Real.exp (8 * (b₀ - 11 / 20)) =
                Real.exp (24 / 10) * Real.exp (8 * (b₀ - 17 / 20)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hsp]
            have h2 := Real.add_one_le_exp (8 * (b₀ - 17 / 20))
            nlinarith [exp_24_10_gt]
          have hqj_gt : (89 / 100 : ℝ) * (11 * (1 + 8 * (b₀ - 17 / 20))) < (q.2 : ℝ) := by
            rw [hpb_exp, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)] at hpb_j
            nlinarith
          have hnb_ub : nb < 69 / 100 := by
            dsimp only [nb]; rw [div_lt_iff₀ (by linarith)]; linarith
          have hu_ub : b + a / 2 < b₀ + 126 / 100 := by dsimp only [b]; linarith [hs.2]
          nlinarith
    · -- `q.1 ≥ 2` (even).
      have hqi2 : (2 : ℝ) ≤ (q.1 : ℝ) := by
        rcases hq_even.1 with ⟨t, ht⟩; exact_mod_cast (show 2 ≤ q.1 by omega)
      rw [hE_0 k a b]
      by_cases ha_le55 : a ≤ 11 / 20
      · have hqE : (3 / 4 : ℝ) * (2 - a) ^ 2 ≤ evenEnergy m q a b := by
          unfold evenEnergy; rw [hexQ_split]
          nlinarith [evenBdyBump_nonneg m q.1 q.2, sq_nonneg ((q.2 : ℝ) - b + ((q.1 : ℝ) - a) / 2)]
        by_cases hu_neg : b + a / 2 < 0
        · rw [if_pos hu_neg] at hk_sq_le
          -- When `u < 0`, `q.2 - b + (q.1 - a)/2 = q.2 + q.1/2 - u ≥ 1 - u > -u`!
          have hqE2 : (3 / 4 : ℝ) * (2 - a) ^ 2 + (1 - (b + a / 2)) ^ 2 ≤ evenEnergy m q a b := by
            unfold evenEnergy; rw [hexQ_split]
            have h1 : (1 : ℝ) - (b + a / 2) ≤ (q.2 : ℝ) - b + ((q.1 : ℝ) - a) / 2 := by
              have : (0 : ℝ) ≤ (q.2 : ℝ) := by positivity
              linarith
            nlinarith [evenBdyBump_nonneg m q.1 q.2]
          nlinarith
        · push Not at hu_neg
          rw [if_neg (not_lt_of_ge hu_neg)] at hk_sq_le
          nlinarith
      · push Not at ha_le55
        -- Here `11/20 < a ≤ a₀ < 16/25`, so `s < 3/10`.
        have hs_lt310 : s < 3 / 10 := by dsimp only [a] at ha_le55; nlinarith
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
              rw [h1] at h2; nlinarith [Real.exp_pos (-8 * (564 / 1000))]
            linarith [Real.exp_lt_exp.mp hlt]
          have ha_lt564 : a < 564 / 1000 := by linarith
          have hu_nn : (0 : ℝ) ≤ b + a / 2 := by
            have hnb_nn : 0 ≤ nb := by dsimp only [nb]; exact div_nonneg (by linarith) (by linarith)
            dsimp only [b]; nlinarith [hs.1]
          rw [if_neg (not_lt_of_ge hu_nn)] at hk_sq_le
          have hqE : (3 / 4 : ℝ) * (2 - a) ^ 2 ≤ evenEnergy m q a b := by
            unfold evenEnergy; rw [hexQ_split]
            nlinarith [evenBdyBump_nonneg m q.1 q.2, sq_nonneg ((q.2 : ℝ) - b + ((q.1 : ℝ) - a) / 2)]
          nlinarith
        · push Not at hpa910
          -- `pa < 9/10` and `s < 3/10`, so `pb > 99/1000`, `b₀ < 865/1000`, `b < 1075/1000`, `u ∈ (0, 1.40)`.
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
              rw [h1] at h2; nlinarith [Real.exp_pos (-8 * (865 / 1000))]
            linarith [Real.exp_lt_exp.mp hlt]
          have hnb_ub : nb < 69 / 100 := by
            dsimp only [nb]; rw [div_lt_iff₀ (by linarith)]; linarith
          have hb_lt : b < 1075 / 1000 := by dsimp only [b]; nlinarith [hs.1]
          have hb_gt : (3 / 10 : ℝ) < b := by
            have hnb_ge : -(4 / 5 : ℝ) < nb := by
              dsimp only [nb, D]; rw [lt_div_iff₀ (by linarith)]
              nlinarith [sq_nonneg (pb - 5 / 8), sq_nonneg pa, sq_nonneg pc]
            dsimp only [b]; nlinarith [hs.1]
          have hu_pos : (0 : ℝ) < b + a / 2 := by linarith
          have hu_lt : b + a / 2 < 14 / 10 := by linarith
          -- Note `k` minimizes `|2k - u|` so `k = 0` if `u ≤ 1` and `k = 1` if `u > 1` (or `|2k - u| ≤ 1`).
          have hwk_le0 : (((2 * k : ℕ) : ℝ) - (b + a / 2)) ^ 2 ≤ (0 - (b + a / 2)) ^ 2 ∨
              (((2 * k : ℕ) : ℝ) - (b + a / 2)) ^ 2 ≤ (2 - (b + a / 2)) ^ 2 := by
            rw [max_eq_right (le_of_lt hu_pos)] at hk_dist
            by_cases hk0 : k = 0
            · left; rw [hk0]; simp
            · by_cases hk1 : k = 1
              · right; rw [hk1]; norm_num
              · exfalso
                have hk2 : (4 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * k by omega)
                linarith [(abs_le.mp hk_dist).2]
          by_cases hqj0 : q.2 = 0
          · -- `q = (q.1, 0)` has `bump = 1/4`!
            have hqE : evenEnergy m q a b =
                (3 / 4 : ℝ) * ((q.1 : ℝ) - a) ^ 2 + (-b + ((q.1 : ℝ) - a) / 2) ^ 2 + 1 / 4 := by
              unfold evenEnergy evenBdyBump
              rw [if_pos (Or.inr (Or.inl hqj0)), hexQ_split, hqj0]; push_cast; ring
            rw [hqE]
            by_cases hqi_eq2 : q.1 = 2
            · rw [hqi_eq2]; push_cast
              -- If `u ≤ 1`, `k = 0`; if `u > 1`, `k = 1`!
              by_cases hu1 : b + a / 2 ≤ 1
              · have hk0 : k = 0 := by
                  rw [max_eq_right (le_of_lt hu_pos)] at hk_dist
                  by_cases h : k = 0
                  · exact h
                  · have hk2 : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * k by omega)
                    have hlt : b + a / 2 < 1 ∨ b + a / 2 = 1 := lt_or_eq_of_le hu1
                    rcases hlt with hlt | heq
                    · linarith [(abs_le.mp hk_dist).2]
                    · -- If `u = 1`, `|2k - 1| ≤ 1` allows `k = 0` or `k = 1`, both give `(2k - u)^2 = 1 = u^2`!
                      exfalso; exact h (by
                        have : (2 * k : ℕ) ≤ 2 := by
                          exact_mod_cast (by linarith [(abs_le.mp hk_dist).2] : ((2 * k : ℕ) : ℝ) ≤ (2 : ℕ))
                        omega)
                by_cases hkeq : (((2 * k : ℕ) : ℝ) - (b + a / 2)) ^ 2 = (b + a / 2) ^ 2
                · rw [hkeq]; nlinarith
                · rw [hk0]; push_cast; nlinarith
              · push Not at hu1
                have hk1 : k = 1 := by
                  rw [max_eq_right (le_of_lt hu_pos)] at hk_dist
                  have h1 : ((2 * k : ℕ) : ℝ) > 0 := by linarith [(abs_le.mp hk_dist).1]
                  have h2 : ((2 * k : ℕ) : ℝ) < 24 / 10 := by linarith [(abs_le.mp hk_dist).2]
                  have h1n : 0 < 2 * k := by exact_mod_cast h1
                  have h2n : 2 * k < 3 := by exact_mod_cast (by linarith : ((2 * k : ℕ) : ℝ) < (3 : ℕ))
                  omega
                rw [hk1]; push_cast; nlinarith
            · have hqi4 : (4 : ℝ) ≤ (q.1 : ℝ) := by
                rcases hq_even.1 with ⟨t, ht⟩; exact_mod_cast (show 4 ≤ q.1 by omega)
              rw [if_neg (not_lt_of_ge (le_of_lt hu_pos))] at hk_sq_le
              nlinarith
          · have hqj2 : (2 : ℝ) ≤ (q.2 : ℝ) := by
              rcases hq_even.2 with ⟨t, ht⟩; exact_mod_cast (show 2 ≤ q.2 by omega)
            rw [if_neg (not_lt_of_ge (le_of_lt hu_pos))] at hk_sq_le
            have hqE : (3 / 4 : ℝ) * (2 - a) ^ 2 + (3 - (b + a / 2)) ^ 2 ≤ evenEnergy m q a b := by
              unfold evenEnergy; rw [hexQ_split]
              have h1 : 3 - (b + a / 2) ≤ (q.2 : ℝ) - b + ((q.1 : ℝ) - a) / 2 := by linarith
              nlinarith [evenBdyBump_nonneg m q.1 q.2]
            nlinarith
  exact ⟨hPart1, hPart2, hPart3⟩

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
    rw [hc_eq, hD_eq] at h1 h2 h3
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
    rw [hc_eq, hD_eq] at h1 h2 h3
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
  · exact hswap12 a₀ b₀ (hcyc b₀ a₀ hphi_ba (hord_at a₀ c₀ (by linarith) (by linarith) hphi_ac))
  · exact hcyc a₀ b₀ hphi (hcyc b₀ c₀ hphi_bc (hord_at c₀ a₀ hca (by linarith) hphi_ca))
  · exact hswap12 a₀ b₀ (hord_at b₀ a₀ hba (by linarith) hphi_ba)
  · exact hcyc a₀ b₀ hphi (hord_at b₀ c₀ hbc (by linarith) hphi_bc)
  · exact hswap12 a₀ b₀ (hord_at b₀ a₀ hba (by linarith) hphi_ba)
  · exact hcyc a₀ b₀ hphi (hswap12 b₀ c₀ (hord_at c₀ b₀ hcb (by linarith) hphi_cb))

/-! ## 5. Construction of the Outer `SmoothOval` in Q1 -/

private lemma eval_evenViroPoly_split (m : ℕ) (L : ℝ) :
    let S_opp := (evenSupport m).filter (fun q ↦ evenViroSign q.1 q.2 = 1)
    let S_same := (evenSupport m).filter (fun q ↦ evenViroSign q.1 q.2 = -1)
    let f_opp : MvPolynomial (Fin 2) ℝ :=
      ∑ q ∈ S_opp, C (Real.exp (-L * evenQMod m q.1 q.2)) * (X 0) ^ q.1 * (X 1) ^ q.2
    let f_same : MvPolynomial (Fin 2) ℝ :=
      ∑ q ∈ S_same, C (Real.exp (-L * evenQMod m q.1 q.2)) * (X 0) ^ q.1 * (X 1) ^ q.2
    evenViroPoly m L = f_opp - f_same := by
  intro S_opp S_same f_opp f_same
  unfold evenViroPoly
  have hpart : evenSupport m = S_opp ∪ S_same := by
    ext q; simp only [S_opp, S_same, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      unfold evenViroSign; split_ifs with h
      · exact Or.inl ⟨hq, rfl⟩
      · exact Or.inr ⟨hq, rfl⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj : Disjoint S_opp S_same := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S_opp, S_same, Finset.mem_filter] at h1 h2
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
    simp only [map_pow, eval_X, Matrix.cons_val_one, Matrix.head_cons]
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
          pderiv_X_self, map_pow, eval_X, map_one, Matrix.cons_val_one, Matrix.head_cons]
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
    congr 1; unfold evenQMod evenEnergy; linear_combination L * hexQ_complete_square (q.1 : ℝ) (q.2 : ℝ) α β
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

set_option maxHeartbeats 3200000 in
-- Full outer-collar implicit curve, isolating open set, and signed-area construction
/-- **Main Outer-Oval Theorem**: for every even `m ≥ 4` and `L ≥ 200 * (1000 * (m + 1)^3 + 1)`,
`evenViroPoly m L` carries a `SmoothOval` in the first quadrant `(0, ∞)²` isolated by
`W = {q ∈ (0, ∞)² | outerTarget < phiTri m (hexLogInv L q.1 q.2)}`. -/
theorem evenViroPoly_outer_oval {m : ℕ} (hm : 4 ≤ m) (heven : Even m) {L : ℝ}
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
  let B : OuterCollarBase m := buildOuterCollarBase hm
  let f := evenViroPoly m L
  let S_opp := (evenSupport m).filter (fun q ↦ evenViroSign q.1 q.2 = 1)
  let S_same := (evenSupport m).filter (fun q ↦ evenViroSign q.1 q.2 = -1)
  let f_opp : MvPolynomial (Fin 2) ℝ :=
    ∑ q ∈ S_opp, C (Real.exp (-L * evenQMod m q.1 q.2)) * (X 0) ^ q.1 * (X 1) ^ q.2
  let f_same : MvPolynomial (Fin 2) ℝ :=
    ∑ q ∈ S_same, C (Real.exp (-L * evenQMod m q.1 q.2)) * (X 0) ^ q.1 * (X 1) ^ q.2
  have hf_eq : f = f_opp - f_same := eval_evenViroPoly_split m L
  have hS_opp_card : (S_opp.card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (evenSupport_card_le m)
  have hS_same_card : (S_same.card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (evenSupport_card_le m)
  let Ψ : ℝ → ℝ → ℝ × ℝ := fun θ s ↦
    hexLogMap 1 1 L (collarA₀ B θ + s * collarNa B θ) (collarB₀ B θ + s * collarNb B θ)
  let A : ℝ → ℝ → ℝ := fun θ s ↦ MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] f_opp
  let Bk : ℝ → ℝ → ℝ := fun θ s ↦ MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] f_same
  let A_s : ℝ → ℝ → ℝ := fun θ s ↦
    MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] (pderiv 0 f_opp) *
      ((Ψ θ s).1 * (L * (2 * collarNa B θ + collarNb B θ))) +
    MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] (pderiv 1 f_opp) *
      ((Ψ θ s).2 * (L * (collarNa B θ + 2 * collarNb B θ)))
  let B_s : ℝ → ℝ → ℝ := fun θ s ↦
    MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] (pderiv 0 f_same) *
      ((Ψ θ s).1 * (L * (2 * collarNa B θ + collarNb B θ))) +
    MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] (pderiv 1 f_same) *
      ((Ψ θ s).2 * (L * (collarNa B θ + 2 * collarNb B θ)))
  let A_θ : ℝ → ℝ → ℝ := fun θ s ↦
    MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] (pderiv 0 f_opp) *
      ((Ψ θ s).1 * (L * (2 * (collarA₀' B θ + s * collarNa' B θ) +
        (collarB₀' B θ + s * collarNb' B θ)))) +
    MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] (pderiv 1 f_opp) *
      ((Ψ θ s).2 * (L * ((collarA₀' B θ + s * collarNa' B θ) +
        2 * (collarB₀' B θ + s * collarNb' B θ))))
  let B_θ : ℝ → ℝ → ℝ := fun θ s ↦
    MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] (pderiv 0 f_same) *
      ((Ψ θ s).1 * (L * (2 * (collarA₀' B θ + s * collarNa' B θ) +
        (collarB₀' B θ + s * collarNb' B θ)))) +
    MvPolynomial.eval ![(Ψ θ s).1, (Ψ θ s).2] (pderiv 1 f_same) *
      ((Ψ θ s).2 * (L * ((collarA₀' B θ + s * collarNa' B θ) +
        2 * (collarB₀' B θ + s * collarNb' B θ))))
  let φ : ℝ → ℝ → ℝ := fun θ s ↦ A θ s / Bk θ s - 1
  let φ_s : ℝ → ℝ → ℝ := fun θ s ↦ (A_s θ s * Bk θ s - A θ s * B_s θ s) / (Bk θ s) ^ 2
  let φ_θ : ℝ → ℝ → ℝ := fun θ s ↦ (A_θ θ s * Bk θ s - A θ s * B_θ θ s) / (Bk θ s) ^ 2
  have hB_pos : ∀ θ s, 0 < Bk θ s := fun θ s ↦ by
    dsimp only [Bk, Ψ]; rw [eval_posSum_hexLogMap11]
    apply mul_pos (Real.exp_pos _)
    have h11 : (1, 1) ∈ S_same := Finset.mem_filter.mpr
      ⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨le_rfl, le_rfl, by omega⟩),
       by unfold evenViroSign; rw [if_neg]; rintro ⟨h, _⟩; exact Nat.not_even_one h⟩
    exact Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨(1, 1), h11⟩
  have hB_ne : ∀ θ s, Bk θ s ≠ 0 := fun θ s ↦ ne_of_gt (hB_pos θ s)
  -- Sign at `s = 0`: `A θ 0 < Bk θ 0`.
  have hneg0 : ∀ θ, A θ 0 < Bk θ 0 := fun θ ↦ by
    obtain ⟨⟨qs, hqs, hqss, hle⟩, _, _⟩ := outer_collar_gaps hm heven B θ
    dsimp only [A, Bk, Ψ]; simp only [zero_mul, add_zero]
    rw [eval_posSum_hexLogMap11, eval_posSum_hexLogMap11]
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    have hqs_mem : qs ∈ S_same := Finset.mem_filter.mpr ⟨hqs, hqss⟩
    have hsum_same : Real.exp (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)) ≤
        ∑ q ∈ S_same, Real.exp (-L * evenEnergy m q (collarA₀ B θ) (collarB₀ B θ)) :=
      Finset.single_le_sum (f := fun q ↦ Real.exp (-L * evenEnergy m q (collarA₀ B θ) (collarB₀ B θ)))
        (fun q _ ↦ (Real.exp_pos _).le) hqs_mem
    have hsum_opp : ∑ q ∈ S_opp, Real.exp (-L * evenEnergy m q (collarA₀ B θ) (collarB₀ B θ)) ≤
        (S_opp.card : ℝ) * Real.exp (-L * (evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ) + 3 / 40)) := by
      calc ∑ q ∈ S_opp, _ ≤ ∑ _q ∈ S_opp,
            Real.exp (-L * (evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ) + 3 / 40)) :=
            Finset.sum_le_sum fun q hq ↦ Real.exp_le_exp.mpr
              (by nlinarith [hle q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2])
        _ = _ := by simp
    have hfac : Real.exp (-L * (evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ) + 3 / 40)) ≤
        Real.exp (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)) * Real.exp (-(L / 20)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hsm : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) < 1 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; nlinarith [hL_20]
    nlinarith [Real.exp_pos (-L * evenEnergy m qs (collarA₀ B θ) (collarB₀ B θ)), Real.exp_pos (-(L / 20))]
  -- Sign for ALL `s ≥ 27/20`: `Bk θ s < A θ s`!
  have hpos_ge : ∀ θ s, (27 / 20 : ℝ) ≤ s → Bk θ s < A θ s := fun θ s hs ↦ by
    obtain ⟨_, ⟨qo, hqo, hqos, hdot, hle⟩, _⟩ := outer_collar_gaps hm heven B θ
    dsimp only [A, Bk, Ψ]
    rw [eval_posSum_hexLogMap11, eval_posSum_hexLogMap11]
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    have hqo_mem : qo ∈ S_opp := Finset.mem_filter.mpr ⟨hqo, hqos⟩
    have hsum_opp : Real.exp (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
          (collarB₀ B θ + s * collarNb B θ)) ≤
        ∑ q ∈ S_opp, Real.exp (-L * evenEnergy m q (collarA₀ B θ + s * collarNa B θ)
          (collarB₀ B θ + s * collarNb B θ)) :=
      Finset.single_le_sum (f := fun q ↦ Real.exp (-L * evenEnergy m q
        (collarA₀ B θ + s * collarNa B θ) (collarB₀ B θ + s * collarNb B θ)))
        (fun q _ ↦ (Real.exp_pos _).le) hqo_mem
    have hstep : ∀ q ∈ S_same,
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
    have hsum_same : ∑ q ∈ S_same, Real.exp (-L * evenEnergy m q (collarA₀ B θ + s * collarNa B θ)
          (collarB₀ B θ + s * collarNb B θ)) ≤
        (S_same.card : ℝ) * Real.exp (-L * (evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
          (collarB₀ B θ + s * collarNb B θ) + 1 / 5)) := by
      calc ∑ q ∈ S_same, _ ≤ ∑ _q ∈ S_same,
            Real.exp (-L * (evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
              (collarB₀ B θ + s * collarNb B θ) + 1 / 5)) :=
            Finset.sum_le_sum fun q hq ↦ Real.exp_le_exp.mpr (by nlinarith [hstep q hq])
        _ = _ := by simp
    have hfac : Real.exp (-L * (evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
          (collarB₀ B θ + s * collarNb B θ) + 1 / 5)) ≤
        Real.exp (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
          (collarB₀ B θ + s * collarNb B θ)) * Real.exp (-(L / 20)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hsm : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) < 1 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; nlinarith [hL_20]
    nlinarith [Real.exp_pos (-L * evenEnergy m qo (collarA₀ B θ + s * collarNa B θ)
      (collarB₀ B θ + s * collarNb B θ)), Real.exp_pos (-(L / 20))]
  -- Strictly positive `s`-derivative of `φ` on `[0, 27/20]`.
  have hderiv_pos : ∀ θ, ∀ s ∈ Set.Icc (0 : ℝ) (27 / 20),
      0 < A_s θ s * Bk θ s - A θ s * B_s θ s := fun θ s hs ↦ by
    obtain ⟨_, _, hbad_gap⟩ := outer_collar_gaps hm heven B θ
    obtain ⟨qo, hqo, hqos, hle⟩ := hbad_gap s hs
    set α := collarA₀ B θ + s * collarNa B θ
    set β := collarB₀ B θ + s * collarNb B θ
    dsimp only [A, Bk, A_s, B_s, Ψ]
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
        (L * Real.exp (L * hexQ α β) * ∑ q ∈ S_opp,
          hexInner (q.1 : ℝ) (q.2 : ℝ) (collarNa B θ) (collarNb B θ) * w q) *
        (Real.exp (L * hexQ α β) * ∑ q' ∈ S_same, w q') -
        (Real.exp (L * hexQ α β) * ∑ q ∈ S_opp, w q) *
        (L * Real.exp (L * hexQ α β) * ∑ q' ∈ S_same,
          hexInner (q'.1 : ℝ) (q'.2 : ℝ) (collarNa B θ) (collarNb B θ) * w q') =
        (L * Real.exp (L * hexQ α β) ^ 2 / collarDen B θ) *
          ((∑ q ∈ S_opp, w q) * (∑ q' ∈ S_same, dotP q' * w q') -
           (∑ q ∈ S_opp, dotP q * w q) * (∑ q' ∈ S_same, w q')) := by
      simp_rw [hIn_dot, sub_div, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        div_mul_eq_mul_div, ← Finset.sum_div]
      have hDne : collarDen B θ ≠ 0 := ne_of_gt (collarDen_pos B θ)
      field_simp [hDne]; ring
    rw [hfac]
    apply mul_pos (div_pos (mul_pos hL (sq_pos_of_pos (Real.exp_pos _))) (collarDen_pos B θ))
    have hsame_ge : ∑ q' ∈ S_same, w q' ≤ ∑ q' ∈ S_same, dotP q' * w q' := by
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
    have hopp_le : ∑ q ∈ S_opp, dotP q * w q < (95 / 100 : ℝ) * ∑ q ∈ S_opp, w q := by
      have hqo_mem : qo ∈ S_opp := Finset.mem_filter.mpr ⟨hqo, hqos⟩
      have hwo_le : w qo ≤ ∑ q ∈ S_opp, w q :=
        Finset.single_le_sum (f := w) (fun q _ ↦ (Real.exp_pos _).le) hqo_mem
      have hsum_le : ∑ q ∈ S_opp, (dotP q - 9 / 10) * w q ≤
          (S_opp.card : ℝ) * ((m : ℝ) * (w qo * Real.exp (-(L / 20)))) := by
        calc ∑ q ∈ S_opp, (dotP q - 9 / 10) * w q
            ≤ ∑ _q ∈ S_opp, ((m : ℝ) * (w qo * Real.exp (-(L / 20)))) := by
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
                  have h3 : (m : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) ≤ (m : ℝ) := by positivity
                  dsimp only [dotP]
                  nlinarith [collarP_sum B θ, collarPa_pos B θ, collarPb_pos B θ, collarPc_pos B θ]
                exact mul_le_mul hdot_le hw_le (Real.exp_pos _).le (by positivity)
          _ = _ := by simp
      have hsmall : (S_opp.card : ℝ) * (m : ℝ) * Real.exp (-(L / 20)) < 1 / 20 := by
        have h1 : (S_opp.card : ℝ) * (m : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith
        rw [Real.exp_neg]
        have h2 : 20 * ((m : ℝ) + 1) ^ 3 * (Real.exp (L / 20))⁻¹ < 1 := by
          rw [mul_inv_lt_iff₀ (Real.exp_pos _)]; linarith [hL_20]
        nlinarith [Real.exp_pos (L / 20)]
      have hsplit : ∑ q ∈ S_opp, (dotP q - 9 / 10) * w q =
          (∑ q ∈ S_opp, dotP q * w q) - (9 / 10 : ℝ) * ∑ q ∈ S_opp, w q := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsplit] at hsum_le
      have hwo_pos : 0 < w qo := Real.exp_pos _
      nlinarith
    have hSp_pos : 0 < ∑ q ∈ S_opp, w q := by
      have hqo_mem : qo ∈ S_opp := Finset.mem_filter.mpr ⟨hqo, hqos⟩
      exact Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨qo, hqo_mem⟩
    have hSm_pos : 0 < ∑ q' ∈ S_same, w q' := by
      have h11 : (1, 1) ∈ S_same := Finset.mem_filter.mpr
        ⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨le_rfl, le_rfl, by omega⟩),
         by unfold evenViroSign; rw [if_neg]; rintro ⟨h, _⟩; exact Nat.not_even_one h⟩
      exact Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨(1, 1), h11⟩
    nlinarith
  -- Continuity and partial derivatives of `φ(θ, s)` (same 1D IFT pattern as `smoothOval_of_hexStar_ratio`).
  have hr₀_c : Continuous B.r₀ := continuous_iff_continuousAt.mpr fun θ ↦ (B.hr₀_deriv θ).continuousAt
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
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.sub ha₀_c).sub hb₀_c))).div_const
      outerTarget
  have hD_c : Continuous (collarDen B) := ((hpa_c.pow 2).add (hpb_c.pow 2)).add (hpc_c.pow 2)
  have hna_c : Continuous (collarNa B) :=
    (continuous_const.sub (continuous_const.mul hpa_c)).div (continuous_const.mul hD_c)
      (fun θ ↦ ne_of_gt (by linarith [collarDen_pos B θ]))
  have hnb_c : Continuous (collarNb B) :=
    (continuous_const.sub (continuous_const.mul hpb_c)).div (continuous_const.mul hD_c)
      (fun θ ↦ ne_of_gt (by linarith [collarDen_pos B θ]))
  have hna'_c : Continuous (collarNa' B) := by
    have hpa' := (continuous_const.mul hpa_c).mul ha₀'_c
    have hpb' := (continuous_const.mul hpb_c).mul hb₀'_c
    have hpc' := (continuous_const.mul hpc_c).mul (ha₀'_c.add hb₀'_c).neg
    have hD' := (((continuous_const.mul hpa_c).mul hpa').add ((continuous_const.mul hpb_c).mul hpb')).add
      ((continuous_const.mul hpc_c).mul hpc')
    exact (((continuous_const.mul hpa').mul (continuous_const.mul hD_c)).sub
      ((continuous_const.sub (continuous_const.mul hpa_c)).mul (continuous_const.mul hD'))).div
      ((continuous_const.mul hD_c).pow 2) (fun θ ↦ pow_ne_zero 2 (ne_of_gt (by linarith [collarDen_pos B θ])))
  have hnb'_c : Continuous (collarNb' B) := by
    have hpa' := (continuous_const.mul hpa_c).mul ha₀'_c
    have hpb' := (continuous_const.mul hpb_c).mul hb₀'_c
    have hpc' := (continuous_const.mul hpc_c).mul (ha₀'_c.add hb₀'_c).neg
    have hD' := (((continuous_const.mul hpa_c).mul hpa').add ((continuous_const.mul hpb_c).mul hpb')).add
      ((continuous_const.mul hpc_c).mul hpc')
    exact (((continuous_const.mul hpb').mul (continuous_const.mul hD_c)).sub
      ((continuous_const.sub (continuous_const.mul hpb_c)).mul (continuous_const.mul hD'))).div
      ((continuous_const.mul hD_c).pow 2) (fun θ ↦ pow_ne_zero 2 (ne_of_gt (by linarith [collarDen_pos B θ])))
  have hΨ_cont : Continuous (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) := by
    have hα := (ha₀_c.comp continuous_fst).add (continuous_snd.mul (hna_c.comp continuous_fst))
    have hβ := (hb₀_c.comp continuous_fst).add (continuous_snd.mul (hnb_c.comp continuous_fst))
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul hα).add hβ)))).prodMk
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (hα.add (continuous_const.mul hβ)))))
  have hA_cont : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2) := (continuous_eval_mv2 f_opp).comp hΨ_cont
  have hB_cont : Continuous (fun p : ℝ × ℝ ↦ Bk p.1 p.2) := (continuous_eval_mv2 f_same).comp hΨ_cont
  have hφ_cont : Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2) :=
    (hA_cont.div hB_cont (fun p ↦ hB_ne p.1 p.2)).sub continuous_const
  have hφ_ds : ∀ θ s, HasDerivAt (fun u ↦ φ θ u) (φ_s θ s) s := fun θ s ↦ by
    have hx : HasDerivAt (fun u ↦ (Ψ θ u).1)
        ((Ψ θ s).1 * (L * (2 * collarNa B θ + collarNb B θ))) s := by
      have h1 := (((hasDerivAt_id s).mul_const (collarNa B θ)).const_add (collarA₀ B θ)).const_mul 2
      have h2 := ((hasDerivAt_id s).mul_const (collarNb B θ)).const_add (collarB₀ B θ)
      have hlin : HasDerivAt (fun u ↦ L * (2 * (collarA₀ B θ + u * collarNa B θ) +
          (collarB₀ B θ + u * collarNb B θ))) (L * (2 * collarNa B θ + collarNb B θ)) s :=
        ((h1.add h2).const_mul L).congr_deriv (by ring)
      exact (hlin.exp.const_mul (1 : ℝ)).congr_deriv (by dsimp only [Ψ, hexLogMap]; ring)
    have hy : HasDerivAt (fun u ↦ (Ψ θ u).2)
        ((Ψ θ s).2 * (L * (collarNa B θ + 2 * collarNb B θ))) s := by
      have h1 := ((hasDerivAt_id s).mul_const (collarNa B θ)).const_add (collarA₀ B θ)
      have h2 := (((hasDerivAt_id s).mul_const (collarNb B θ)).const_add (collarB₀ B θ)).const_mul 2
      have hlin : HasDerivAt (fun u ↦ L * ((collarA₀ B θ + u * collarNa B θ) +
          2 * (collarB₀ B θ + u * collarNb B θ))) (L * (collarNa B θ + 2 * collarNb B θ)) s :=
        ((h1.add h2).const_mul L).congr_deriv (by ring)
      exact (hlin.exp.const_mul (1 : ℝ)).congr_deriv (by dsimp only [Ψ, hexLogMap]; ring)
    exact ((hasDerivAt_eval_mv2 f_opp hx hy).div
      (hasDerivAt_eval_mv2 f_same hx hy) (hB_ne θ s)).sub_const 1
  have hφ_dθ : ∀ θ s, HasDerivAt (fun t ↦ φ t s) (φ_θ θ s) θ := fun θ s ↦ by
    have hαd := (collarA₀_deriv B θ).add ((collarNa_deriv B θ).const_mul s)
    have hβd := (collarB₀_deriv B θ).add ((collarNb_deriv B θ).const_mul s)
    have hx : HasDerivAt (fun t ↦ (Ψ t s).1)
        ((Ψ θ s).1 * (L * (2 * (collarA₀' B θ + s * collarNa' B θ) +
          (collarB₀' B θ + s * collarNb' B θ)))) θ :=
      ((((hαd.const_mul 2).add hβd).const_mul L).exp.const_mul (1 : ℝ)).congr_deriv
        (by dsimp only [Ψ, hexLogMap]; ring)
    have hy : HasDerivAt (fun t ↦ (Ψ t s).2)
        ((Ψ θ s).2 * (L * ((collarA₀' B θ + s * collarNa' B θ) +
          2 * (collarB₀' B θ + s * collarNb' B θ)))) θ :=
      (((hαd.add (hβd.const_mul 2)).const_mul L).exp.const_mul (1 : ℝ)).congr_deriv
        (by dsimp only [Ψ, hexLogMap]; ring)
    exact ((hasDerivAt_eval_mv2 f_opp hx hy).div
      (hasDerivAt_eval_mv2 f_same hx hy) (hB_ne θ s)).sub_const 1
  have hφs_pos : ∀ θ, ∀ s ∈ Set.Icc (0 : ℝ) (27 / 20), 0 < φ_s θ s := fun θ s hs ↦
    div_pos (hderiv_pos θ s hs) (sq_pos_of_pos (hB_pos θ s))
  have hmono : ∀ θ, StrictMonoOn (fun s ↦ φ θ s) (Set.Icc 0 (27 / 20)) := fun θ ↦ by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (27 / 20))
    · exact (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    · intro s hs; rw [interior_Icc] at hs; rw [(hφ_ds θ s).deriv]
      exact hφs_pos θ s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hex_s : ∀ θ : ℝ, ∃ s ∈ Set.Ioo (0 : ℝ) (27 / 20), φ θ s = 0 := fun θ ↦ by
    have hlo : φ θ 0 < 0 := by dsimp only [φ]; rw [sub_neg, div_lt_one (hB_pos θ 0)]; exact hneg0 θ
    have hhi : 0 < φ θ (27 / 20) := by
      dsimp only [φ]; rw [sub_pos, one_lt_div (hB_pos θ (27 / 20))]; exact hpos_ge θ (27 / 20) le_rfl
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (by norm_num)
      (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn ⟨le_of_lt hlo, le_of_lt hhi⟩
    have hne0 : (0 : ℝ) ≠ s := fun h0 ↦ by dsimp only at hs_eq; rw [← h0] at hs_eq; linarith
    have hne1 : s ≠ 27 / 20 := fun h0 ↦ by dsimp only at hs_eq; rw [h0] at hs_eq; linarith
    exact ⟨s, ⟨lt_of_le_of_ne hs_mem.1 hne0, lt_of_le_of_ne hs_mem.2 hne1⟩, hs_eq⟩
  choose s_fn hs_mem hs_zero using hex_s
  have hs_uniq : ∀ θ s, s ∈ Set.Icc (0 : ℝ) (27 / 20) → φ θ s = 0 → s = s_fn θ := fun θ s hs h0 ↦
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
    have hΨ_per : Ψ (θ + 2 * Real.pi) (s_fn θ) = Ψ θ (s_fn θ) := by
      simp only [Ψ, ha₀_per, hb₀_per, hna_per, hnb_per]
    simp only [φ, A, Bk, hΨ_per]; exact hs_zero θ
  have hAs_cont : Continuous (fun p : ℝ × ℝ ↦ A_s p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 f_opp)).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 f_opp)).comp hΨ_cont
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul (continuous_const.mul
      ((continuous_const.mul (hna_c.comp continuous_fst)).add (hnb_c.comp continuous_fst))))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul (continuous_const.mul
        ((hna_c.comp continuous_fst).add (continuous_const.mul (hnb_c.comp continuous_fst))))))
  have hBs_cont : Continuous (fun p : ℝ × ℝ ↦ B_s p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 f_same)).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 f_same)).comp hΨ_cont
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul (continuous_const.mul
      ((continuous_const.mul (hna_c.comp continuous_fst)).add (hnb_c.comp continuous_fst))))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul (continuous_const.mul
        ((hna_c.comp continuous_fst).add (continuous_const.mul (hnb_c.comp continuous_fst))))))
  have hAθ_cont : Continuous (fun p : ℝ × ℝ ↦ A_θ p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 f_opp)).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 f_opp)).comp hΨ_cont
    have da := (ha₀'_c.comp continuous_fst).add (continuous_snd.mul (hna'_c.comp continuous_fst))
    have db := (hb₀'_c.comp continuous_fst).add (continuous_snd.mul (hnb'_c.comp continuous_fst))
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul
      (continuous_const.mul ((continuous_const.mul da).add db)))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul
        (continuous_const.mul (da.add (continuous_const.mul db)))))
  have hBθ_cont : Continuous (fun p : ℝ × ℝ ↦ B_θ p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 f_same)).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 f_same)).comp hΨ_cont
    have da := (ha₀'_c.comp continuous_fst).add (continuous_snd.mul (hna'_c.comp continuous_fst))
    have db := (hb₀'_c.comp continuous_fst).add (continuous_snd.mul (hnb'_c.comp continuous_fst))
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul
      (continuous_const.mul ((continuous_const.mul da).add db)))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul
        (continuous_const.mul (da.add (continuous_const.mul db)))))
  have hφs_cont : Continuous (fun p : ℝ × ℝ ↦ φ_s p.1 p.2) :=
    ((hAs_cont.mul hB_cont).sub (hA_cont.mul hBs_cont)).div (hB_cont.pow 2)
      (fun p ↦ pow_ne_zero 2 (hB_ne p.1 p.2))
  have hφθ_cont : Continuous (fun p : ℝ × ℝ ↦ φ_θ p.1 p.2) :=
    ((hAθ_cont.mul hB_cont).sub (hA_cont.mul hBθ_cont)).div (hB_cont.pow 2)
      (fun p ↦ pow_ne_zero 2 (hB_ne p.1 p.2))
  have hs_cont : Continuous s_fn := by
    rw [continuous_iff_continuousAt]
    intro θ₀; rw [Metric.continuousAt_iff]; intro ε hε
    let s₀ := s_fn θ₀
    let ε' := min (ε / 2) (min s₀ (27 / 20 - s₀))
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
  let s_fn' : ℝ → ℝ := fun θ ↦ -φ_θ θ (s_fn θ) / φ_s θ (s_fn θ)
  have hs_deriv : ∀ θ, HasDerivAt s_fn (s_fn' θ) θ := fun θ ↦
    hasDerivAt_implicit_1d (fun p : ℝ × ℝ ↦ φ p.1 p.2) (fun p : ℝ × ℝ ↦ φ_θ p.1 p.2) (fun p : ℝ × ℝ ↦ φ_s p.1 p.2)
      s_fn θ (Filter.Eventually.of_forall hs_zero) (hφ_dθ θ (s_fn θ))
      (Filter.Eventually.of_forall fun p ↦ hφ_ds p.1 p.2) hφs_cont.continuousAt
      (ne_of_gt (hφs_pos θ (s_fn θ) ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩)) hs_cont.continuousAt
  have hs'_cont : Continuous s_fn' :=
    (hφθ_cont.comp (continuous_id.prodMk hs_cont)).neg.div
      (hφs_cont.comp (continuous_id.prodMk hs_cont))
      (fun θ ↦ ne_of_gt (hφs_pos θ (s_fn θ) ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩))
  -- Assemble the `SmoothOval f`.
  let γ : ℝ → ℝ × ℝ := fun θ ↦ Ψ θ (s_fn θ)
  let dα : ℝ → ℝ := fun θ ↦ s_fn θ * collarNa B θ
  let dβ : ℝ → ℝ := fun θ ↦ s_fn θ * collarNb B θ
  let dα' : ℝ → ℝ := fun θ ↦ s_fn' θ * collarNa B θ + s_fn θ * collarNa' B θ
  let dβ' : ℝ → ℝ := fun θ ↦ s_fn' θ * collarNb B θ + s_fn θ * collarNb' B θ
  let α' : ℝ → ℝ := fun θ ↦ collarA₀' B θ + dα' θ
  let β' : ℝ → ℝ := fun θ ↦ collarB₀' B θ + dβ' θ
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
  have hAB_eq : ∀ θ, A θ (s_fn θ) = Bk θ (s_fn θ) := fun θ ↦
    (div_eq_one_iff_eq (hB_ne θ (s_fn θ))).mp (sub_eq_zero.mp (hs_zero θ))
  have harea_neg : (∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ).2 * (γ' θ).1) < 0 := by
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
        have ha := continuous_const.add (continuous_fst.mul
          ((hr₀_c.comp continuous_snd).mul (Real.continuous_cos.comp continuous_snd)))
        have hb := continuous_const.add (continuous_fst.mul
          ((hr₀_c.comp continuous_snd).mul (Real.continuous_sin.comp continuous_snd)))
        have hx := continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_const.mul ha).add hb)))
        have hy := continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (ha.add (continuous_const.mul hb))))
        have hu := continuous_const.mul ((continuous_const.mul (continuous_fst.mul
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
    -- Homotopy 2: from `p₀(θ)` (`I_scale 1`) to `γ(θ) = hexLogMap(p₀(θ) + s_fn(θ) * n_Q(θ))`.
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
        have hspos := (hs_mem θ).1
        have hpos1 := collar_det_base_pos hm B θ
        have hnn2 := collar_det_deriv_nonneg hm B θ
        have ht0 := ht.1
        nlinarith)
    have h2_lhs : (∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ).2 * (γ' θ).1) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (hexLogMap 1 1 L (collarA₀ B θ + 1 * dα θ) (collarB₀ B θ + 1 * dβ θ)).2 *
          ((hexLogMap 1 1 L (collarA₀ B θ + 1 * dα θ) (collarB₀ B θ + 1 * dβ θ)).1 *
            (L * (2 * (collarA₀' B θ + 1 * dα' θ) + (collarB₀' B θ + 1 * dβ' θ)))) := by
      congr 1; ext θ; simp only [γ, γ', Ψ, α', β', dα, dβ, dα', dβ', one_mul]
    have h2_rhs : I_scale 1 =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (hexLogMap 1 1 L (collarA₀ B θ + 0 * dα θ) (collarB₀ B θ + 0 * dβ θ)).2 *
          ((hexLogMap 1 1 L (collarA₀ B θ + 0 * dα θ) (collarB₀ B θ + 0 * dβ θ)).1 *
            (L * (2 * (collarA₀' B θ + 0 * dα' θ) + (collarB₀' B θ + 0 * dβ' θ)))) := by
      dsimp only [I_scale]; congr 1; ext θ
      simp only [collarA₀, collarB₀, one_mul, zero_mul, add_zero]
    rw [h2_lhs]; rw [← h2_rhs] at h2; linarith
  refine ⟨{
    T := 2 * Real.pi
    hT := by linarith [Real.pi_pos]
    γ := γ
    γ' := γ'
    hper := fun θ ↦ by simp only [γ, Ψ, ha₀_per, hb₀_per, hna_per, hnb_per, hs_per]
    hderiv := fun θ ↦ by
      have hαd : HasDerivAt (fun t ↦ collarA₀ B t + s_fn t * collarNa B t) (α' θ) θ :=
        (collarA₀_deriv B θ).add ((hs_deriv θ).mul (collarNa_deriv B θ))
      have hβd : HasDerivAt (fun t ↦ collarB₀ B t + s_fn t * collarNb B t) (β' θ) θ :=
        (collarB₀_deriv B θ).add ((hs_deriv θ).mul (collarNb_deriv B θ))
      have hx : HasDerivAt (fun t ↦ (γ t).1) ((γ θ).1 * (L * (2 * α' θ + β' θ))) θ :=
        ((((hαd.const_mul 2).add hβd).const_mul L).exp.const_mul (1 : ℝ)).congr_deriv
          (by dsimp only [γ, Ψ, hexLogMap]; ring)
      have hy : HasDerivAt (fun t ↦ (γ t).2) ((γ θ).2 * (L * (α' θ + 2 * β' θ))) θ :=
        (((hαd.add (hβd.const_mul 2)).const_mul L).exp.const_mul (1 : ℝ)).congr_deriv
          (by dsimp only [γ, Ψ, hexLogMap]; ring)
      exact hx.prodMk hy
    hcont' := by
      have hdα'_c : Continuous dα' := (hs'_cont.mul hna_c).add (hs_cont.mul hna'_c)
      have hdβ'_c : Continuous dβ' := (hs'_cont.mul hnb_c).add (hs_cont.mul hnb'_c)
      have hα'_c : Continuous α' := ha₀'_c.add hdα'_c
      have hβ'_c : Continuous β' := hb₀'_c.add hdβ'_c
      have hγ_c : Continuous γ := hΨ_cont.comp (continuous_id.prodMk hs_cont)
      exact ((continuous_fst.comp hγ_c).mul
        (continuous_const.mul ((continuous_const.mul hα'_c).add hβ'_c))).prodMk
        ((continuous_snd.comp hγ_c).mul
          (continuous_const.mul (hα'_c.add (continuous_const.mul hβ'_c))))
    hγ'_ne := fun θ h0 ↦ by
      have h1 := congr_arg Prod.fst h0
      have h2 := congr_arg Prod.snd h0
      dsimp only [γ'] at h1 h2
      have hx_ne : (γ θ).1 ≠ 0 := ne_of_gt (by dsimp only [γ, Ψ, hexLogMap]; positivity)
      have hy_ne : (γ θ).2 ≠ 0 := ne_of_gt (by dsimp only [γ, Ψ, hexLogMap]; positivity)
      have hA : 2 * α' θ + β' θ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx_ne)).resolve_left (ne_of_gt hL)
      have hB : α' θ + 2 * β' θ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hy_ne)).resolve_left (ne_of_gt hL)
      have hα'0 : α' θ = 0 := by linarith
      have hβ'0 : β' θ = 0 := by linarith
      have hdet : collarNa B θ * β' θ - collarNb B θ * α' θ =
          (collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ) +
          s_fn θ * (collarNa B θ * collarNb' B θ - collarNb B θ * collarNa' B θ) := by
        dsimp only [α', β', dα', dβ']; ring
      rw [hα'0, hβ'0, mul_zero, mul_zero, sub_zero] at hdet
      have hpos1 := collar_det_base_pos hm B θ
      have hnn2 := collar_det_deriv_nonneg hm B θ
      have hspos := (hs_mem θ).1
      nlinarith
    hinj := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
      have hEq' : (fun p : ℝ × ℝ ↦ hexLogMap 1 1 L p.1 p.2)
            (collarA₀ B t₁ + s_fn t₁ * collarNa B t₁, collarB₀ B t₁ + s_fn t₁ * collarNb B t₁) =
          (fun p : ℝ × ℝ ↦ hexLogMap 1 1 L p.1 p.2)
            (collarA₀ B t₂ + s_fn t₂ * collarNa B t₂, collarB₀ B t₂ + s_fn t₂ * collarNb B t₂) := hEq
      have hinj_log := hexLogMap_injective (by norm_num) (by norm_num) hL hEq'
      exact (collar_map_injective hm B (hs_mem t₁).1 (hs_mem t₂).1 ht₁ ht₂ hinj_log).1
    hon := fun θ ↦ by
      have hab := hAB_eq θ
      change MvPolynomial.eval ![(γ θ).1, (γ θ).2] f_opp =
        MvPolynomial.eval ![(γ θ).1, (γ θ).2] f_same at hab
      dsimp only [f]; rw [hf_eq, map_sub, hab, sub_self]
    hgrad := fun θ ↦ by
      by_contra h; push Not at h
      have hdp := hderiv_pos θ (s_fn θ) ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩
      have hab := hAB_eq θ
      have h0eq : MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 0 f_opp) =
          MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 0 f_same) := by
        have h' := h.1; dsimp only [f] at h'; rw [hf_eq, map_sub, map_sub] at h'
        exact sub_eq_zero.mp h'
      have h1eq : MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 1 f_opp) =
          MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 1 f_same) := by
        have h' := h.2; dsimp only [f] at h'; rw [hf_eq, map_sub, map_sub] at h'
        exact sub_eq_zero.mp h'
      dsimp only [γ, A, Bk, A_s, B_s] at h0eq h1eq hab hdp
      rw [h0eq, h1eq, hab] at hdp; linarith
    harea := ne_of_lt harea_neg
    W := W
    hW_open := hW_open
    hγW := fun p hp ↦ by
      rcases hp with ⟨θ, rfl⟩
      refine ⟨by dsimp only [γ, Ψ, hexLogMap]; positivity,
        by dsimp only [γ, Ψ, hexLogMap]; positivity, ?_⟩
      dsimp only [γ, Ψ]
      rw [hexLogInv_hexLogMap (by norm_num) (by norm_num) hL]
      exact phiTri_collar_gt hm B θ (s_fn θ) (hs_mem θ).1
    hW_isol := fun p hp hf0 ↦ by
      set α := (hexLogInv L p.1 p.2).1
      set β := (hexLogInv L p.1 p.2).2
      have hp_eq : p = hexLogMap 1 1 L α β :=
        (hexLogMap_hexLogInv (Or.inl rfl) (Or.inl rfl) hL (by linarith [hp.1]) (by linarith [hp.2.1])).symm
      obtain ⟨s, hs_pos, θ, hα_eq, hβ_eq⟩ := collar_map_surjective hm B α β hp.2.2
      have hAB : A θ s = Bk θ s := by
        have h0 := hf0; dsimp only [f] at h0; rw [hf_eq, map_sub] at h0
        dsimp only [A, Bk, Ψ]; rw [← hα_eq, ← hβ_eq, ← hp_eq]
        exact sub_eq_zero.mp h0
      have hs_lt : s < 27 / 20 := by
        by_contra hge; push Not at hge
        linarith [hpos_ge θ s hge]
      have hφ0 : φ θ s = 0 := by
        dsimp only [φ]; rw [hAB, div_self (hB_ne θ s), sub_self]
      have hseq : s = s_fn θ := hs_uniq θ s ⟨le_of_lt hs_pos, le_of_lt hs_lt⟩ hφ0
      exact ⟨θ, by simp only [γ, Ψ, ← hseq, ← hα_eq, ← hβ_eq, hp_eq]⟩
  }, rfl⟩

end LogarithmicRigidity
