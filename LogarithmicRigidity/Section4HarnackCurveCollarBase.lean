/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveEvenCore

/-!
# Section 4: Even-Degree Harnack Curve Outer Collar Oval in Q1

Constructs the `+1` outer `SmoothOval` of `evenViroPoly m L` in the first quadrant `(0, ∞)²`
for every even `m ≥ 4` and sufficiently large `L`:
1. Defines the strictly convex barrier `phiTri m a b = exp(-8a) + exp(-8b) + exp(-8(m - a - b))`
   and level `outerTarget = exp(-22/5)`, solving `phiTri m (m/3 + r cos θ, m/3 + r sin θ) = outerTarget`
   for a `C¹`, `2π`-periodic radius `r₀(θ) ∈ (0, m)`.
2. Defines the outward `hexQ`-normal `n_Q(θ)` to the level curve `p₀(θ)`, proving exact
   sum-of-squares positivity of `det(n_Q, p₀') > 0` and `det(n_Q, n_Q') > 0`, as well as global
   injectivity and surjectivity of the collar map `(s, θ) ↦ p₀(θ) + s * n_Q(θ)` onto
   `{outerTarget < phiTri m}`.
3. Proves the three `S₃`-symmetric uniform analytic gaps (`outer_in_gap`, `outer_out_gap`,
   `outer_bad_opp_gap`) along the collar `s ∈ [0, 27/20]`.
4. Constructs `evenViroPoly_outer_oval` with isolating open set
   `W = {q ∈ (0, ∞)² | outerTarget < phiTri m (hexLogInv L q.1 q.2)}` and nonzero signed area
   via two applications of `hexLogMap_collar_signedArea_lt`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. Elementary Exponential Bounds and Integer Rounding Helpers -/

lemma exp_ge_pow_add_one {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    (1 + x / (n : ℝ)) ^ n ≤ Real.exp x := by
  have h1 : 1 + x / (n : ℝ) ≤ Real.exp (x / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (n : ℝ))]
  have hnn : 0 ≤ 1 + x / (n : ℝ) := by positivity
  have hpow := pow_le_pow_left₀ hnn h1 n
  rw [← Real.exp_nat_mul] at hpow
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hmul : (n : ℝ) * (x / (n : ℝ)) = x := mul_div_cancel₀ x hne
  rwa [hmul] at hpow

lemma exp_72_100_gt : (2004 / 1000 : ℝ) < Real.exp (72 / 100) := by
  have h := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 72 / 100) 10 (by norm_num)
  have hnum : (2004 / 1000 : ℝ) < (1 + (72 / 100 : ℝ) / (10 : ℕ)) ^ 10 := by norm_num
  linarith

lemma exp_16_10_gt : (25 / 6 : ℝ) < Real.exp (16 / 10) := by
  have h := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 16 / 10) 8 (by norm_num)
  have hnum : (25 / 6 : ℝ) < (1 + (16 / 10 : ℝ) / (8 : ℕ)) ^ 8 := by norm_num
  linarith

lemma exp_24_10_gt : (11 : ℝ) < Real.exp (24 / 10) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 24 / 10) 9
  have hnum : (11 : ℝ) < ∑ i ∈ Finset.range 9, (24 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma exp_88_10_gt : (1000 : ℝ) < Real.exp (88 / 10) := by
  have h := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 88 / 10) 20 (by norm_num)
  have hnum : (1000 : ℝ) < (1 + (88 / 10 : ℝ) / (20 : ℕ)) ^ 20 := by norm_num
  linarith

lemma exists_nat_abs_sub_le_half {u : ℝ} {M : ℕ} (hlo : (1 / 2 : ℝ) ≤ u)
    (hhi : u ≤ (M : ℝ)) : ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ |(j : ℝ) - u| ≤ 1 / 2 := by
  let z : ℤ := Int.floor (u + 1 / 2)
  have hle : (z : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have hlt : u + 1 / 2 < (z : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  have hz1 : (1 : ℤ) ≤ z := by
    have : (0 : ℝ) < (z : ℝ) := by linarith
    have : (0 : ℤ) < z := by exact_mod_cast this
    omega
  by_cases hzM : z ≤ (M : ℤ)
  · refine ⟨z.toNat, by omega, by omega, ?_⟩
    have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hcast, abs_le]
    constructor <;> linarith
  · push Not at hzM
    have hM1 : (1 : ℕ) ≤ M := by
      have : (1 : ℝ) ≤ (M : ℝ) := by
        have hzM' : (M : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast (show (M : ℤ) + 1 ≤ z by omega)
        linarith
      exact_mod_cast this
    refine ⟨M, hM1, le_rfl, ?_⟩
    have hzM' : (M : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast (show (M : ℤ) + 1 ≤ z by omega)
    rw [abs_le]
    constructor <;> linarith

lemma exists_even_nat_abs_sub_le_one {u : ℝ} {m : ℕ} (heven : Even m)
    (hlo : (0 : ℝ) ≤ u) (hhi : u ≤ (m : ℝ)) :
    ∃ k : ℕ, 2 * k ≤ m ∧ |((2 * k : ℕ) : ℝ) - u| ≤ 1 := by
  rcases heven with ⟨hm2, rfl⟩
  let z : ℤ := Int.floor (u / 2 + 1 / 2)
  have hle : (z : ℝ) ≤ u / 2 + 1 / 2 := Int.floor_le (u / 2 + 1 / 2)
  have hlt : u / 2 + 1 / 2 < (z : ℝ) + 1 := Int.lt_floor_add_one (u / 2 + 1 / 2)
  have hz0 : (0 : ℤ) ≤ z := by
    have : (-1 : ℝ) < (z : ℝ) := by linarith
    have : (-1 : ℤ) < z := by exact_mod_cast this
    omega
  by_cases hzM : z ≤ (hm2 : ℤ)
  · refine ⟨z.toNat, by omega, ?_⟩
    have hcast : ((2 * z.toNat : ℕ) : ℝ) = 2 * (z : ℝ) := by
      push_cast
      have : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
      linarith
    rw [hcast, abs_le]
    constructor <;> linarith
  · push Not at hzM
    refine ⟨hm2, by omega, ?_⟩
    have hzM' : (hm2 : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast (show (hm2 : ℤ) + 1 ≤ z by omega)
    have hcast : ((2 * hm2 : ℕ) : ℝ) = ((hm2 + hm2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, abs_le]
    push_cast at hhi ⊢
    constructor <;> linarith

lemma sq_sub_even_ge_neg_three_quarters (u : ℝ) (k j : ℕ)
    (hk : |((2 * k : ℕ) : ℝ) - u| ≤ 1) :
    -(3 / 4 : ℝ) ≤ ((j : ℝ) - u + 1 / 2) ^ 2 - (((2 * k : ℕ) : ℝ) - u) ^ 2 := by
  set d : ℝ := |((2 * k : ℕ) : ℝ) - u|
  have hd_sq : (((2 * k : ℕ) : ℝ) - u) ^ 2 = d ^ 2 := (sq_abs _).symm
  rw [hd_sq]
  by_cases hsmall : d ^ 2 ≤ 3 / 4
  · nlinarith [sq_nonneg ((j : ℝ) - u + 1 / 2)]
  · push Not at hsmall
    have hd_gt : (1 / 2 : ℝ) < d := by nlinarith [abs_nonneg (((2 * k : ℕ) : ℝ) - u)]
    have hdist : d - 1 / 2 ≤ |(j : ℝ) - u + 1 / 2| := by
      rcases le_or_gt 0 (((2 * k : ℕ) : ℝ) - u) with hpos | hneg
      · have hd_eq : d = ((2 * k : ℕ) : ℝ) - u := abs_of_nonneg hpos
        have hdiff : ((j : ℝ) - u + 1 / 2) = ((j : ℤ) - (2 * k : ℤ) : ℤ) + d + 1 / 2 := by
          rw [hd_eq]; push_cast; ring
        rw [hdiff]
        by_cases hge : (0 : ℤ) ≤ (j : ℤ) - (2 * k : ℤ)
        · have hgeR : (0 : ℝ) ≤ ((j : ℤ) - (2 * k : ℤ) : ℤ) := by exact_mod_cast hge
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hleZ : (j : ℤ) - (2 * k : ℤ) ≤ -1 := by omega
          by_cases hle2 : (j : ℤ) - (2 * k : ℤ) ≤ -2
          · have hleR : (((j : ℤ) - (2 * k : ℤ) : ℤ) : ℝ) ≤ -2 := by exact_mod_cast hle2
            rw [abs_of_neg (by linarith)]
            linarith
          · have heq : (j : ℤ) - (2 * k : ℤ) = -1 := by omega
            have heqR : (((j : ℤ) - (2 * k : ℤ) : ℤ) : ℝ) = -1 := by exact_mod_cast heq
            rw [heqR, abs_of_nonneg (by linarith)]
            linarith
      · have hd_eq : d = u - ((2 * k : ℕ) : ℝ) := by dsimp only [d]; rw [abs_of_neg hneg]; ring
        have hdiff : ((j : ℝ) - u + 1 / 2) = ((j : ℤ) - (2 * k : ℤ) : ℤ) - d + 1 / 2 := by
          rw [hd_eq]; push_cast; ring
        rw [hdiff]
        by_cases hle : (j : ℤ) - (2 * k : ℤ) ≤ 0
        · have hleR : (((j : ℤ) - (2 * k : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
          rw [abs_of_neg (by linarith)]
          linarith
        · by_cases hge2 : (2 : ℤ) ≤ (j : ℤ) - (2 * k : ℤ)
          · have hgeR : (2 : ℝ) ≤ (((j : ℤ) - (2 * k : ℤ) : ℤ) : ℝ) := by exact_mod_cast hge2
            rw [abs_of_nonneg (by linarith)]
            linarith
          · have heq : (j : ℤ) - (2 * k : ℤ) = 1 := by omega
            have heqR : (((j : ℤ) - (2 * k : ℤ) : ℤ) : ℝ) = 1 := by exact_mod_cast heq
            rw [heqR, abs_of_nonneg (by linarith)]
            linarith
    have hsq_ge : (d - 1 / 2) ^ 2 ≤ ((j : ℝ) - u + 1 / 2) ^ 2 := by
      rw [← sq_abs ((j : ℝ) - u + 1 / 2)]
      nlinarith [abs_nonneg ((j : ℝ) - u + 1 / 2)]
    nlinarith

/-! ## 2. Strictly Convex Triangular Barrier and Outward `Q`-Normal Collar -/

/-- Strictly convex triangular barrier `Φ_tri(a, b) = e^{-8a} + e^{-8b} + e^{-8(m - a - b)}`. -/
noncomputable def phiTri (m : ℕ) (a b : ℝ) : ℝ :=
  Real.exp (-8 * a) + Real.exp (-8 * b) + Real.exp (-8 * ((m : ℝ) - a - b))

/-- Target level `exp(-22/5) = exp(-8 * (11/20))` for the inner boundary of the Q1 outer collar. -/
noncomputable def outerTarget : ℝ := Real.exp (-22 / 5)

lemma outerTarget_pos : 0 < outerTarget := Real.exp_pos _

lemma continuous_phiTri (m : ℕ) : Continuous (fun p : ℝ × ℝ ↦ phiTri m p.1 p.2) := by
  unfold phiTri
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).add
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).add
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.sub continuous_fst).sub continuous_snd)))

lemma phiTri_barycenter_lt {m : ℕ} (hm : 4 ≤ m) :
    phiTri m ((m : ℝ) / 3) ((m : ℝ) / 3) < outerTarget := by
  unfold phiTri outerTarget
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc : (m : ℝ) - (m : ℝ) / 3 - (m : ℝ) / 3 = (m : ℝ) / 3 := by ring
  rw [hc]
  have h1 : Real.exp (-8 * ((m : ℝ) / 3)) ≤ Real.exp (-32 / 3) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (3 : ℝ) < Real.exp (94 / 15) := by
    have := Real.add_one_lt_exp (by norm_num : (94 / 15 : ℝ) ≠ 0)
    linarith
  have hmul : 3 * Real.exp (-32 / 3) < Real.exp (-22 / 5) := by
    have hsplit : Real.exp (-22 / 5) = Real.exp (94 / 15) * Real.exp (-32 / 3) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    exact mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
  linarith

private lemma min_cos_sin_neg_sum_lt (θ : ℝ) :
    Real.cos θ < -1 / 3 ∨ Real.sin θ < -1 / 3 ∨ -(Real.cos θ + Real.sin θ) < -1 / 3 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3⟩
  have hcs := Real.cos_sq_add_sin_sq θ
  have hc_le : Real.cos θ ≤ 2 / 3 := by linarith
  have hs_le : Real.sin θ ≤ 2 / 3 := by linarith
  have hc2 : Real.cos θ ^ 2 ≤ 4 / 9 := by nlinarith
  have hs2 : Real.sin θ ^ 2 ≤ 4 / 9 := by nlinarith
  linarith

private lemma ray_exp_deriv_pos (m : ℕ) (θ r : ℝ) (hr : 0 < r) :
    0 < -8 * (Real.cos θ * Real.exp (-8 * ((m : ℝ) / 3 + r * Real.cos θ)) +
      Real.sin θ * Real.exp (-8 * ((m : ℝ) / 3 + r * Real.sin θ)) +
      (-(Real.cos θ + Real.sin θ)) *
        Real.exp (-8 * ((m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ))))) := by
  set va := Real.cos θ
  set vb := Real.sin θ
  set vc := -(Real.cos θ + Real.sin θ)
  have hsum : va + vb + vc = 0 := by simp [va, vb, vc]
  have hterm : ∀ v : ℝ, v * (Real.exp (-8 * (r * v)) - 1) ≤ 0 := fun v ↦ by
    rcases le_or_gt 0 v with hv | hv
    · have hexp : Real.exp (-8 * (r * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    · have hexp : 1 ≤ Real.exp (-8 * (r * v)) := Real.one_le_exp (by nlinarith)
      nlinarith
  have hstrict : ∀ v : ℝ, v ≠ 0 → v * (Real.exp (-8 * (r * v)) - 1) < 0 := fun v hv ↦ by
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · have hexp : 1 < Real.exp (-8 * (r * v)) := Real.one_lt_exp_iff.mpr (by nlinarith)
      nlinarith
    · have hexp : Real.exp (-8 * (r * v)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      nlinarith
  have hne : va ≠ 0 ∨ vb ≠ 0 := by
    by_contra h0; push Not at h0
    have hcs := Real.cos_sq_add_sin_sq θ
    simp only [va, vb] at h0; rw [h0.1, h0.2] at hcs; norm_num at hcs
  have hneg_sum : va * (Real.exp (-8 * (r * va)) - 1) + vb * (Real.exp (-8 * (r * vb)) - 1) +
      vc * (Real.exp (-8 * (r * vc)) - 1) < 0 := by
    rcases hne with hva | hvb
    · linarith [hstrict va hva, hterm vb, hterm vc]
    · linarith [hterm va, hstrict vb hvb, hterm vc]
  have hfac :
      va * Real.exp (-8 * ((m : ℝ) / 3 + r * va)) +
      vb * Real.exp (-8 * ((m : ℝ) / 3 + r * vb)) +
      vc * Real.exp (-8 * ((m : ℝ) / 3 + r * vc)) =
      Real.exp (-8 * ((m : ℝ) / 3)) *
        (va * (Real.exp (-8 * (r * va)) - 1) + vb * (Real.exp (-8 * (r * vb)) - 1) +
         vc * (Real.exp (-8 * (r * vc)) - 1)) := by
    have e1 : Real.exp (-8 * ((m : ℝ) / 3 + r * va)) =
        Real.exp (-8 * ((m : ℝ) / 3)) * Real.exp (-8 * (r * va)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-8 * ((m : ℝ) / 3 + r * vb)) =
        Real.exp (-8 * ((m : ℝ) / 3)) * Real.exp (-8 * (r * vb)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-8 * ((m : ℝ) / 3 + r * vc)) =
        Real.exp (-8 * ((m : ℝ) / 3)) * Real.exp (-8 * (r * vc)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, e3]
    linear_combination -Real.exp (-8 * ((m : ℝ) / 3)) * hsum
  rw [hfac]
  have hexp_pos : 0 < Real.exp (-8 * ((m : ℝ) / 3)) := Real.exp_pos _
  nlinarith

/-- Package of the `C¹`, `2π`-periodic level curve `p₀(θ)` of `phiTri m = outerTarget`
and its outward `hexQ`-normal `n_Q(θ)`. -/
structure OuterCollarBase (m : ℕ) where
  r₀ : ℝ → ℝ
  r₀' : ℝ → ℝ
  hr₀_pos : ∀ θ, 0 < r₀ θ
  hr₀_lt : ∀ θ, r₀ θ < (m : ℝ)
  hr₀_per : ∀ θ, r₀ (θ + 2 * Real.pi) = r₀ θ
  hr₀_deriv : ∀ θ, HasDerivAt r₀ (r₀' θ) θ
  hr₀'_cont : Continuous r₀'
  hr₀_eq : ∀ θ, phiTri m ((m : ℝ) / 3 + r₀ θ * Real.cos θ)
      ((m : ℝ) / 3 + r₀ θ * Real.sin θ) = outerTarget

set_option maxHeartbeats 800000 in
-- implicit function regularity for the barrier level curve
/-- Construct the `C¹`, `2π`-periodic level curve `p₀(θ)` for `phiTri m = outerTarget`. -/
noncomputable def buildOuterCollarBase {m : ℕ} (hm : 4 ≤ m) : OuterCollarBase m := by
  let g : ℝ → ℝ → ℝ := fun θ r ↦
    phiTri m ((m : ℝ) / 3 + r * Real.cos θ) ((m : ℝ) / 3 + r * Real.sin θ) - outerTarget
  let g_r : ℝ → ℝ → ℝ := fun θ r ↦
    -8 * (Real.cos θ * Real.exp (-8 * ((m : ℝ) / 3 + r * Real.cos θ)) +
      Real.sin θ * Real.exp (-8 * ((m : ℝ) / 3 + r * Real.sin θ)) +
      (-(Real.cos θ + Real.sin θ)) *
        Real.exp (-8 * ((m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ)))))
  let g_θ : ℝ → ℝ → ℝ := fun θ r ↦
    -8 * r * (-Real.sin θ * Real.exp (-8 * ((m : ℝ) / 3 + r * Real.cos θ)) +
      Real.cos θ * Real.exp (-8 * ((m : ℝ) / 3 + r * Real.sin θ)) +
      (Real.sin θ - Real.cos θ) *
        Real.exp (-8 * ((m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ)))))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ ((m : ℝ) / 3 + p.2 * Real.cos p.1,
        (m : ℝ) / 3 + p.2 * Real.sin p.1)) :=
      (continuous_const.add (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))).prodMk
        (continuous_const.add (continuous_snd.mul (Real.continuous_sin.comp continuous_fst)))
    exact ((continuous_phiTri m).comp h1).sub continuous_const
  have hgr_cont : Continuous (fun p : ℝ × ℝ ↦ g_r p.1 p.2) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.continuous_cos.comp continuous_fst
    have hs : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.continuous_sin.comp continuous_fst
    have hnc := (hc.add hs).neg
    have ea : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-8 * ((m : ℝ) / 3 + p.2 * Real.cos p.1))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_snd.mul hc)))
    have eb : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-8 * ((m : ℝ) / 3 + p.2 * Real.sin p.1))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_snd.mul hs)))
    have ec : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (-8 * ((m : ℝ) / 3 + p.2 * -(Real.cos p.1 + Real.sin p.1)))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_snd.mul hnc)))
    exact continuous_const.mul (((hc.mul ea).add (hs.mul eb)).add (hnc.mul ec))
  have hgθ_cont : Continuous (fun p : ℝ × ℝ ↦ g_θ p.1 p.2) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.continuous_cos.comp continuous_fst
    have hs : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.continuous_sin.comp continuous_fst
    have hnc := (hc.add hs).neg
    have ea : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-8 * ((m : ℝ) / 3 + p.2 * Real.cos p.1))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_snd.mul hc)))
    have eb : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-8 * ((m : ℝ) / 3 + p.2 * Real.sin p.1))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_snd.mul hs)))
    have ec : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (-8 * ((m : ℝ) / 3 + p.2 * -(Real.cos p.1 + Real.sin p.1)))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_snd.mul hnc)))
    exact (continuous_const.mul continuous_snd).mul
      (((hs.neg.mul ea).add (hc.mul eb)).add ((hs.sub hc).mul ec))
  have hg_dr : ∀ θ r, HasDerivAt (fun u ↦ g θ u) (g_r θ r) r := fun θ r ↦ by
    have ha : HasDerivAt (fun u ↦ -8 * ((m : ℝ) / 3 + u * Real.cos θ)) (-8 * Real.cos θ) r :=
      ((((hasDerivAt_id r).mul_const (Real.cos θ)).const_add ((m : ℝ) / 3)).const_mul (-8)).congr_deriv
        (by ring)
    have hb : HasDerivAt (fun u ↦ -8 * ((m : ℝ) / 3 + u * Real.sin θ)) (-8 * Real.sin θ) r :=
      ((((hasDerivAt_id r).mul_const (Real.sin θ)).const_add ((m : ℝ) / 3)).const_mul (-8)).congr_deriv
        (by ring)
    have hc : HasDerivAt (fun u ↦ -8 * ((m : ℝ) - ((m : ℝ) / 3 + u * Real.cos θ) -
        ((m : ℝ) / 3 + u * Real.sin θ))) (-8 * (-(Real.cos θ + Real.sin θ))) r := by
      have h1 := ((hasDerivAt_id r).mul_const (Real.cos θ)).const_add ((m : ℝ) / 3)
      have h2 := ((hasDerivAt_id r).mul_const (Real.sin θ)).const_add ((m : ℝ) / 3)
      exact ((((hasDerivAt_const r (m : ℝ)).sub h1).sub h2).const_mul (-8)).congr_deriv (by ring)
    exact (((ha.exp.add hb.exp).add hc.exp).sub_const outerTarget).congr_deriv (by
      have hceq : (m : ℝ) - ((m : ℝ) / 3 + r * Real.cos θ) - ((m : ℝ) / 3 + r * Real.sin θ) =
          (m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ)) := by ring
      rw [hceq]; ring)
  have hg_dθ : ∀ θ r, HasDerivAt (fun t ↦ g t r) (g_θ θ r) θ := fun θ r ↦ by
    have ha : HasDerivAt (fun t ↦ -8 * ((m : ℝ) / 3 + r * Real.cos t))
        (-8 * r * (-Real.sin θ)) θ :=
      ((((Real.hasDerivAt_cos θ).const_mul r).const_add ((m : ℝ) / 3)).const_mul (-8)).congr_deriv
        (by ring)
    have hb : HasDerivAt (fun t ↦ -8 * ((m : ℝ) / 3 + r * Real.sin t))
        (-8 * r * Real.cos θ) θ :=
      ((((Real.hasDerivAt_sin θ).const_mul r).const_add ((m : ℝ) / 3)).const_mul (-8)).congr_deriv
        (by ring)
    have hc : HasDerivAt (fun t ↦ -8 * ((m : ℝ) - ((m : ℝ) / 3 + r * Real.cos t) -
        ((m : ℝ) / 3 + r * Real.sin t))) (-8 * r * (Real.sin θ - Real.cos θ)) θ := by
      have h1 := ((Real.hasDerivAt_cos θ).const_mul r).const_add ((m : ℝ) / 3)
      have h2 := ((Real.hasDerivAt_sin θ).const_mul r).const_add ((m : ℝ) / 3)
      exact ((((hasDerivAt_const θ (m : ℝ)).sub h1).sub h2).const_mul (-8)).congr_deriv (by ring)
    exact (((ha.exp.add hb.exp).add hc.exp).sub_const outerTarget).congr_deriv (by
      have hceq : (m : ℝ) - ((m : ℝ) / 3 + r * Real.cos θ) - ((m : ℝ) / 3 + r * Real.sin θ) =
          (m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ)) := by ring
      rw [hceq]; ring)
  have hmono : ∀ θ, StrictMonoOn (fun r ↦ g θ r) (Set.Ici (0 : ℝ)) := fun θ ↦ by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hg_dr θ r).deriv]
      exact ray_exp_deriv_pos m θ r hr
  have hex : ∀ θ : ℝ, ∃ r ∈ Set.Ioo (0 : ℝ) (m : ℝ), g θ r = 0 := fun θ ↦ by
    have hlo : g θ 0 < 0 := by
      dsimp only [g]; simp only [zero_mul, add_zero]
      linarith [phiTri_barycenter_lt hm]
    have hhi : 0 < g θ (m : ℝ) := by
      dsimp only [g, phiTri, outerTarget]
      have h1 : Real.exp (-22 / 5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      rcases min_cos_sin_neg_sum_lt θ with hcos | hsin | hsum
      · have he : 1 < Real.exp (-8 * ((m : ℝ) / 3 + (m : ℝ) * Real.cos θ)) :=
          Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith [Real.exp_pos (-8 * ((m : ℝ) / 3 + (m : ℝ) * Real.sin θ)),
          Real.exp_pos (-8 * ((m : ℝ) - ((m : ℝ) / 3 + (m : ℝ) * Real.cos θ) -
            ((m : ℝ) / 3 + (m : ℝ) * Real.sin θ)))]
      · have he : 1 < Real.exp (-8 * ((m : ℝ) / 3 + (m : ℝ) * Real.sin θ)) :=
          Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith [Real.exp_pos (-8 * ((m : ℝ) / 3 + (m : ℝ) * Real.cos θ)),
          Real.exp_pos (-8 * ((m : ℝ) - ((m : ℝ) / 3 + (m : ℝ) * Real.cos θ) -
            ((m : ℝ) / 3 + (m : ℝ) * Real.sin θ)))]
      · have he : 1 < Real.exp (-8 * ((m : ℝ) - ((m : ℝ) / 3 + (m : ℝ) * Real.cos θ) -
            ((m : ℝ) / 3 + (m : ℝ) * Real.sin θ))) :=
          Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith [Real.exp_pos (-8 * ((m : ℝ) / 3 + (m : ℝ) * Real.cos θ)),
          Real.exp_pos (-8 * ((m : ℝ) / 3 + (m : ℝ) * Real.sin θ))]
    have hcont : ContinuousOn (fun r ↦ g θ r) (Set.Icc 0 (m : ℝ)) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (le_of_lt hm_pos) hcont ⟨le_of_lt hlo, le_of_lt hhi⟩
    have hr1 : 0 < r := lt_of_le_of_ne hr_mem.1 (fun h0 ↦ by rw [← h0] at hr_eq; linarith)
    have hr2 : r < (m : ℝ) := lt_of_le_of_ne hr_mem.2 (fun h0 ↦ by rw [h0] at hr_eq; linarith)
    exact ⟨r, ⟨hr1, hr2⟩, hr_eq⟩
  let r₀ : ℝ → ℝ := fun θ ↦ (hex θ).choose
  have hr₀_mem : ∀ θ, r₀ θ ∈ Set.Ioo (0 : ℝ) (m : ℝ) := fun θ ↦ (hex θ).choose_spec.1
  have hr₀_zero : ∀ θ, g θ (r₀ θ) = 0 := fun θ ↦ (hex θ).choose_spec.2
  have hr₀_uniq : ∀ θ r, 0 ≤ r → g θ r = 0 → r = r₀ θ := fun θ r hr h0 ↦
    (hmono θ).injOn hr (le_of_lt (hr₀_mem θ).1) (h0.trans (hr₀_zero θ).symm)
  have hr₀_per : ∀ θ, r₀ (θ + 2 * Real.pi) = r₀ θ := fun θ ↦ by
    refine (hr₀_uniq (θ + 2 * Real.pi) (r₀ θ) (le_of_lt (hr₀_mem θ).1) ?_).symm
    dsimp only [g]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact hr₀_zero θ
  have hr₀_cont : Continuous r₀ := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let r₁ := r₀ θ₀
    have hr₁_pos : 0 < r₁ := (hr₀_mem θ₀).1
    let ε' := min (ε / 2) (r₁ / 2)
    have hε'_pos : 0 < ε' := by positivity
    have hlo_lt : g θ₀ (r₁ - ε') < 0 := by
      have h1 : 0 ≤ r₁ - ε' := by linarith [min_le_right (ε / 2) (r₁ / 2), hr₁_pos]
      have := hmono θ₀ h1 (le_of_lt hr₁_pos) (by linarith [hε'_pos])
      dsimp only at this; rwa [hr₀_zero θ₀] at this
    have hhi_nn : (0 : ℝ) ≤ r₁ + ε' := by linarith [hr₁_pos, hε'_pos]
    have hhi_gt : 0 < g θ₀ (r₁ + ε') := by
      have := hmono θ₀ (le_of_lt hr₁_pos) hhi_nn (by linarith [hε'_pos])
      dsimp only at this; rwa [hr₀_zero θ₀] at this
    have hcont_lo : ContinuousAt (fun θ ↦ g θ (r₁ - ε')) θ₀ :=
      (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hcont_hi : ContinuousAt (fun θ ↦ g θ (r₁ + ε')) θ₀ :=
      (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp (hcont_lo.eventually (gt_mem_nhds hlo_lt))
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp (hcont_hi.eventually (lt_mem_nhds hhi_gt))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ ↦ ?_⟩
    have hlo' : g θ (r₁ - ε') < 0 := h1 (lt_of_lt_of_le hθ (min_le_left _ _))
    have hhi' : 0 < g θ (r₁ + ε') := h2 (lt_of_lt_of_le hθ (min_le_right _ _))
    have h1nn : 0 ≤ r₁ - ε' := by linarith [min_le_right (ε / 2) (r₁ / 2), (hr₀_mem θ₀).1]
    have hlt1 : r₁ - ε' < r₀ θ := by
      by_contra hge; push Not at hge
      have := (hmono θ).monotoneOn (le_of_lt (hr₀_mem θ).1) h1nn hge
      rw [hr₀_zero θ] at this; linarith
    have hlt2 : r₀ θ < r₁ + ε' := by
      by_contra hge; push Not at hge
      have := (hmono θ).monotoneOn hhi_nn (le_of_lt (hr₀_mem θ).1) hge
      rw [hr₀_zero θ] at this; linarith
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith
  let r₀' : ℝ → ℝ := fun θ ↦ -g_θ θ (r₀ θ) / g_r θ (r₀ θ)
  have hr₀_deriv : ∀ θ, HasDerivAt r₀ (r₀' θ) θ := fun θ ↦
    hasDerivAt_implicit_1d (fun p : ℝ × ℝ ↦ g p.1 p.2) (fun p : ℝ × ℝ ↦ g_θ p.1 p.2) (fun p : ℝ × ℝ ↦ g_r p.1 p.2)
      r₀ θ (Filter.Eventually.of_forall hr₀_zero) (hg_dθ θ (r₀ θ))
      (Filter.Eventually.of_forall fun p ↦ hg_dr p.1 p.2) hgr_cont.continuousAt
      (ne_of_gt (ray_exp_deriv_pos m θ (r₀ θ) (hr₀_mem θ).1)) hr₀_cont.continuousAt
  have hr₀'_cont : Continuous r₀' :=
    (hgθ_cont.comp (continuous_id.prodMk hr₀_cont)).neg.div
      (hgr_cont.comp (continuous_id.prodMk hr₀_cont))
      (fun θ ↦ ne_of_gt (ray_exp_deriv_pos m θ (r₀ θ) (hr₀_mem θ).1))
  exact {
    r₀ := r₀
    r₀' := r₀'
    hr₀_pos := fun θ ↦ (hr₀_mem θ).1
    hr₀_lt := fun θ ↦ (hr₀_mem θ).2
    hr₀_per := hr₀_per
    hr₀_deriv := hr₀_deriv
    hr₀'_cont := hr₀'_cont
    hr₀_eq := fun θ ↦ sub_eq_zero.mp (hr₀_zero θ)
  }

section CollarGeometry

variable {m : ℕ} (B : OuterCollarBase m)

/-- First coordinate `a₀(θ)` of the barrier level curve `p₀(θ)`. -/
noncomputable def collarA₀ (θ : ℝ) : ℝ := (m : ℝ) / 3 + B.r₀ θ * Real.cos θ

/-- Second coordinate `b₀(θ)` of the barrier level curve `p₀(θ)`. -/
noncomputable def collarB₀ (θ : ℝ) : ℝ := (m : ℝ) / 3 + B.r₀ θ * Real.sin θ

/-- Third barycentric coordinate `c₀(θ) = m - a₀(θ) - b₀(θ)`. -/
noncomputable def collarC₀ (θ : ℝ) : ℝ := (m : ℝ) - collarA₀ B θ - collarB₀ B θ

/-- Derivative `a₀'(θ)`. -/
noncomputable def collarA₀' (θ : ℝ) : ℝ := B.r₀' θ * Real.cos θ - B.r₀ θ * Real.sin θ

/-- Derivative `b₀'(θ)`. -/
noncomputable def collarB₀' (θ : ℝ) : ℝ := B.r₀' θ * Real.sin θ + B.r₀ θ * Real.cos θ

/-- Softmax weight `p_a(θ) = exp(-8 a₀(θ)) / outerTarget`. -/
noncomputable def collarPa (θ : ℝ) : ℝ := Real.exp (-8 * collarA₀ B θ) / outerTarget

/-- Softmax weight `p_b(θ) = exp(-8 b₀(θ)) / outerTarget`. -/
noncomputable def collarPb (θ : ℝ) : ℝ := Real.exp (-8 * collarB₀ B θ) / outerTarget

/-- Softmax weight `p_c(θ) = exp(-8 c₀(θ)) / outerTarget`. -/
noncomputable def collarPc (θ : ℝ) : ℝ := Real.exp (-8 * collarC₀ B θ) / outerTarget

/-- Denominator `D(θ) = p_a² + p_b² + p_c²`. -/
noncomputable def collarDen (θ : ℝ) : ℝ :=
  collarPa B θ ^ 2 + collarPb B θ ^ 2 + collarPc B θ ^ 2

/-- First component `n_a(θ) = (1 - 3 p_a(θ)) / (3 D(θ))` of the outward `Q`-normal. -/
noncomputable def collarNa (θ : ℝ) : ℝ := (1 - 3 * collarPa B θ) / (3 * collarDen B θ)

/-- Second component `n_b(θ) = (1 - 3 p_b(θ)) / (3 D(θ))` of the outward `Q`-normal. -/
noncomputable def collarNb (θ : ℝ) : ℝ := (1 - 3 * collarPb B θ) / (3 * collarDen B θ)

lemma collarPa_pos (θ : ℝ) : 0 < collarPa B θ := div_pos (Real.exp_pos _) outerTarget_pos
lemma collarPb_pos (θ : ℝ) : 0 < collarPb B θ := div_pos (Real.exp_pos _) outerTarget_pos
lemma collarPc_pos (θ : ℝ) : 0 < collarPc B θ := div_pos (Real.exp_pos _) outerTarget_pos

lemma collarP_sum (θ : ℝ) : collarPa B θ + collarPb B θ + collarPc B θ = 1 := by
  unfold collarPa collarPb collarPc collarC₀
  rw [← add_div, ← add_div]
  have heq : Real.exp (-8 * collarA₀ B θ) + Real.exp (-8 * collarB₀ B θ) +
      Real.exp (-8 * ((m : ℝ) - collarA₀ B θ - collarB₀ B θ)) = outerTarget := B.hr₀_eq θ
  rw [heq, div_self (ne_of_gt outerTarget_pos)]

lemma collarDen_ge (θ : ℝ) : (1 / 3 : ℝ) ≤ collarDen B θ := by
  have hs := collarP_sum B θ
  unfold collarDen
  nlinarith [sq_nonneg (collarPa B θ - collarPb B θ),
    sq_nonneg (collarPb B θ - collarPc B θ), sq_nonneg (collarPc B θ - collarPa B θ)]

lemma collarDen_le (θ : ℝ) : collarDen B θ ≤ 1 := by
  have hs := collarP_sum B θ
  have ha := collarPa_pos B θ; have hb := collarPb_pos B θ; have hc := collarPc_pos B θ
  unfold collarDen
  nlinarith

lemma collarDen_pos (θ : ℝ) : 0 < collarDen B θ := by linarith [collarDen_ge B θ]

lemma collarP_not_all_eq {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m) (θ : ℝ) :
    0 < (collarPa B θ - collarPb B θ) ^ 2 + (collarPb B θ - collarPc B θ) ^ 2 +
      (collarPc B θ - collarPa B θ) ^ 2 := by
  by_contra h
  push Not at h
  have hab : collarPa B θ = collarPb B θ := by
    nlinarith [sq_nonneg (collarPa B θ - collarPb B θ),
      sq_nonneg (collarPb B θ - collarPc B θ), sq_nonneg (collarPc B θ - collarPa B θ)]
  have hbc : collarPb B θ = collarPc B θ := by
    nlinarith [sq_nonneg (collarPa B θ - collarPb B θ),
      sq_nonneg (collarPb B θ - collarPc B θ), sq_nonneg (collarPc B θ - collarPa B θ)]
  have hne : outerTarget ≠ 0 := ne_of_gt outerTarget_pos
  have ha_eq_b : collarA₀ B θ = collarB₀ B θ := by
    have h1 : Real.exp (-8 * collarA₀ B θ) = Real.exp (-8 * collarB₀ B θ) := by
      unfold collarPa collarPb at hab; exact (div_left_inj' hne).mp hab
    linarith [Real.exp_injective h1]
  have hb_eq_c : collarB₀ B θ = collarC₀ B θ := by
    have h1 : Real.exp (-8 * collarB₀ B θ) = Real.exp (-8 * collarC₀ B θ) := by
      unfold collarPb collarPc at hbc; exact (div_left_inj' hne).mp hbc
    linarith [Real.exp_injective h1]
  have ha_m3 : collarA₀ B θ = (m : ℝ) / 3 := by unfold collarC₀ at hb_eq_c; linarith
  have hb_m3 : collarB₀ B θ = (m : ℝ) / 3 := by linarith
  have hlt := phiTri_barycenter_lt hm
  have heq := B.hr₀_eq θ
  change phiTri m (collarA₀ B θ) (collarB₀ B θ) = outerTarget at heq
  rw [ha_m3, hb_m3] at heq
  linarith

lemma collarA₀_deriv (θ : ℝ) : HasDerivAt (collarA₀ B) (collarA₀' B θ) θ :=
  (((B.hr₀_deriv θ).mul (Real.hasDerivAt_cos θ)).const_add ((m : ℝ) / 3)).congr_deriv
    (by unfold collarA₀'; ring)

lemma collarB₀_deriv (θ : ℝ) : HasDerivAt (collarB₀ B) (collarB₀' B θ) θ :=
  (((B.hr₀_deriv θ).mul (Real.hasDerivAt_sin θ)).const_add ((m : ℝ) / 3)).congr_deriv
    (by unfold collarB₀'; ring)

lemma collarC₀_deriv (θ : ℝ) : HasDerivAt (collarC₀ B) (-(collarA₀' B θ + collarB₀' B θ)) θ :=
  (((hasDerivAt_const θ (m : ℝ)).sub (collarA₀_deriv B θ)).sub (collarB₀_deriv B θ)).congr_deriv
    (by ring)

lemma collarP_tangent_orth (θ : ℝ) :
    collarPa B θ * collarA₀' B θ + collarPb B θ * collarB₀' B θ +
      collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ)) = 0 := by
  have hd : HasDerivAt (fun t ↦ phiTri m (collarA₀ B t) (collarB₀ B t))
      (-8 * outerTarget * (collarPa B θ * collarA₀' B θ + collarPb B θ * collarB₀' B θ +
        collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ)))) θ := by
    have ha := ((collarA₀_deriv B θ).const_mul (-8)).exp
    have hb := ((collarB₀_deriv B θ).const_mul (-8)).exp
    have hc := ((collarC₀_deriv B θ).const_mul (-8)).exp
    exact ((ha.add hb).add hc).congr_deriv (by
      unfold collarPa collarPb collarPc collarC₀
      have hne : outerTarget ≠ 0 := ne_of_gt outerTarget_pos
      field_simp [hne]; ring)
  have hconst : (fun t ↦ phiTri m (collarA₀ B t) (collarB₀ B t)) = fun _ ↦ outerTarget :=
    funext B.hr₀_eq
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const θ outerTarget)
  have hne : -8 * outerTarget ≠ 0 := by linarith [outerTarget_pos]
  exact (mul_eq_zero.mp h0).resolve_left hne

lemma hexInner_collarN (θ da db : ℝ) :
    hexInner da db (collarNa B θ) (collarNb B θ) =
      -((collarPa B θ - collarPc B θ) * da + (collarPb B θ - collarPc B θ) * db) /
        collarDen B θ := by
  have hs := collarP_sum B θ
  have hD : collarDen B θ ≠ 0 := ne_of_gt (collarDen_pos B θ)
  unfold hexInner collarNa collarNb
  field_simp [hD]
  linear_combination -(3 * da + 3 * db) * hs

lemma collarN_hexQ_pos {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m) (θ : ℝ) :
    0 < hexQ (collarNa B θ) (collarNb B θ) := by
  have hD := collarDen_pos B θ
  have hs := collarP_sum B θ
  have hpos := collarP_not_all_eq hm B θ
  have heq : hexQ (collarNa B θ) (collarNb B θ) =
      ((collarPa B θ - collarPb B θ) ^ 2 + (collarPb B θ - collarPc B θ) ^ 2 +
       (collarPc B θ - collarPa B θ) ^ 2) / (6 * collarDen B θ ^ 2) := by
    unfold hexQ collarNa collarNb
    have hDne : collarDen B θ ≠ 0 := ne_of_gt hD
    have h1a : 1 - 3 * collarPa B θ = -2 * collarPa B θ + collarPb B θ + collarPc B θ := by linarith
    have h1b : 1 - 3 * collarPb B θ = collarPa B θ - 2 * collarPb B θ + collarPc B θ := by linarith
    rw [h1a, h1b]
    field_simp [hDne]
    ring
  rw [heq]
  positivity

/-- Exact `θ`-derivative of `collarNa B`. -/
noncomputable def collarNa' (θ : ℝ) : ℝ :=
  let pa := collarPa B θ; let pb := collarPb B θ; let pc := collarPc B θ
  let pa' := -8 * pa * collarA₀' B θ
  let pb' := -8 * pb * collarB₀' B θ
  let pc' := -8 * pc * (-(collarA₀' B θ + collarB₀' B θ))
  let D := collarDen B θ
  let D' := 2 * pa * pa' + 2 * pb * pb' + 2 * pc * pc'
  (-3 * pa' * (3 * D) - (1 - 3 * pa) * (3 * D')) / (3 * D) ^ 2

/-- Exact `θ`-derivative of `collarNb B`. -/
noncomputable def collarNb' (θ : ℝ) : ℝ :=
  let pa := collarPa B θ; let pb := collarPb B θ; let pc := collarPc B θ
  let pa' := -8 * pa * collarA₀' B θ
  let pb' := -8 * pb * collarB₀' B θ
  let pc' := -8 * pc * (-(collarA₀' B θ + collarB₀' B θ))
  let D := collarDen B θ
  let D' := 2 * pa * pa' + 2 * pb * pb' + 2 * pc * pc'
  (-3 * pb' * (3 * D) - (1 - 3 * pb) * (3 * D')) / (3 * D) ^ 2

lemma collarNa_deriv (θ : ℝ) : HasDerivAt (collarNa B) (collarNa' B θ) θ := by
  have hpa : HasDerivAt (collarPa B) (-8 * collarPa B θ * collarA₀' B θ) θ :=
    ((((collarA₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget).congr_deriv
      (by unfold collarPa; ring)
  have hpb : HasDerivAt (collarPb B) (-8 * collarPb B θ * collarB₀' B θ) θ :=
    ((((collarB₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget).congr_deriv
      (by unfold collarPb; ring)
  have hpc : HasDerivAt (collarPc B) (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ))) θ :=
    ((((collarC₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget).congr_deriv
      (by unfold collarPc; ring)
  have hD : HasDerivAt (collarDen B)
      (2 * collarPa B θ * (-8 * collarPa B θ * collarA₀' B θ) +
       2 * collarPb B θ * (-8 * collarPb B θ * collarB₀' B θ) +
       2 * collarPc B θ * (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ)))) θ :=
    (((hpa.pow 2).add (hpb.pow 2)).add (hpc.pow 2)).congr_deriv (by norm_num)
  have hnum : HasDerivAt (fun t ↦ 1 - 3 * collarPa B t)
      (-3 * (-8 * collarPa B θ * collarA₀' B θ)) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).sub (hpa.const_mul 3)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t ↦ 3 * collarDen B t)
      (3 * (2 * collarPa B θ * (-8 * collarPa B θ * collarA₀' B θ) +
       2 * collarPb B θ * (-8 * collarPb B θ * collarB₀' B θ) +
       2 * collarPc B θ * (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ))))) θ :=
    hD.const_mul 3
  exact hnum.div hden (ne_of_gt (by linarith [collarDen_pos B θ]))

lemma collarNb_deriv (θ : ℝ) : HasDerivAt (collarNb B) (collarNb' B θ) θ := by
  have hpa : HasDerivAt (collarPa B) (-8 * collarPa B θ * collarA₀' B θ) θ :=
    ((((collarA₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget).congr_deriv
      (by unfold collarPa; ring)
  have hpb : HasDerivAt (collarPb B) (-8 * collarPb B θ * collarB₀' B θ) θ :=
    ((((collarB₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget).congr_deriv
      (by unfold collarPb; ring)
  have hpc : HasDerivAt (collarPc B) (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ))) θ :=
    ((((collarC₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget).congr_deriv
      (by unfold collarPc; ring)
  have hD : HasDerivAt (collarDen B)
      (2 * collarPa B θ * (-8 * collarPa B θ * collarA₀' B θ) +
       2 * collarPb B θ * (-8 * collarPb B θ * collarB₀' B θ) +
       2 * collarPc B θ * (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ)))) θ :=
    (((hpa.pow 2).add (hpb.pow 2)).add (hpc.pow 2)).congr_deriv (by norm_num)
  have hnum : HasDerivAt (fun t ↦ 1 - 3 * collarPb B t)
      (-3 * (-8 * collarPb B θ * collarB₀' B θ)) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).sub (hpb.const_mul 3)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t ↦ 3 * collarDen B t)
      (3 * (2 * collarPa B θ * (-8 * collarPa B θ * collarA₀' B θ) +
       2 * collarPb B θ * (-8 * collarPb B θ * collarB₀' B θ) +
       2 * collarPc B θ * (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ))))) θ :=
    hD.const_mul 3
  exact hnum.div hden (ne_of_gt (by linarith [collarDen_pos B θ]))

lemma collar_det_base_pos {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m) (θ : ℝ) :
    0 < collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ := by
  set pa := collarPa B θ; set pb := collarPb B θ; set pc := collarPc B θ
  set gx := pc - pa; set gy := pc - pb
  have hs := collarP_sum B θ
  have hD := collarDen_pos B θ
  have horth : gx * collarA₀' B θ + gy * collarB₀' B θ = 0 := by
    have h := collarP_tangent_orth B θ
    dsimp only [gx, gy, pa, pb, pc] at h ⊢; linarith
  have hgv_pos : 0 < gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) := by
    have hr := ray_exp_deriv_pos m θ (B.r₀ θ) (B.hr₀_pos θ)
    have heq : gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) =
        B.r₀ θ / (8 * outerTarget) *
          (-8 * (Real.cos θ * Real.exp (-8 * ((m : ℝ) / 3 + B.r₀ θ * Real.cos θ)) +
            Real.sin θ * Real.exp (-8 * ((m : ℝ) / 3 + B.r₀ θ * Real.sin θ)) +
            (-(Real.cos θ + Real.sin θ)) *
              Real.exp (-8 * ((m : ℝ) / 3 + B.r₀ θ * (-(Real.cos θ + Real.sin θ)))))) := by
      have hne : outerTarget ≠ 0 := ne_of_gt outerTarget_pos
      have hc : (m : ℝ) / 3 + B.r₀ θ * (-(Real.cos θ + Real.sin θ)) = collarC₀ B θ := by
        unfold collarC₀ collarA₀ collarB₀; ring
      rw [hc]
      dsimp only [gx, gy, pa, pb, pc]
      unfold collarPa collarPb collarPc collarA₀ collarB₀
      field_simp [hne]; ring
    rw [heq]
    exact mul_pos (div_pos (B.hr₀_pos θ) (by linarith [outerTarget_pos])) hr
  have hdet_v : (B.r₀ θ * Real.cos θ) * collarB₀' B θ -
      (B.r₀ θ * Real.sin θ) * collarA₀' B θ = B.r₀ θ ^ 2 := by
    unfold collarA₀' collarB₀'
    linear_combination B.r₀ θ ^ 2 * Real.cos_sq_add_sin_sq θ
  have hgx_gy : gx ^ 2 + gy ^ 2 ≠ 0 := by
    intro h0
    have h1 : gx = 0 := by nlinarith
    have h2 : gy = 0 := by nlinarith
    have hpos := collarP_not_all_eq hm B θ
    dsimp only [gx, gy, pa, pb, pc] at h1 h2
    nlinarith
  let lam : ℝ := B.r₀ θ ^ 2 / (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ))
  have hlam_pos : 0 < lam := div_pos (sq_pos_of_pos (B.hr₀_pos θ)) hgv_pos
  have ha'_eq : collarA₀' B θ = -lam * gy := by
    have h1 : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * collarA₀' B θ =
        -B.r₀ θ ^ 2 * gy := by
      linear_combination (B.r₀ θ * Real.cos θ) * horth - gy * hdet_v
    have hne : gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) ≠ 0 := ne_of_gt hgv_pos
    apply mul_left_cancel₀ hne
    have hmul : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * lam = B.r₀ θ ^ 2 :=
      mul_div_cancel₀ _ hne
    rw [h1]; linear_combination gy * hmul
  have hb'_eq : collarB₀' B θ = lam * gx := by
    have h1 : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * collarB₀' B θ =
        B.r₀ θ ^ 2 * gx := by
      linear_combination (B.r₀ θ * Real.sin θ) * horth + gx * hdet_v
    have hne : gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) ≠ 0 := ne_of_gt hgv_pos
    apply mul_left_cancel₀ hne
    have hmul : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * lam = B.r₀ θ ^ 2 :=
      mul_div_cancel₀ _ hne
    rw [h1]; linear_combination -gx * hmul
  have hdot : collarNa B θ * gx + collarNb B θ * gy =
      ((pa - pb) ^ 2 + (pb - pc) ^ 2 + (pc - pa) ^ 2) / (3 * collarDen B θ) := by
    have hDne : collarDen B θ ≠ 0 := ne_of_gt hD
    unfold collarNa collarNb
    dsimp only [gx, gy, pa, pb, pc]
    field_simp [hDne]
    linear_combination -(2 * collarPc B θ - collarPa B θ - collarPb B θ) * hs
  rw [ha'_eq, hb'_eq]
  have hsimp : collarNa B θ * (lam * gx) - collarNb B θ * (-lam * gy) =
      lam * (collarNa B θ * gx + collarNb B θ * gy) := by ring
  rw [hsimp, hdot]
  have hpos := collarP_not_all_eq hm B θ
  exact mul_pos hlam_pos (div_pos hpos (by linarith))

lemma collar_det_deriv_nonneg {m : ℕ} (_hm : 4 ≤ m) (B : OuterCollarBase m) (θ : ℝ) :
    0 ≤ collarNa B θ * collarNb' B θ - collarNb B θ * collarNa' B θ := by
  set pa := collarPa B θ; set pb := collarPb B θ; set pc := collarPc B θ
  set gx := pc - pa; set gy := pc - pb
  have hs := collarP_sum B θ
  have hD := collarDen_pos B θ
  have horth : gx * collarA₀' B θ + gy * collarB₀' B θ = 0 := by
    have h := collarP_tangent_orth B θ
    dsimp only [gx, gy, pa, pb, pc] at h ⊢; linarith
  have hgv_pos : 0 < gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) := by
    have hr := ray_exp_deriv_pos m θ (B.r₀ θ) (B.hr₀_pos θ)
    have heq : gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) =
        B.r₀ θ / (8 * outerTarget) *
          (-8 * (Real.cos θ * Real.exp (-8 * ((m : ℝ) / 3 + B.r₀ θ * Real.cos θ)) +
            Real.sin θ * Real.exp (-8 * ((m : ℝ) / 3 + B.r₀ θ * Real.sin θ)) +
            (-(Real.cos θ + Real.sin θ)) *
              Real.exp (-8 * ((m : ℝ) / 3 + B.r₀ θ * (-(Real.cos θ + Real.sin θ)))))) := by
      have hne : outerTarget ≠ 0 := ne_of_gt outerTarget_pos
      have hc : (m : ℝ) / 3 + B.r₀ θ * (-(Real.cos θ + Real.sin θ)) = collarC₀ B θ := by
        unfold collarC₀ collarA₀ collarB₀; ring
      rw [hc]; dsimp only [gx, gy, pa, pb, pc]
      unfold collarPa collarPb collarPc collarA₀ collarB₀; field_simp [hne]; ring
    rw [heq]
    exact mul_pos (div_pos (B.hr₀_pos θ) (by linarith [outerTarget_pos])) hr
  have hdet_v : (B.r₀ θ * Real.cos θ) * collarB₀' B θ -
      (B.r₀ θ * Real.sin θ) * collarA₀' B θ = B.r₀ θ ^ 2 := by
    unfold collarA₀' collarB₀'
    linear_combination B.r₀ θ ^ 2 * Real.cos_sq_add_sin_sq θ
  let lam : ℝ := B.r₀ θ ^ 2 / (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ))
  have hlam_pos : 0 < lam := div_pos (sq_pos_of_pos (B.hr₀_pos θ)) hgv_pos
  have ha'_eq : collarA₀' B θ = -lam * gy := by
    have h1 : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * collarA₀' B θ =
        -B.r₀ θ ^ 2 * gy := by
      linear_combination (B.r₀ θ * Real.cos θ) * horth - gy * hdet_v
    have hne : gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) ≠ 0 := ne_of_gt hgv_pos
    apply mul_left_cancel₀ hne
    have hmul : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * lam = B.r₀ θ ^ 2 :=
      mul_div_cancel₀ _ hne
    rw [h1]; linear_combination gy * hmul
  have hb'_eq : collarB₀' B θ = lam * gx := by
    have h1 : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * collarB₀' B θ =
        B.r₀ θ ^ 2 * gx := by
      linear_combination (B.r₀ θ * Real.sin θ) * horth + gx * hdet_v
    have hne : gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) ≠ 0 := ne_of_gt hgv_pos
    apply mul_left_cancel₀ hne
    have hmul : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * lam = B.r₀ θ ^ 2 :=
      mul_div_cancel₀ _ hne
    rw [h1]; linear_combination -gx * hmul
  have heq : collarNa B θ * collarNb' B θ - collarNb B θ * collarNa' B θ =
      8 * lam * (pa * (pb - pc) ^ 2 + pb * (pc - pa) ^ 2 + pc * (pa - pb) ^ 2) /
        (3 * collarDen B θ ^ 2) := by
    have hDne : collarDen B θ ≠ 0 := ne_of_gt hD
    have h1a' : 1 - 3 * collarPa B θ = -2 * pa + pb + pc := by dsimp only [pa, pb, pc]; linarith
    have h1b' : 1 - 3 * collarPb B θ = pa - 2 * pb + pc := by dsimp only [pa, pb, pc]; linarith
    unfold collarNa collarNb collarNa' collarNb'
    dsimp only
    rw [ha'_eq, hb'_eq, h1a', h1b']
    dsimp only [gx, gy]
    field_simp [hDne]
    unfold collarDen
    dsimp only [pa, pb, pc]
    ring
  rw [heq]
  have hpa := collarPa_pos B θ; have hpb := collarPb_pos B θ; have hpc := collarPc_pos B θ
  have hsum_nn : 0 ≤ pa * (pb - pc) ^ 2 + pb * (pc - pa) ^ 2 + pc * (pa - pb) ^ 2 := by positivity
  exact div_nonneg (mul_nonneg (by positivity) hsum_nn) (by positivity)

/-! ## 3. Global Injectivity and Surjectivity of the Outward Collar Map -/

/-- Strict convexity of `phiTri m` relative to any point `p₀(θ)` on `{phiTri = outerTarget}`. -/
lemma phiTri_strict_convex (θ a b : ℝ) (hne : (a, b) ≠ (collarA₀ B θ, collarB₀ B θ)) :
    outerTarget + 8 * outerTarget * collarDen B θ *
      hexInner (a - collarA₀ B θ) (b - collarB₀ B θ) (collarNa B θ) (collarNb B θ) <
      phiTri m a b := by
  set a₀ := collarA₀ B θ; set b₀ := collarB₀ B θ; set c₀ := collarC₀ B θ
  set c := (m : ℝ) - a - b
  have ha : Real.exp (-8 * a₀) * (1 - 8 * (a - a₀)) ≤ Real.exp (-8 * a) := by
    have h1 := Real.add_one_le_exp (-8 * (a - a₀))
    have h2 : Real.exp (-8 * a) = Real.exp (-8 * a₀) * Real.exp (-8 * (a - a₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]; nlinarith [Real.exp_pos (-8 * a₀)]
  have hb : Real.exp (-8 * b₀) * (1 - 8 * (b - b₀)) ≤ Real.exp (-8 * b) := by
    have h1 := Real.add_one_le_exp (-8 * (b - b₀))
    have h2 : Real.exp (-8 * b) = Real.exp (-8 * b₀) * Real.exp (-8 * (b - b₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]; nlinarith [Real.exp_pos (-8 * b₀)]
  have hc : Real.exp (-8 * c₀) * (1 - 8 * (c - c₀)) ≤ Real.exp (-8 * c) := by
    have h1 := Real.add_one_le_exp (-8 * (c - c₀))
    have h2 : Real.exp (-8 * c) = Real.exp (-8 * c₀) * Real.exp (-8 * (c - c₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]; nlinarith [Real.exp_pos (-8 * c₀)]
  have hstrict :
      Real.exp (-8 * a₀) * (1 - 8 * (a - a₀)) + Real.exp (-8 * b₀) * (1 - 8 * (b - b₀)) +
        Real.exp (-8 * c₀) * (1 - 8 * (c - c₀)) < phiTri m a b := by
    have hab_ne : a ≠ a₀ ∨ b ≠ b₀ := by
      by_contra h0; push Not at h0; exact hne (Prod.ext h0.1 h0.2)
    unfold phiTri
    rcases hab_ne with hane | hbne
    · have h1 : Real.exp (-8 * a₀) * (1 - 8 * (a - a₀)) < Real.exp (-8 * a) := by
        have hlt := Real.add_one_lt_exp (show -8 * (a - a₀) ≠ 0 by intro h; apply hane; linarith)
        have h2 : Real.exp (-8 * a) = Real.exp (-8 * a₀) * Real.exp (-8 * (a - a₀)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h2]; nlinarith [Real.exp_pos (-8 * a₀)]
      linarith
    · have h1 : Real.exp (-8 * b₀) * (1 - 8 * (b - b₀)) < Real.exp (-8 * b) := by
        have hlt := Real.add_one_lt_exp (show -8 * (b - b₀) ≠ 0 by intro h; apply hbne; linarith)
        have h2 : Real.exp (-8 * b) = Real.exp (-8 * b₀) * Real.exp (-8 * (b - b₀)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h2]; nlinarith [Real.exp_pos (-8 * b₀)]
      linarith
  have hlhs :
      outerTarget + 8 * outerTarget * collarDen B θ *
        hexInner (a - a₀) (b - b₀) (collarNa B θ) (collarNb B θ) =
      Real.exp (-8 * a₀) * (1 - 8 * (a - a₀)) + Real.exp (-8 * b₀) * (1 - 8 * (b - b₀)) +
        Real.exp (-8 * c₀) * (1 - 8 * (c - c₀)) := by
    rw [hexInner_collarN B θ (a - a₀) (b - b₀)]
    have hDne : collarDen B θ ≠ 0 := ne_of_gt (collarDen_pos B θ)
    have hTne : outerTarget ≠ 0 := ne_of_gt outerTarget_pos
    have hsum : Real.exp (-8 * a₀) + Real.exp (-8 * b₀) + Real.exp (-8 * c₀) = outerTarget :=
      B.hr₀_eq θ
    unfold collarPa collarPb collarPc
    field_simp [hDne, hTne]
    rw [← hsum]
    dsimp only [a₀, b₀, c, c₀]
    unfold collarC₀
    ring_nf
  linarith

/-- Moving outward along `s * n_Q(θ)` (`s > 0`) strictly exceeds `outerTarget`. -/
lemma phiTri_collar_gt {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m) (θ s : ℝ) (hs : 0 < s) :
    outerTarget < phiTri m (collarA₀ B θ + s * collarNa B θ) (collarB₀ B θ + s * collarNb B θ) := by
  have hQpos := collarN_hexQ_pos hm B θ
  have hne : (collarA₀ B θ + s * collarNa B θ, collarB₀ B θ + s * collarNb B θ) ≠
      (collarA₀ B θ, collarB₀ B θ) := by
    intro h
    have h1 : s * collarNa B θ = 0 := by linarith [congr_arg Prod.fst h]
    have h2 : s * collarNb B θ = 0 := by linarith [congr_arg Prod.snd h]
    have hna : collarNa B θ = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hs)
    have hnb : collarNb B θ = 0 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hs)
    rw [hna, hnb] at hQpos; unfold hexQ at hQpos; norm_num at hQpos
  have hcvx := phiTri_strict_convex B θ (collarA₀ B θ + s * collarNa B θ)
    (collarB₀ B θ + s * collarNb B θ) hne
  have hIn : hexInner (collarA₀ B θ + s * collarNa B θ - collarA₀ B θ)
      (collarB₀ B θ + s * collarNb B θ - collarB₀ B θ) (collarNa B θ) (collarNb B θ) =
      2 * s * hexQ (collarNa B θ) (collarNb B θ) := by
    unfold hexInner hexQ; ring
  rw [hIn] at hcvx
  have hpos : 0 < 8 * outerTarget * collarDen B θ * (2 * s * hexQ (collarNa B θ) (collarNb B θ)) := by
    have := outerTarget_pos; have := collarDen_pos B θ; positivity
  linarith

/-- Global injectivity of `(s, θ) ↦ p₀(θ) + s * n_Q(θ)` on `(0, ∞) × [0, 2π)`. -/
lemma collar_map_injective {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m)
    {s₁ s₂ θ₁ θ₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hθ₁ : θ₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hθ₂ : θ₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hEq : (collarA₀ B θ₁ + s₁ * collarNa B θ₁, collarB₀ B θ₁ + s₁ * collarNb B θ₁) =
           (collarA₀ B θ₂ + s₂ * collarNa B θ₂, collarB₀ B θ₂ + s₂ * collarNb B θ₂)) :
    θ₁ = θ₂ ∧ s₁ = s₂ := by
  set x₁ := collarA₀ B θ₁ + s₁ * collarNa B θ₁
  set y₁ := collarB₀ B θ₁ + s₁ * collarNb B θ₁
  have hp_eq : (collarA₀ B θ₁, collarB₀ B θ₁) = (collarA₀ B θ₂, collarB₀ B θ₂) := by
    by_contra hne
    have h1 := phiTri_strict_convex B θ₁ (collarA₀ B θ₂) (collarB₀ B θ₂) (Ne.symm hne)
    rw [show phiTri m (collarA₀ B θ₂) (collarB₀ B θ₂) = outerTarget from B.hr₀_eq θ₂] at h1
    have hIn1 : hexInner (collarA₀ B θ₂ - collarA₀ B θ₁) (collarB₀ B θ₂ - collarB₀ B θ₁)
        (collarNa B θ₁) (collarNb B θ₁) < 0 := by
      have hpos : 0 < 8 * outerTarget * collarDen B θ₁ :=
        mul_pos (by linarith [outerTarget_pos]) (collarDen_pos B θ₁)
      nlinarith
    have h2 := phiTri_strict_convex B θ₂ (collarA₀ B θ₁) (collarB₀ B θ₁) hne
    rw [show phiTri m (collarA₀ B θ₁) (collarB₀ B θ₁) = outerTarget from B.hr₀_eq θ₁] at h2
    have hIn2 : hexInner (collarA₀ B θ₁ - collarA₀ B θ₂) (collarB₀ B θ₁ - collarB₀ B θ₂)
        (collarNa B θ₂) (collarNb B θ₂) < 0 := by
      have hpos : 0 < 8 * outerTarget * collarDen B θ₂ :=
        mul_pos (by linarith [outerTarget_pos]) (collarDen_pos B θ₂)
      nlinarith
    have hQ1 : hexQ (x₁ - collarA₀ B θ₁) (y₁ - collarB₀ B θ₁) <
        hexQ (x₁ - collarA₀ B θ₂) (y₁ - collarB₀ B θ₂) := by
      have hexp : hexQ (x₁ - collarA₀ B θ₂) (y₁ - collarB₀ B θ₂) =
          hexQ (x₁ - collarA₀ B θ₁) (y₁ - collarB₀ B θ₁) +
          hexQ (collarA₀ B θ₁ - collarA₀ B θ₂) (collarB₀ B θ₁ - collarB₀ B θ₂) -
          s₁ * hexInner (collarA₀ B θ₂ - collarA₀ B θ₁) (collarB₀ B θ₂ - collarB₀ B θ₁)
            (collarNa B θ₁) (collarNb B θ₁) := by
        dsimp only [x₁, y₁]; unfold hexQ hexInner; ring
      have hQpos : 0 ≤ hexQ (collarA₀ B θ₁ - collarA₀ B θ₂) (collarB₀ B θ₁ - collarB₀ B θ₂) :=
        hexQ_nonneg _ _
      nlinarith
    have hQ2 : hexQ (x₁ - collarA₀ B θ₂) (y₁ - collarB₀ B θ₂) <
        hexQ (x₁ - collarA₀ B θ₁) (y₁ - collarB₀ B θ₁) := by
      have hx2 : x₁ = collarA₀ B θ₂ + s₂ * collarNa B θ₂ := congr_arg Prod.fst hEq
      have hy2 : y₁ = collarB₀ B θ₂ + s₂ * collarNb B θ₂ := congr_arg Prod.snd hEq
      have hexp : hexQ (x₁ - collarA₀ B θ₁) (y₁ - collarB₀ B θ₁) =
          hexQ (x₁ - collarA₀ B θ₂) (y₁ - collarB₀ B θ₂) +
          hexQ (collarA₀ B θ₂ - collarA₀ B θ₁) (collarB₀ B θ₂ - collarB₀ B θ₁) -
          s₂ * hexInner (collarA₀ B θ₁ - collarA₀ B θ₂) (collarB₀ B θ₁ - collarB₀ B θ₂)
            (collarNa B θ₂) (collarNb B θ₂) := by
        rw [hx2, hy2]; unfold hexQ hexInner; ring
      have hQpos : 0 ≤ hexQ (collarA₀ B θ₂ - collarA₀ B θ₁) (collarB₀ B θ₂ - collarB₀ B θ₁) :=
        hexQ_nonneg _ _
      nlinarith
    linarith
  have h1 : B.r₀ θ₁ * Real.cos θ₁ = B.r₀ θ₂ * Real.cos θ₂ := by
    have := congr_arg Prod.fst hp_eq; unfold collarA₀ at this; linarith
  have h2 : B.r₀ θ₁ * Real.sin θ₁ = B.r₀ θ₂ * Real.sin θ₂ := by
    have := congr_arg Prod.snd hp_eq; unfold collarB₀ at this; linarith
  have hr_sq : B.r₀ θ₁ ^ 2 = B.r₀ θ₂ ^ 2 := by
    have s1 := Real.cos_sq_add_sin_sq θ₁
    have s2 := Real.cos_sq_add_sin_sq θ₂
    calc B.r₀ θ₁ ^ 2 = (B.r₀ θ₁ * Real.cos θ₁) ^ 2 + (B.r₀ θ₁ * Real.sin θ₁) ^ 2 := by
          linear_combination -B.r₀ θ₁ ^ 2 * s1
      _ = (B.r₀ θ₂ * Real.cos θ₂) ^ 2 + (B.r₀ θ₂ * Real.sin θ₂) ^ 2 := by rw [h1, h2]
      _ = B.r₀ θ₂ ^ 2 := by linear_combination B.r₀ θ₂ ^ 2 * s2
  have hr_eq : B.r₀ θ₁ = B.r₀ θ₂ := by nlinarith [B.hr₀_pos θ₁, B.hr₀_pos θ₂]
  have hr_ne : B.r₀ θ₁ ≠ 0 := ne_of_gt (B.hr₀_pos θ₁)
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr_ne (h1.trans (by rw [hr_eq]))
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hr_ne (h2.trans (by rw [hr_eq]))
  have hsub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin]; nlinarith [Real.cos_sq_add_sin_sq θ₂]
  rw [Real.cos_eq_one_iff] at hsub
  rcases hsub with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have hpi := Real.pi_pos
    have h1' : (-1 : ℝ) < (k : ℝ) := by nlinarith [hθ₁.1, hθ₂.2]
    have h2' : (k : ℝ) < 1 := by nlinarith [hθ₁.2, hθ₂.1]
    have h1z : (-1 : ℤ) < k := by exact_mod_cast h1'
    have h2z : k < 1 := by exact_mod_cast h2'
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul] at hk
  have hθ_eq : θ₁ = θ₂ := by linarith
  subst hθ_eq
  refine ⟨rfl, ?_⟩
  have ha : (s₁ - s₂) * collarNa B θ₁ = 0 := by linarith [congr_arg Prod.fst hEq]
  have hb : (s₁ - s₂) * collarNb B θ₁ = 0 := by linarith [congr_arg Prod.snd hEq]
  by_contra hsne
  have hne0 : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hsne
  have hna := (mul_eq_zero.mp ha).resolve_left hne0
  have hnb := (mul_eq_zero.mp hb).resolve_left hne0
  have hQpos := collarN_hexQ_pos hm B θ₁
  rw [hna, hnb] at hQpos; unfold hexQ at hQpos; norm_num at hQpos

set_option maxHeartbeats 800000 in
-- long compactness and projection argument
/-- Global surjectivity of `(s, θ) ↦ p₀(θ) + s * n_Q(θ)` onto `{outerTarget < phiTri m}`. -/
lemma collar_map_surjective {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m)
    (α β : ℝ) (hgt : outerTarget < phiTri m α β) :
    ∃ s > 0, ∃ θ : ℝ,
      α = collarA₀ B θ + s * collarNa B θ ∧ β = collarB₀ B θ + s * collarNb B θ := by
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | phiTri m p.1 p.2 ≤ outerTarget}
  have hK_closed : IsClosed K := isClosed_le (continuous_phiTri m) continuous_const
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) (m : ℝ) ×ˢ Set.Icc (0 : ℝ) (m : ℝ) := by
    intro p hp
    change phiTri m p.1 p.2 ≤ outerTarget at hp
    have h1 : Real.exp (-8 * p.1) ≤ Real.exp (-22 / 5) := by
      have := Real.exp_pos (-8 * p.2)
      have := Real.exp_pos (-8 * ((m : ℝ) - p.1 - p.2))
      unfold phiTri outerTarget at hp; linarith
    have h2 : Real.exp (-8 * p.2) ≤ Real.exp (-22 / 5) := by
      have := Real.exp_pos (-8 * p.1)
      have := Real.exp_pos (-8 * ((m : ℝ) - p.1 - p.2))
      unfold phiTri outerTarget at hp; linarith
    have h3 : Real.exp (-8 * ((m : ℝ) - p.1 - p.2)) ≤ Real.exp (-22 / 5) := by
      have := Real.exp_pos (-8 * p.1)
      have := Real.exp_pos (-8 * p.2)
      unfold phiTri outerTarget at hp; linarith
    have hp1 : 11 / 20 ≤ p.1 := by linarith [Real.exp_le_exp.mp h1]
    have hp2 : 11 / 20 ≤ p.2 := by linarith [Real.exp_le_exp.mp h2]
    have hp3 : 11 / 20 ≤ (m : ℝ) - p.1 - p.2 := by linarith [Real.exp_le_exp.mp h3]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨((m : ℝ) / 3, (m : ℝ) / 3), le_of_lt (phiTri_barycenter_lt hm)⟩
  let distQ : ℝ × ℝ → ℝ := fun p ↦ hexQ (α - p.1) (β - p.2)
  have hdist_cont : Continuous distQ := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ α - p.1) := continuous_const.sub continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ ↦ β - p.2) := continuous_const.sub continuous_snd
    exact ((h1.pow 2).add (h2.pow 2)).add (h1.mul h2)
  obtain ⟨y, hyK, hy_min⟩ := hK_comp.exists_isMinOn hK_ne hdist_cont.continuousOn
  have hy_ne_x : (α, β) ≠ y := fun h ↦ by
    have h1 : α = y.1 := congr_arg Prod.fst h
    have h2 : β = y.2 := congr_arg Prod.snd h
    rw [h1, h2] at hgt
    linarith [show phiTri m y.1 y.2 ≤ outerTarget from hyK]
  have hy_bdy : phiTri m y.1 y.2 = outerTarget := by
    apply le_antisymm hyK
    by_contra hlt; push Not at hlt
    have hcont : ContinuousAt (fun t : ℝ ↦ phiTri m ((1 - t) * y.1 + t * α) ((1 - t) * y.2 + t * β)) 0 := by
      have h1 : Continuous (fun t : ℝ ↦ ((1 - t) * y.1 + t * α, (1 - t) * y.2 + t * β)) :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).prodMk
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
      exact ((continuous_phiTri m).comp h1).continuousAt
    have h0 : phiTri m ((1 - 0) * y.1 + 0 * α) ((1 - 0) * y.2 + 0 * β) < outerTarget := by
      simpa using hlt
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds h0))
    let t := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_ball : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith [min_le_left (δ / 2) (1 / 2)]
    have hytK : ((1 - t) * y.1 + t * α, (1 - t) * y.2 + t * β) ∈ K := le_of_lt (hmem ht_ball)
    have hge := hy_min hytK
    have hQeq : distQ ((1 - t) * y.1 + t * α, (1 - t) * y.2 + t * β) = (1 - t) ^ 2 * distQ y := by
      dsimp only [distQ]; unfold hexQ; ring
    have hQpos : 0 < distQ y := by
      rcases eq_or_lt_of_le (hexQ_nonneg (α - y.1) (β - y.2)) with h0' | hpos
      · exfalso
        have := (hexQ_eq_zero_iff (α - y.1) (β - y.2)).mp h0'.symm
        exact hy_ne_x (Prod.ext (by linarith) (by linarith))
      · exact hpos
    change distQ y ≤ distQ ((1 - t) * y.1 + t * α, (1 - t) * y.2 + t * β) at hge
    rw [hQeq] at hge
    have hsq_lt : (1 - t) ^ 2 < 1 := by nlinarith
    have hlt_q : (1 - t) ^ 2 * distQ y < 1 * distQ y := mul_lt_mul_of_pos_right hsq_lt hQpos
    linarith
  -- Express `y` on `{phiTri = outerTarget}` as `(collarA₀ B θ, collarB₀ B θ)`.
  have hy_ne_c : y.1 - (m : ℝ) / 3 ≠ 0 ∨ y.2 - (m : ℝ) / 3 ≠ 0 := by
    by_contra h0; push Not at h0
    have h1 : y.1 = (m : ℝ) / 3 := by linarith
    have h2 : y.2 = (m : ℝ) / 3 := by linarith
    rw [h1, h2] at hy_bdy
    linarith [phiTri_barycenter_lt hm]
  let ry := Real.sqrt ((y.1 - (m : ℝ) / 3) ^ 2 + (y.2 - (m : ℝ) / 3) ^ 2)
  have hry_pos : 0 < ry := Real.sqrt_pos.mpr (by
    rcases hy_ne_c with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (y.1 - (m : ℝ) / 3),
      sq_nonneg (y.2 - (m : ℝ) / 3)])
  let z : ℂ := ⟨(y.1 - (m : ℝ) / 3) / ry, (y.2 - (m : ℝ) / 3) / ry⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hsq : ry ^ 2 = (y.1 - (m : ℝ) / 3) ^ 2 + (y.2 - (m : ℝ) / 3) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hne : ry ≠ 0 := ne_of_gt hry_pos
    have h1 : ((y.1 - (m : ℝ) / 3) / ry) ^ 2 + ((y.2 - (m : ℝ) / 3) / ry) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hne)]
    simp [z, h1]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  let θ := Complex.arg z
  have hcos_θ : Real.cos θ = (y.1 - (m : ℝ) / 3) / ry := by
    simpa [θ, z, hz_norm] using Complex.cos_arg hz_ne
  have hsin_θ : Real.sin θ = (y.2 - (m : ℝ) / 3) / ry := by
    simpa [θ, z, hz_norm] using Complex.sin_arg z
  have hy1 : y.1 = (m : ℝ) / 3 + ry * Real.cos θ := by
    rw [hcos_θ, mul_div_cancel₀ _ (ne_of_gt hry_pos)]; ring
  have hy2 : y.2 = (m : ℝ) / 3 + ry * Real.sin θ := by
    rw [hsin_θ, mul_div_cancel₀ _ (ne_of_gt hry_pos)]; ring
  have hry_eq : ry = B.r₀ θ := by
    by_contra hne
    have hmono_ray : StrictMonoOn (fun r ↦ phiTri m ((m : ℝ) / 3 + r * Real.cos θ)
        ((m : ℝ) / 3 + r * Real.sin θ)) (Set.Ici (0 : ℝ)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · have h1 : Continuous (fun r : ℝ ↦ ((m : ℝ) / 3 + r * Real.cos θ,
            (m : ℝ) / 3 + r * Real.sin θ)) :=
          (continuous_const.add (continuous_id.mul continuous_const)).prodMk
            (continuous_const.add (continuous_id.mul continuous_const))
        exact ((continuous_phiTri m).comp h1).continuousOn
      · intro r hr
        rw [interior_Ici] at hr
        have hd : HasDerivAt (fun u ↦ phiTri m ((m : ℝ) / 3 + u * Real.cos θ)
            ((m : ℝ) / 3 + u * Real.sin θ))
            (-8 * (Real.cos θ * Real.exp (-8 * ((m : ℝ) / 3 + r * Real.cos θ)) +
              Real.sin θ * Real.exp (-8 * ((m : ℝ) / 3 + r * Real.sin θ)) +
              (-(Real.cos θ + Real.sin θ)) *
                Real.exp (-8 * ((m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ)))))) r := by
          have ha : HasDerivAt (fun u ↦ -8 * ((m : ℝ) / 3 + u * Real.cos θ)) (-8 * Real.cos θ) r :=
            ((((hasDerivAt_id r).mul_const (Real.cos θ)).const_add ((m : ℝ) / 3)).const_mul (-8)).congr_deriv
              (by ring)
          have hb : HasDerivAt (fun u ↦ -8 * ((m : ℝ) / 3 + u * Real.sin θ)) (-8 * Real.sin θ) r :=
            ((((hasDerivAt_id r).mul_const (Real.sin θ)).const_add ((m : ℝ) / 3)).const_mul (-8)).congr_deriv
              (by ring)
          have hc : HasDerivAt (fun u ↦ -8 * ((m : ℝ) - ((m : ℝ) / 3 + u * Real.cos θ) -
              ((m : ℝ) / 3 + u * Real.sin θ))) (-8 * (-(Real.cos θ + Real.sin θ))) r := by
            have h1 := ((hasDerivAt_id r).mul_const (Real.cos θ)).const_add ((m : ℝ) / 3)
            have h2 := ((hasDerivAt_id r).mul_const (Real.sin θ)).const_add ((m : ℝ) / 3)
            exact ((((hasDerivAt_const r (m : ℝ)).sub h1).sub h2).const_mul (-8)).congr_deriv (by ring)
          exact ((ha.exp.add hb.exp).add hc.exp).congr_deriv (by
            have hceq : (m : ℝ) - ((m : ℝ) / 3 + r * Real.cos θ) - ((m : ℝ) / 3 + r * Real.sin θ) =
                (m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ)) := by ring
            rw [hceq]; ring)
        rw [hd.deriv]
        exact ray_exp_deriv_pos m θ r hr
    have hEq := hmono_ray.injOn (le_of_lt hry_pos) (le_of_lt (B.hr₀_pos θ))
      (by rw [← hy1, ← hy2, hy_bdy, B.hr₀_eq θ])
    exact hne hEq
  have hy_eq : y = (collarA₀ B θ, collarB₀ B θ) := Prod.ext (by rw [hy1, hry_eq]; rfl)
    (by rw [hy2, hry_eq]; rfl)
  -- First-order optimality along `t ↦ p₀(t)` gives `⟨x - p₀(θ), p₀'(θ)⟩_Q = 0`.
  have hloc : IsLocalMin (fun t ↦ distQ (collarA₀ B t, collarB₀ B t)) θ :=
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [← hy_eq]
      exact hy_min (le_of_eq (B.hr₀_eq t))
  have hd_dist : HasDerivAt (fun t ↦ distQ (collarA₀ B t, collarB₀ B t))
      (-hexInner (α - collarA₀ B θ) (β - collarB₀ B θ) (collarA₀' B θ) (collarB₀' B θ)) θ := by
    have h1 : HasDerivAt (fun t ↦ α - collarA₀ B t) (-collarA₀' B θ) θ :=
      ((hasDerivAt_const θ α).sub (collarA₀_deriv B θ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ β - collarB₀ B t) (-collarB₀' B θ) θ :=
      ((hasDerivAt_const θ β).sub (collarB₀_deriv B θ)).congr_deriv (by ring)
    exact (((h1.pow 2).add (h2.pow 2)).add (h1.mul h2)).congr_deriv (by
      unfold hexInner; norm_num; ring)
  have horth_x : hexInner (α - collarA₀ B θ) (β - collarB₀ B θ) (collarA₀' B θ) (collarB₀' B θ) = 0 := by
    have h0 := hloc.hasDerivAt_eq_zero hd_dist; linarith
  have horth_n : hexInner (collarNa B θ) (collarNb B θ) (collarA₀' B θ) (collarB₀' B θ) = 0 := by
    have h := hexInner_collarN B θ (collarA₀' B θ) (collarB₀' B θ)
    have hsym : hexInner (collarNa B θ) (collarNb B θ) (collarA₀' B θ) (collarB₀' B θ) =
        hexInner (collarA₀' B θ) (collarB₀' B θ) (collarNa B θ) (collarNb B θ) := by
      unfold hexInner; ring
    rw [hsym, h]
    have ht := collarP_tangent_orth B θ
    have hnum : (collarPa B θ - collarPc B θ) * collarA₀' B θ +
        (collarPb B θ - collarPc B θ) * collarB₀' B θ = 0 := by linarith
    rw [hnum]; simp
  -- Since `p₀'(θ) ≠ 0`, `x - p₀(θ)` is parallel to `n_Q(θ)`.
  have hdet_n := collar_det_base_pos hm B θ
  let s : ℝ := ((α - collarA₀ B θ) * collarB₀' B θ - (β - collarB₀ B θ) * collarA₀' B θ) /
      (collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ)
  have hpar : (α - collarA₀ B θ) * collarNb B θ - (β - collarB₀ B θ) * collarNa B θ = 0 := by
    set W1 := 2 * collarA₀' B θ + collarB₀' B θ
    set W2 := collarA₀' B θ + 2 * collarB₀' B θ
    have hW1 : (α - collarA₀ B θ) * W1 + (β - collarB₀ B θ) * W2 = 0 := by
      unfold hexInner at horth_x; dsimp only [W1, W2]; linarith
    have hW2 : collarNa B θ * W1 + collarNb B θ * W2 = 0 := by
      unfold hexInner at horth_n; dsimp only [W1, W2]; linarith
    have hWne : W1 ≠ 0 ∨ W2 ≠ 0 := by
      by_contra h0; push Not at h0
      have h1 : collarA₀' B θ = 0 := by dsimp only [W1, W2] at h0; linarith
      have h2 : collarB₀' B θ = 0 := by dsimp only [W1, W2] at h0; linarith
      rw [h1, h2] at hdet_n; norm_num at hdet_n
    rcases hWne with h1 | h2
    · apply (mul_eq_zero.mp (show ((α - collarA₀ B θ) * collarNb B θ -
        (β - collarB₀ B θ) * collarNa B θ) * W1 = 0 by
        linear_combination collarNb B θ * hW1 - (β - collarB₀ B θ) * hW2)).resolve_right h1
    · apply (mul_eq_zero.mp (show ((α - collarA₀ B θ) * collarNb B θ -
        (β - collarB₀ B θ) * collarNa B θ) * W2 = 0 by
        linear_combination (α - collarA₀ B θ) * hW2 - collarNa B θ * hW1)).resolve_right h2
  have hα_eq : α = collarA₀ B θ + s * collarNa B θ := by
    have hne : collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ ≠ 0 := ne_of_gt hdet_n
    have hmul : (α - collarA₀ B θ) * (collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ) =
        ((α - collarA₀ B θ) * collarB₀' B θ - (β - collarB₀ B θ) * collarA₀' B θ) * collarNa B θ := by
      linear_combination -collarA₀' B θ * hpar
    have hdiv : α - collarA₀ B θ = s * collarNa B θ := by
      rw [eq_comm, mul_comm]; dsimp only [s]; rw [mul_div_assoc', div_eq_iff hne]
      linarith [hmul]
    linarith
  have hβ_eq : β = collarB₀ B θ + s * collarNb B θ := by
    have hne : collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ ≠ 0 := ne_of_gt hdet_n
    have hmul : (β - collarB₀ B θ) * (collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ) =
        ((α - collarA₀ B θ) * collarB₀' B θ - (β - collarB₀ B θ) * collarA₀' B θ) * collarNb B θ := by
      linear_combination -collarB₀' B θ * hpar
    have hdiv : β - collarB₀ B θ = s * collarNb B θ := by
      rw [eq_comm, mul_comm]; dsimp only [s]; rw [mul_div_assoc', div_eq_iff hne]
      linarith [hmul]
    linarith
  have hs_pos : 0 < s := by
    by_contra hle; push Not at hle
    have hs_neg : s < 0 := lt_of_le_of_ne hle (fun h0 ↦ by
      rw [h0, zero_mul, add_zero] at hα_eq hβ_eq
      exact hy_ne_x (by rw [hy_eq, hα_eq, hβ_eq]))
    -- For small `t > 0`, `y + t * s * n_Q` has `phiTri < outerTarget`, contradicting minimality of `y`.
    have hd_phi : HasDerivAt (fun t ↦ phiTri m (collarA₀ B θ + t * (s * collarNa B θ))
        (collarB₀ B θ + t * (s * collarNb B θ)))
        (8 * outerTarget * collarDen B θ * (2 * s * hexQ (collarNa B θ) (collarNb B θ))) 0 := by
      have ha : HasDerivAt (fun t ↦ -8 * (collarA₀ B θ + t * (s * collarNa B θ)))
          (-8 * (s * collarNa B θ)) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const (s * collarNa B θ)).const_add
          (collarA₀ B θ)).const_mul (-8)).congr_deriv (by ring)
      have hb : HasDerivAt (fun t ↦ -8 * (collarB₀ B θ + t * (s * collarNb B θ)))
          (-8 * (s * collarNb B θ)) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const (s * collarNb B θ)).const_add
          (collarB₀ B θ)).const_mul (-8)).congr_deriv (by ring)
      have hc : HasDerivAt (fun t ↦ -8 * ((m : ℝ) - (collarA₀ B θ + t * (s * collarNa B θ)) -
          (collarB₀ B θ + t * (s * collarNb B θ))))
          (-8 * (-(s * collarNa B θ + s * collarNb B θ))) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (s * collarNa B θ)).const_add (collarA₀ B θ)
        have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const (s * collarNb B θ)).const_add (collarB₀ B θ)
        exact ((((hasDerivAt_const (0 : ℝ) (m : ℝ)).sub h1).sub h2).const_mul (-8)).congr_deriv (by ring)
      exact ((ha.exp.add hb.exp).add hc.exp).congr_deriv (by
        have hIn := hexInner_collarN B θ (s * collarNa B θ) (s * collarNb B θ)
        have hIn2 : hexInner (s * collarNa B θ) (s * collarNb B θ) (collarNa B θ) (collarNb B θ) =
            2 * s * hexQ (collarNa B θ) (collarNb B θ) := by unfold hexInner hexQ; ring
        rw [← hIn2, hIn]
        have hDne : collarDen B θ ≠ 0 := ne_of_gt (collarDen_pos B θ)
        have hTne : outerTarget ≠ 0 := ne_of_gt outerTarget_pos
        unfold collarPa collarPb collarPc collarC₀
        simp only [zero_mul, add_zero]
        field_simp [hDne, hTne]; ring)
    have hd_neg : 8 * outerTarget * collarDen B θ * (2 * s * hexQ (collarNa B θ) (collarNb B θ)) < 0 := by
      have hpos1 : 0 < 8 * outerTarget * collarDen B θ := by
        have := outerTarget_pos; have := collarDen_pos B θ; positivity
      have hneg1 : 2 * s * hexQ (collarNa B θ) (collarNb B θ) < 0 := by
        have := collarN_hexQ_pos hm B θ; nlinarith
      nlinarith
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd_phi).eventually (gt_mem_nhds hd_neg)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hslope
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith [min_le_left (ε / 2) (1 / 2)]
    have ht_slope : t⁻¹ * (phiTri m (collarA₀ B θ + t * (s * collarNa B θ))
        (collarB₀ B θ + t * (s * collarNb B θ)) -
        phiTri m (collarA₀ B θ + 0 * (s * collarNa B θ))
          (collarB₀ B θ + 0 * (s * collarNb B θ))) < 0 := by
      have h := hsub ⟨ht_ball, ne_of_gt ht_pos⟩
      simpa [smul_eq_mul] using h
    have ht_phi : phiTri m (collarA₀ B θ + t * (s * collarNa B θ))
        (collarB₀ B θ + t * (s * collarNb B θ)) < outerTarget := by
      have h0 : phiTri m (collarA₀ B θ + 0 * (s * collarNa B θ))
          (collarB₀ B θ + 0 * (s * collarNb B θ)) = outerTarget := by
        simp only [zero_mul, add_zero]; exact B.hr₀_eq θ
      rw [h0] at ht_slope
      have hinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
      nlinarith
    have hytK : (collarA₀ B θ + t * (s * collarNa B θ),
        collarB₀ B θ + t * (s * collarNb B θ)) ∈ K := le_of_lt ht_phi
    have hge := hy_min hytK
    change distQ y ≤ distQ (collarA₀ B θ + t * (s * collarNa B θ),
      collarB₀ B θ + t * (s * collarNb B θ)) at hge
    have hQ1 : distQ y = s ^ 2 * hexQ (collarNa B θ) (collarNb B θ) := by
      rw [hy_eq]; dsimp only [distQ]; rw [hα_eq, hβ_eq]; unfold hexQ; ring
    have hQ2 : distQ (collarA₀ B θ + t * (s * collarNa B θ),
        collarB₀ B θ + t * (s * collarNb B θ)) =
        (1 - t) ^ 2 * (s ^ 2 * hexQ (collarNa B θ) (collarNb B θ)) := by
      dsimp only [distQ]; rw [hα_eq, hβ_eq]; unfold hexQ; ring
    rw [hQ1, hQ2] at hge
    have hQpos : 0 < s ^ 2 * hexQ (collarNa B θ) (collarNb B θ) :=
      mul_pos (sq_pos_of_ne_zero (ne_of_lt hs_neg)) (collarN_hexQ_pos hm B θ)
    have hsq_lt : (1 - t) ^ 2 < 1 := by nlinarith
    have hlt_q : (1 - t) ^ 2 * (s ^ 2 * hexQ (collarNa B θ) (collarNb B θ)) <
        1 * (s ^ 2 * hexQ (collarNa B θ) (collarNb B θ)) :=
      mul_lt_mul_of_pos_right hsq_lt hQpos
    linarith
  exact ⟨s, hs_pos, θ, hα_eq, hβ_eq⟩

end CollarGeometry

end LogarithmicRigidity
