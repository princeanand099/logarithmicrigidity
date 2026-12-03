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

private lemma exp_ge_pow_add_one {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    (1 + x / (n : ℝ)) ^ n ≤ Real.exp x := by
  have h1 : 1 + x / (n : ℝ) ≤ Real.exp (x / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (n : ℝ))]
  have hnn : 0 ≤ 1 + x / (n : ℝ) := by positivity
  have hpow := pow_le_pow_left₀ hnn h1 n
  rw [← Real.exp_nat_mul] at hpow
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hmul : (n : ℝ) * (x / (n : ℝ)) = x := mul_div_cancel₀ x hne
  rwa [hmul] at hpow

private lemma exp_72_100_gt : (2004 / 1000 : ℝ) < Real.exp (72 / 100) := by
  have h := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 72 / 100) 10 (by norm_num)
  have hnum : (2004 / 1000 : ℝ) < (1 + (72 / 100 : ℝ) / (10 : ℕ)) ^ 10 := by norm_num
  linarith

private lemma exp_16_10_gt : (25 / 6 : ℝ) < Real.exp (16 / 10) := by
  have h := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 16 / 10) 8 (by norm_num)
  have hnum : (25 / 6 : ℝ) < (1 + (16 / 10 : ℝ) / (8 : ℕ)) ^ 8 := by norm_num
  linarith

private lemma exp_24_10_gt : (11 : ℝ) < Real.exp (24 / 10) := by
  have h := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 24 / 10) 48 (by norm_num)
  have hnum : (11 : ℝ) < (1 + (24 / 10 : ℝ) / (48 : ℕ)) ^ 48 := by norm_num
  linarith

private lemma exp_88_10_gt : (1000 : ℝ) < Real.exp (88 / 10) := by
  have h := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 88 / 10) 20 (by norm_num)
  have hnum : (1000 : ℝ) < (1 + (88 / 10 : ℝ) / (20 : ℕ)) ^ 20 := by norm_num
  linarith

private lemma exists_nat_abs_sub_le_half {u : ℝ} {M : ℕ} (hlo : (1 / 2 : ℝ) ≤ u)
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

private lemma exists_even_nat_abs_sub_le_one {u : ℝ} {m : ℕ} (heven : Even m)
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

private lemma sq_sub_even_ge_neg_three_quarters (u : ℝ) (k j : ℕ)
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
      · have hd_eq : d = u - ((2 * k : ℕ) : ℝ) := by rw [abs_of_neg hneg]; ring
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
    have hc := Real.continuous_cos.comp continuous_fst
    have hs := Real.continuous_sin.comp continuous_fst
    have hnc := (hc.add hs).neg
    have ea := Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (continuous_snd.mul hc)))
    have eb := Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (continuous_snd.mul hs)))
    have ec := Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (continuous_snd.mul hnc)))
    exact continuous_const.mul (((hc.mul ea).add (hs.mul eb)).add (hnc.mul ec))
  have hgθ_cont : Continuous (fun p : ℝ × ℝ ↦ g_θ p.1 p.2) := by
    have hc := Real.continuous_cos.comp continuous_fst
    have hs := Real.continuous_sin.comp continuous_fst
    have hnc := (hc.add hs).neg
    have ea := Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (continuous_snd.mul hc)))
    have eb := Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (continuous_snd.mul hs)))
    have ec := Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (continuous_snd.mul hnc)))
    exact (continuous_const.mul continuous_snd).mul
      (((hs.neg.mul ea).add (hc.mul eb)).add ((hs.sub hc).mul ec))
  have hg_dr : ∀ θ r, HasDerivAt (fun u ↦ g θ u) (g_r θ r) r := fun θ r ↦ by
    have ha : HasDerivAt (fun u ↦ -8 * ((m : ℝ) / 3 + u * Real.cos θ)) (-8 * Real.cos θ) r := by
      convert (((hasDerivAt_id r).mul_const (Real.cos θ)).const_add ((m : ℝ) / 3)).const_mul (-8)
        using 1; ring
    have hb : HasDerivAt (fun u ↦ -8 * ((m : ℝ) / 3 + u * Real.sin θ)) (-8 * Real.sin θ) r := by
      convert (((hasDerivAt_id r).mul_const (Real.sin θ)).const_add ((m : ℝ) / 3)).const_mul (-8)
        using 1; ring
    have hc : HasDerivAt (fun u ↦ -8 * ((m : ℝ) - ((m : ℝ) / 3 + u * Real.cos θ) -
        ((m : ℝ) / 3 + u * Real.sin θ))) (-8 * (-(Real.cos θ + Real.sin θ))) r := by
      have h1 := ((hasDerivAt_id r).mul_const (Real.cos θ)).const_add ((m : ℝ) / 3)
      have h2 := ((hasDerivAt_id r).mul_const (Real.sin θ)).const_add ((m : ℝ) / 3)
      convert (((hasDerivAt_const r (m : ℝ)).sub h1).sub h2).const_mul (-8) using 1; ring
    have hsum := ((ha.exp.add hb.exp).add hc.exp).sub_const outerTarget
    convert hsum using 1
    have hceq : (m : ℝ) - ((m : ℝ) / 3 + r * Real.cos θ) - ((m : ℝ) / 3 + r * Real.sin θ) =
        (m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ)) := by ring
    dsimp only [g_r]; rw [hceq]; ring
  have hg_dθ : ∀ θ r, HasDerivAt (fun t ↦ g t r) (g_θ θ r) θ := fun θ r ↦ by
    have ha : HasDerivAt (fun t ↦ -8 * ((m : ℝ) / 3 + r * Real.cos t))
        (-8 * r * (-Real.sin θ)) θ := by
      convert (((Real.hasDerivAt_cos θ).const_mul r).const_add ((m : ℝ) / 3)).const_mul (-8)
        using 1; ring
    have hb : HasDerivAt (fun t ↦ -8 * ((m : ℝ) / 3 + r * Real.sin t))
        (-8 * r * Real.cos θ) θ := by
      convert (((Real.hasDerivAt_sin θ).const_mul r).const_add ((m : ℝ) / 3)).const_mul (-8)
        using 1; ring
    have hc : HasDerivAt (fun t ↦ -8 * ((m : ℝ) - ((m : ℝ) / 3 + r * Real.cos t) -
        ((m : ℝ) / 3 + r * Real.sin t))) (-8 * r * (Real.sin θ - Real.cos θ)) θ := by
      have h1 := ((Real.hasDerivAt_cos θ).const_mul r).const_add ((m : ℝ) / 3)
      have h2 := ((Real.hasDerivAt_sin θ).const_mul r).const_add ((m : ℝ) / 3)
      convert (((hasDerivAt_const θ (m : ℝ)).sub h1).sub h2).const_mul (-8) using 1; ring
    have hsum := ((ha.exp.add hb.exp).add hc.exp).sub_const outerTarget
    convert hsum using 1
    have hceq : (m : ℝ) - ((m : ℝ) / 3 + r * Real.cos θ) - ((m : ℝ) / 3 + r * Real.sin θ) =
        (m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ)) := by ring
    dsimp only [g_θ]; rw [hceq]; ring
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
    apply hr₀_uniq (θ + 2 * Real.pi) (r₀ θ) (le_of_lt (hr₀_mem θ).1)
    dsimp only [g]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]; exact hr₀_zero θ
  have hr₀_cont : Continuous r₀ := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let r₁ := r₀ θ₀
    let ε' := min (ε / 2) (r₁ / 2)
    have hε'_pos : 0 < ε' := by have := (hr₀_mem θ₀).1; positivity
    have hlo_lt : g θ₀ (r₁ - ε') < 0 := by
      have h1 : 0 ≤ r₁ - ε' := by linarith [min_le_right (ε / 2) (r₁ / 2), (hr₀_mem θ₀).1]
      have := hmono θ₀ h1 (le_of_lt (hr₀_mem θ₀).1) (by linarith)
      rwa [hr₀_zero θ₀] at this
    have hhi_gt : 0 < g θ₀ (r₁ + ε') := by
      have := hmono θ₀ (le_of_lt (hr₀_mem θ₀).1) (by linarith [(hr₀_mem θ₀).1]) (by linarith)
      rwa [hr₀_zero θ₀] at this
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
      have := (hmono θ).monotoneOn (by linarith [(hr₀_mem θ₀).1]) (le_of_lt (hr₀_mem θ).1) hge
      rw [hr₀_zero θ] at this; linarith
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith
  let r₀' : ℝ → ℝ := fun θ ↦ -g_θ θ (r₀ θ) / g_r θ (r₀ θ)
  have hr₀_deriv : ∀ θ, HasDerivAt r₀ (r₀' θ) θ := fun θ ↦
    hasDerivAt_implicit_1d (fun p ↦ g p.1 p.2) (fun p ↦ g_θ p.1 p.2) (fun p ↦ g_r p.1 p.2)
      r₀ θ (fun p ↦ hg_dθ p.1 p.2) (fun p ↦ hg_dr p.1 p.2)
      hgθ_cont.continuousAt hgr_cont.continuousAt hr₀_cont.continuousAt hr₀_zero
      (ne_of_gt (ray_exp_deriv_pos m θ (r₀ θ) (hr₀_mem θ).1))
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

lemma collarA₀_deriv (θ : ℝ) : HasDerivAt (collarA₀ B) (collarA₀' B θ) θ := by
  have h := ((B.hr₀_deriv θ).mul (Real.hasDerivAt_cos θ)).const_add ((m : ℝ) / 3)
  convert h using 1; unfold collarA₀'; ring

lemma collarB₀_deriv (θ : ℝ) : HasDerivAt (collarB₀ B) (collarB₀' B θ) θ := by
  have h := ((B.hr₀_deriv θ).mul (Real.hasDerivAt_sin θ)).const_add ((m : ℝ) / 3)
  convert h using 1; unfold collarB₀'; ring

lemma collarC₀_deriv (θ : ℝ) : HasDerivAt (collarC₀ B) (-(collarA₀' B θ + collarB₀' B θ)) θ := by
  have h := ((hasDerivAt_const θ (m : ℝ)).sub (collarA₀_deriv B θ)).sub (collarB₀_deriv B θ)
  convert h using 1; ring

lemma collarP_tangent_orth (θ : ℝ) :
    collarPa B θ * collarA₀' B θ + collarPb B θ * collarB₀' B θ +
      collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ)) = 0 := by
  have hd : HasDerivAt (fun t ↦ phiTri m (collarA₀ B t) (collarB₀ B t))
      (-8 * outerTarget * (collarPa B θ * collarA₀' B θ + collarPb B θ * collarB₀' B θ +
        collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ)))) θ := by
    have ha := ((collarA₀_deriv B θ).const_mul (-8)).exp
    have hb := ((collarB₀_deriv B θ).const_mul (-8)).exp
    have hc := ((collarC₀_deriv B θ).const_mul (-8)).exp
    convert (ha.add hb).add hc using 1
    unfold collarPa collarPb collarPc collarC₀
    have hne : outerTarget ≠ 0 := ne_of_gt outerTarget_pos
    field_simp [hne]; ring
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
  linear_combination (-da - db) * hs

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
  have hpa : HasDerivAt (collarPa B) (-8 * collarPa B θ * collarA₀' B θ) θ := by
    have h := (((collarA₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget
    convert h using 1; unfold collarPa; ring
  have hpb : HasDerivAt (collarPb B) (-8 * collarPb B θ * collarB₀' B θ) θ := by
    have h := (((collarB₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget
    convert h using 1; unfold collarPb; ring
  have hpc : HasDerivAt (collarPc B) (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ))) θ := by
    have h := (((collarC₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget
    convert h using 1; unfold collarPc; ring
  have hD : HasDerivAt (collarDen B)
      (2 * collarPa B θ * (-8 * collarPa B θ * collarA₀' B θ) +
       2 * collarPb B θ * (-8 * collarPb B θ * collarB₀' B θ) +
       2 * collarPc B θ * (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ)))) θ := by
    have h1 := ((hpa.pow 2).add (hpb.pow 2)).add (hpc.pow 2)
    convert h1 using 1; ring
  have hnum : HasDerivAt (fun t ↦ 1 - 3 * collarPa B t)
      (-3 * (-8 * collarPa B θ * collarA₀' B θ)) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).sub (hpa.const_mul 3) using 1; ring
  have hden : HasDerivAt (fun t ↦ 3 * collarDen B t)
      (3 * (2 * collarPa B θ * (-8 * collarPa B θ * collarA₀' B θ) +
       2 * collarPb B θ * (-8 * collarPb B θ * collarB₀' B θ) +
       2 * collarPc B θ * (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ))))) θ :=
    hD.const_mul 3
  exact hnum.div hden (ne_of_gt (by linarith [collarDen_pos B θ]))

lemma collarNb_deriv (θ : ℝ) : HasDerivAt (collarNb B) (collarNb' B θ) θ := by
  have hpa : HasDerivAt (collarPa B) (-8 * collarPa B θ * collarA₀' B θ) θ := by
    have h := (((collarA₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget
    convert h using 1; unfold collarPa; ring
  have hpb : HasDerivAt (collarPb B) (-8 * collarPb B θ * collarB₀' B θ) θ := by
    have h := (((collarB₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget
    convert h using 1; unfold collarPb; ring
  have hpc : HasDerivAt (collarPc B) (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ))) θ := by
    have h := (((collarC₀_deriv B θ).const_mul (-8)).exp).div_const outerTarget
    convert h using 1; unfold collarPc; ring
  have hD : HasDerivAt (collarDen B)
      (2 * collarPa B θ * (-8 * collarPa B θ * collarA₀' B θ) +
       2 * collarPb B θ * (-8 * collarPb B θ * collarB₀' B θ) +
       2 * collarPc B θ * (-8 * collarPc B θ * (-(collarA₀' B θ + collarB₀' B θ)))) θ := by
    have h1 := ((hpa.pow 2).add (hpb.pow 2)).add (hpc.pow 2)
    convert h1 using 1; ring
  have hnum : HasDerivAt (fun t ↦ 1 - 3 * collarPb B t)
      (-3 * (-8 * collarPb B θ * collarB₀' B θ)) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).sub (hpb.const_mul 3) using 1; ring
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
    dsimp only [lam]; field_simp [hne]; linarith
  have hb'_eq : collarB₀' B θ = lam * gx := by
    have h1 : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * collarB₀' B θ =
        B.r₀ θ ^ 2 * gx := by
      linear_combination (B.r₀ θ * Real.sin θ) * horth + gx * hdet_v
    have hne : gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) ≠ 0 := ne_of_gt hgv_pos
    dsimp only [lam]; field_simp [hne]; linarith
  have hdot : collarNa B θ * gx + collarNb B θ * gy =
      ((pa - pb) ^ 2 + (pb - pc) ^ 2 + (pc - pa) ^ 2) / (3 * collarDen B θ) := by
    have hDne : collarDen B θ ≠ 0 := ne_of_gt hD
    unfold collarNa collarNb
    dsimp only [gx, gy, pa, pb, pc]
    field_simp [hDne]
    linear_combination (2 * pc - pa - pb) * (hs - 1)
  rw [ha'_eq, hb'_eq]
  have hsimp : collarNa B θ * (lam * gx) - collarNb B θ * (-lam * gy) =
      lam * (collarNa B θ * gx + collarNb B θ * gy) := by ring
  rw [hsimp, hdot]
  have hpos := collarP_not_all_eq hm B θ
  exact mul_pos hlam_pos (div_pos hpos (by linarith))

lemma collar_det_deriv_nonneg {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m) (θ : ℝ) :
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
    dsimp only [lam]; field_simp [hne]; linarith
  have hb'_eq : collarB₀' B θ = lam * gx := by
    have h1 : (gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ)) * collarB₀' B θ =
        B.r₀ θ ^ 2 * gx := by
      linear_combination (B.r₀ θ * Real.sin θ) * horth + gx * hdet_v
    have hne : gx * (B.r₀ θ * Real.cos θ) + gy * (B.r₀ θ * Real.sin θ) ≠ 0 := ne_of_gt hgv_pos
    dsimp only [lam]; field_simp [hne]; linarith
  have heq : collarNa B θ * collarNb' B θ - collarNb B θ * collarNa' B θ =
      8 * lam * (pa * (pb - pc) ^ 2 + pb * (pc - pa) ^ 2 + pc * (pa - pb) ^ 2) /
        (3 * collarDen B θ ^ 2) := by
    have hDne : collarDen B θ ≠ 0 := ne_of_gt hD
    have h1a : 1 - 3 * pa = -2 * pa + pb + pc := by dsimp only [pa, pb, pc]; linarith
    have h1b : 1 - 3 * pb = pa - 2 * pb + pc := by dsimp only [pa, pb, pc]; linarith
    unfold collarNa collarNb collarNa' collarNb'
    rw [ha'_eq, hb'_eq]
    dsimp only [gx, gy]
    change ((-2 * pa + pb + pc) / (3 * collarDen B θ)) * _ -
      ((pa - 2 * pb + pc) / (3 * collarDen B θ)) * _ = _
    have h1a' : 1 - 3 * collarPa B θ = -2 * pa + pb + pc := h1a
    have h1b' : 1 - 3 * collarPb B θ = pa - 2 * pb + pc := h1b
    rw [h1a', h1b']
    field_simp [hDne]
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
    dsimp only [c, c₀]
    field_simp [hDne, hTne]
    linear_combination -hsum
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
    nlinarith
  have hr_eq : B.r₀ θ₁ = B.r₀ θ₂ := by nlinarith [B.hr₀_pos θ₁, B.hr₀_pos θ₂]
  have hr_ne : B.r₀ θ₁ ≠ 0 := ne_of_gt (B.hr₀_pos θ₁)
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr_ne (h1.trans (by rw [hr_eq]))
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hr_ne (h2.trans (by rw [hr_eq]))
  have hsub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin]; exact Real.cos_sq_add_sin_sq θ₂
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

/-- Global surjectivity of `(s, θ) ↦ p₀(θ) + s * n_Q(θ)` onto `{outerTarget < phiTri m}`. -/
lemma collar_map_surjective {m : ℕ} (hm : 4 ≤ m) (B : OuterCollarBase m)
    (α β : ℝ) (hgt : outerTarget < phiTri m α β) :
    ∃ s > 0, ∃ θ : ℝ,
      α = collarA₀ B θ + s * collarNa B θ ∧ β = collarB₀ B θ + s * collarNb B θ := by
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | phiTri m p.1 p.2 ≤ outerTarget}
  have hK_closed : IsClosed K := isClosed_le (continuous_phiTri m) continuous_const
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) (m : ℝ) ×ˢ Set.Icc (0 : ℝ) (m : ℝ) := by
    intro p hp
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
    have h1 := continuous_const.sub continuous_fst
    have h2 := continuous_const.sub continuous_snd
    exact ((h1.pow 2).add (h2.pow 2)).add (h1.mul h2)
  obtain ⟨y, hyK, hy_min⟩ := hK_comp.exists_isMinOn hK_ne hdist_cont.continuousOn
  have hy_ne_x : (α, β) ≠ y := fun h ↦ by rw [h] at hgt; linarith [show phiTri m y.1 y.2 ≤ outerTarget from hyK]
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
    nlinarith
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
    simpa [z, h1]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  let θ := Complex.arg z
  have hcos_θ : Real.cos θ = (y.1 - (m : ℝ) / 3) / ry := by
    simpa [θ, z, hz_norm] using Complex.cos_arg hz_ne
  have hsin_θ : Real.sin θ = (y.2 - (m : ℝ) / 3) / ry := by
    simpa [θ, z, hz_norm] using Complex.sin_arg hz_ne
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
          have ha : HasDerivAt (fun u ↦ -8 * ((m : ℝ) / 3 + u * Real.cos θ)) (-8 * Real.cos θ) r := by
            convert (((hasDerivAt_id r).mul_const (Real.cos θ)).const_add ((m : ℝ) / 3)).const_mul (-8)
              using 1; ring
          have hb : HasDerivAt (fun u ↦ -8 * ((m : ℝ) / 3 + u * Real.sin θ)) (-8 * Real.sin θ) r := by
            convert (((hasDerivAt_id r).mul_const (Real.sin θ)).const_add ((m : ℝ) / 3)).const_mul (-8)
              using 1; ring
          have hc : HasDerivAt (fun u ↦ -8 * ((m : ℝ) - ((m : ℝ) / 3 + u * Real.cos θ) -
              ((m : ℝ) / 3 + u * Real.sin θ))) (-8 * (-(Real.cos θ + Real.sin θ))) r := by
            have h1 := ((hasDerivAt_id r).mul_const (Real.cos θ)).const_add ((m : ℝ) / 3)
            have h2 := ((hasDerivAt_id r).mul_const (Real.sin θ)).const_add ((m : ℝ) / 3)
            convert (((hasDerivAt_const r (m : ℝ)).sub h1).sub h2).const_mul (-8) using 1; ring
          convert (ha.exp.add hb.exp).add hc.exp using 1
          have hceq : (m : ℝ) - ((m : ℝ) / 3 + r * Real.cos θ) - ((m : ℝ) / 3 + r * Real.sin θ) =
              (m : ℝ) / 3 + r * (-(Real.cos θ + Real.sin θ)) := by ring
          rw [hceq]; ring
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
      rw [← hy_eq]
      exact hy_min (le_of_eq (B.hr₀_eq t))
  have hd_dist : HasDerivAt (fun t ↦ distQ (collarA₀ B t, collarB₀ B t))
      (-hexInner (α - collarA₀ B θ) (β - collarB₀ B θ) (collarA₀' B θ) (collarB₀' B θ)) θ := by
    have h1 : HasDerivAt (fun t ↦ α - collarA₀ B t) (-collarA₀' B θ) θ :=
      (hasDerivAt_const θ α).sub (collarA₀_deriv B θ)
    have h2 : HasDerivAt (fun t ↦ β - collarB₀ B t) (-collarB₀' B θ) θ :=
      (hasDerivAt_const θ β).sub (collarB₀_deriv B θ)
    have hq := ((h1.pow 2).add (h2.pow 2)).add (h1.mul h2)
    convert hq using 1; unfold hexInner; ring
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
    dsimp only [s]; field_simp [hne]; linear_combination -collarA₀' B θ * hpar
  have hβ_eq : β = collarB₀ B θ + s * collarNb B θ := by
    have hne : collarNa B θ * collarB₀' B θ - collarNb B θ * collarA₀' B θ ≠ 0 := ne_of_gt hdet_n
    dsimp only [s]; field_simp [hne]; linear_combination -collarB₀' B θ * hpar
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
          (-8 * (s * collarNa B θ)) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).mul_const (s * collarNa B θ)).const_add
          (collarA₀ B θ)).const_mul (-8) using 1; ring
      have hb : HasDerivAt (fun t ↦ -8 * (collarB₀ B θ + t * (s * collarNb B θ)))
          (-8 * (s * collarNb B θ)) 0 := by
        convert (((hasDerivAt_id (0 : ℝ)).mul_const (s * collarNb B θ)).const_add
          (collarB₀ B θ)).const_mul (-8) using 1; ring
      have hc : HasDerivAt (fun t ↦ -8 * ((m : ℝ) - (collarA₀ B θ + t * (s * collarNa B θ)) -
          (collarB₀ B θ + t * (s * collarNb B θ))))
          (-8 * (-(s * collarNa B θ + s * collarNb B θ))) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (s * collarNa B θ)).const_add (collarA₀ B θ)
        have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const (s * collarNb B θ)).const_add (collarB₀ B θ)
        convert (((hasDerivAt_const (0 : ℝ) (m : ℝ)).sub h1).sub h2).const_mul (-8) using 1; ring
      convert (ha.exp.add hb.exp).add hc.exp using 1
      have hIn := hexInner_collarN B θ (s * collarNa B θ) (s * collarNb B θ)
      have hIn2 : hexInner (s * collarNa B θ) (s * collarNb B θ) (collarNa B θ) (collarNb B θ) =
          2 * s * hexQ (collarNa B θ) (collarNb B θ) := by unfold hexInner hexQ; ring
      rw [← hIn2, hIn]
      have hDne : collarDen B θ ≠ 0 := ne_of_gt (collarDen_pos B θ)
      have hTne : outerTarget ≠ 0 := ne_of_gt outerTarget_pos
      unfold collarPa collarPb collarPc collarC₀
      simp only [zero_mul, add_zero]
      field_simp [hDne, hTne]; ring
    have hd_neg : 8 * outerTarget * collarDen B θ * (2 * s * hexQ (collarNa B θ) (collarNb B θ)) < 0 := by
      have h1 := outerTarget_pos; have h2 := collarDen_pos B θ; have h3 := collarN_hexQ_pos hm B θ
      nlinarith
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd_phi).eventually (gt_mem_nhds hd_neg)
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhdsWithin_iff.mp hslope
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_ball : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith [min_le_left (ε / 2) (1 / 2)]
    have ht_slope : t⁻¹ * (phiTri m (collarA₀ B θ + t * (s * collarNa B θ))
        (collarB₀ B θ + t * (s * collarNb B θ)) -
        phiTri m (collarA₀ B θ + 0 * (s * collarNa B θ))
          (collarB₀ B θ + 0 * (s * collarNb B θ))) < 0 := by
      have h := hsub ht_ball (ne_of_gt ht_pos)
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
    nlinarith
  exact ⟨s, hs_pos, θ, hα_eq, hβ_eq⟩

end CollarGeometry

/-! ## 4. `S₃`-Symmetric Outer-Collar Uniform Analytic Gaps -/

/-- Modified energy `E(q, a, b) = hexQ(q.1 - a, q.2 - b) + evenBdyBump m q.1 q.2`. -/
def evenEnergy (m : ℕ) (q : ℕ × ℕ) (a b : ℝ) : ℝ :=
  hexQ ((q.1 : ℝ) - a) ((q.2 : ℝ) - b) + evenBdyBump m q.1 q.2

private lemma hexQ_split (x y : ℝ) :
    hexQ x y = (3 / 4 : ℝ) * x ^ 2 + (y + x / 2) ^ 2 := by
  unfold hexQ; ring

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
      have hpow := exp_ge_pow_add_one (by norm_num : (0 : ℝ) ≤ 6 / 5) 4 (by norm_num)
      have hnum : (3 : ℝ) < (1 + (6 / 5 : ℝ) / (4 : ℕ)) ^ 4 := by norm_num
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
        rw [div_eq_mul_inv] at h2pa
        have := mul_lt_mul_of_pos_right h2pa (Real.exp_pos (-22 / 5))
        rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _)), mul_one] at this
        linarith
      rw [h1] at h2
      nlinarith [exp_72_100_gt, Real.exp_pos (-8 * (16 / 25))]
    linarith [Real.exp_lt_exp.mp hlt]
  have hpa_ge_half : (499 / 1000 : ℝ) < pa := by linarith
  have hpb_le_half : pb < 501 / 1000 := by linarith
  have hD_ge : (49 / 100 : ℝ) < D := by
    dsimp only [D]; nlinarith [sq_nonneg (pa - pb)]
  have hD_le : D ≤ 1 := by dsimp only [D]; nlinarith
  have hna_le : na ≤ -(3 / 10 : ℝ) := by
    dsimp only [na, D]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (pa - 1), hpc_pos, hpb_pos]
  have hna_ge : -(4 / 5 : ℝ) < na := by
    dsimp only [na, D]
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (pa - 5 / 8), sq_nonneg pb, sq_nonneg pc]
  have hnb_le : nb ≤ 1 / (3 * D) := by
    dsimp only [nb]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hmem_even0 : ∀ k : ℕ, 2 * k ≤ m → (0, 2 * k) ∈ evenSupport m ∧ evenViroSign 0 (2 * k) = 1 :=
    fun k hk ↦ by
      refine ⟨mem_evenSupport.mpr ⟨by omega, fun _ ↦ even_two_mul k, fun _ ↦ even_zero,
        fun _ ↦ even_zero⟩, ?_⟩
      unfold evenViroSign; rw [if_pos ⟨even_zero, even_two_mul k⟩]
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
  -- Helper: any of the 6 `S₃` permutations of barycentric coordinates `(i, j, m - i - j)`
  -- preserves `evenSupport m`, `evenViroSign`, `evenBdyBump`, `hexQ`, and `n_Q`.
  have hswap12 : ∀ (a₀ b₀ : ℝ),
      (let c₀ := (m : ℝ) - a₀ - b₀
       let pa := Real.exp (-8 * a₀) / outerTarget
       let pb := Real.exp (-8 * b₀) / outerTarget
       let pc := Real.exp (-8 * c₀) / outerTarget
       let D := pa ^ 2 + pb ^ 2 + pc ^ 2
       let na := (1 - 3 * pa) / (3 * D)
       let nb := (1 - 3 * pb) / (3 * D)
       (∃ qs ∈ evenSupport m, evenViroSign qs.1 qs.2 = -1 ∧
         ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
           evenEnergy m qs b₀ a₀ + 3 / 40 ≤ evenEnergy m q b₀ a₀) ∧
       (∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
         pb * (qo.1 : ℝ) + pa * (qo.2 : ℝ) + pc * ((m : ℝ) - qo.1 - qo.2) ≤ 9 / 10 ∧
         ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = -1 →
           evenEnergy m qo (b₀ + (27 / 20) * nb) (a₀ + (27 / 20) * na) + 1 / 5 ≤
             evenEnergy m q (b₀ + (27 / 20) * nb) (a₀ + (27 / 20) * na)) ∧
       (∀ s ∈ Set.Icc (0 : ℝ) (27 / 20),
         ∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
           ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
             9 / 10 < pb * (q.1 : ℝ) + pa * (q.2 : ℝ) + pc * ((m : ℝ) - q.1 - q.2) →
             evenEnergy m qo (b₀ + s * nb) (a₀ + s * na) + 1 / 20 ≤
               evenEnergy m q (b₀ + s * nb) (a₀ + s * na))) →
      (let c₀ := (m : ℝ) - a₀ - b₀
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
               evenEnergy m q (a₀ + s * na) (b₀ + s * nb))) := by
    intro a₀ b₀ ⟨h1, h2, h3⟩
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
        rw [hE qs, ← hE (q.2, q.1)]; exact hle (q.2, q.1) (hmem q hq) (by rwa [hsign])⟩
    · rcases h2 with ⟨qo, hqo, hqos, hdot, hle⟩
      refine ⟨(qo.2, qo.1), hmem qo hqo, by rwa [hsign], by dsimp only; linarith, fun q hq hq1 ↦ ?_⟩
      rw [hE qo, ← hE (q.2, q.1)]
      exact hle (q.2, q.1) (hmem q hq) (by rwa [hsign])
    · intro s hs
      rcases h3 s hs with ⟨qo, hqo, hqos, hle⟩
      refine ⟨(qo.2, qo.1), hmem qo hqo, by rwa [hsign], fun q hq hq1 hbad ↦ ?_⟩
      rw [hE qo, ← hE (q.2, q.1)]
      exact hle (q.2, q.1) (hmem q hq) (by rwa [hsign]) (by dsimp only; linarith)
  have hcyc : ∀ (a₀ b₀ : ℝ),
      Real.exp (-8 * a₀) + Real.exp (-8 * b₀) + Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) = outerTarget →
      (let c₀ := (m : ℝ) - a₀ - b₀
       let pa := Real.exp (-8 * a₀) / outerTarget
       let pb := Real.exp (-8 * b₀) / outerTarget
       let pc := Real.exp (-8 * c₀) / outerTarget
       let D := pa ^ 2 + pb ^ 2 + pc ^ 2
       let na := (1 - 3 * pa) / (3 * D)
       let nb := (1 - 3 * pb) / (3 * D)
       let nc := (1 - 3 * pc) / (3 * D)
       (∃ qs ∈ evenSupport m, evenViroSign qs.1 qs.2 = -1 ∧
         ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
           evenEnergy m qs b₀ c₀ + 3 / 40 ≤ evenEnergy m q b₀ c₀) ∧
       (∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
         pb * (qo.1 : ℝ) + pc * (qo.2 : ℝ) + pa * ((m : ℝ) - qo.1 - qo.2) ≤ 9 / 10 ∧
         ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = -1 →
           evenEnergy m qo (b₀ + (27 / 20) * nb) (c₀ + (27 / 20) * nc) + 1 / 5 ≤
             evenEnergy m q (b₀ + (27 / 20) * nb) (c₀ + (27 / 20) * nc)) ∧
       (∀ s ∈ Set.Icc (0 : ℝ) (27 / 20),
         ∃ qo ∈ evenSupport m, evenViroSign qo.1 qo.2 = 1 ∧
           ∀ q ∈ evenSupport m, evenViroSign q.1 q.2 = 1 →
             9 / 10 < pb * (q.1 : ℝ) + pc * (q.2 : ℝ) + pa * ((m : ℝ) - q.1 - q.2) →
             evenEnergy m qo (b₀ + s * nb) (c₀ + s * nc) + 1 / 20 ≤
               evenEnergy m q (b₀ + s * nb) (c₀ + s * nc))) →
      (let c₀ := (m : ℝ) - a₀ - b₀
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
               evenEnergy m q (a₀ + s * na) (b₀ + s * nb))) := by
    intro a₀ b₀ hphi ⟨h1, h2, h3⟩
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
    -- Bijection `φ(i, j) = (j, m - i - j)` with inverse `ψ(u, v) = (m - u - v, u)`.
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
      · exact hp.2.2.1 (by omega)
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
    have hE_ψ : ∀ p ∈ evenSupport m, ∀ x y : ℝ,
        evenEnergy m (m - p.1 - p.2, p.1) x y = evenEnergy m p y ((m : ℝ) - x - y) :=
      fun p hp x y ↦ by
        rw [mem_evenSupport] at hp
        unfold evenEnergy hexQ evenBdyBump
        have hiff : (m - p.1 - p.2 = 0 ∨ p.1 = 0 ∨ m - p.1 - p.2 + p.1 = m) ↔
            (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m) := by omega
        simp only [hiff]
        have hcast : ((m - p.1 - p.2 : ℕ) : ℝ) = (m : ℝ) - (p.1 : ℝ) - (p.2 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [hcast]; ring
    have hE_φ : ∀ p ∈ evenSupport m, ∀ x y : ℝ,
        evenEnergy m (p.2, m - p.1 - p.2) y ((m : ℝ) - x - y) = evenEnergy m p x y :=
      fun p hp x y ↦ by
        rw [mem_evenSupport] at hp
        unfold evenEnergy hexQ evenBdyBump
        have hiff : (p.2 = 0 ∨ m - p.1 - p.2 = 0 ∨ p.2 + (m - p.1 - p.2) = m) ↔
            (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m) := by omega
        simp only [hiff]
        have hcast : ((m - p.1 - p.2 : ℕ) : ℝ) = (m : ℝ) - (p.1 : ℝ) - (p.2 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [hcast]; ring
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with ⟨qs, hqs, hqss, hle⟩
      refine ⟨(m - qs.1 - qs.2, qs.1), hψ_mem qs hqs, by rwa [hψ_sign qs hqs], fun q hq hq1 ↦ ?_⟩
      rw [hE_ψ qs hqs, ← hE_φ q hq]
      exact hle (q.2, m - q.1 - q.2) (hφ_mem q hq) (by rwa [hφ_sign q hq])
    · rcases h2 with ⟨qo, hqo, hqos, hdot, hle⟩
      have hcast_o : ((m - qo.1 - qo.2 : ℕ) : ℝ) = (m : ℝ) - (qo.1 : ℝ) - (qo.2 : ℝ) := by
        rw [mem_evenSupport] at hqo; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      refine ⟨(m - qo.1 - qo.2, qo.1), hψ_mem qo hqo, by rwa [hψ_sign qo hqo],
        by dsimp only; rw [hcast_o]; linarith, fun q hq hq1 ↦ ?_⟩
      have hnc : ((m : ℝ) - a₀ - b₀) + (27 / 20 : ℝ) *
          ((1 - 3 * (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget)) /
            (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
              (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2))) =
          (m : ℝ) - (a₀ + (27 / 20) * ((1 - 3 * (Real.exp (-8 * a₀) / outerTarget)) /
            (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
              (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2)))) -
          (b₀ + (27 / 20) * ((1 - 3 * (Real.exp (-8 * b₀) / outerTarget)) /
            (3 * ((Real.exp (-8 * a₀) / outerTarget) ^ 2 + (Real.exp (-8 * b₀) / outerTarget) ^ 2 +
              (Real.exp (-8 * ((m : ℝ) - a₀ - b₀)) / outerTarget) ^ 2)))) := by linarith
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
  set a₀ := collarA₀ B θ
  set b₀ := collarB₀ B θ
  set c₀ := collarC₀ B θ
  have hc_eq : c₀ = (m : ℝ) - a₀ - b₀ := rfl
  have hphi : Real.exp (-8 * a₀) + Real.exp (-8 * b₀) + Real.exp (-8 * c₀) = outerTarget :=
    B.hr₀_eq θ
  rcases le_total a₀ b₀ with hab | hba <;>
  rcases le_total b₀ c₀ with hbc | hcb <;>
  rcases le_total a₀ c₀ with hac | hca
  · exact outer_gaps_ordered hm heven hc_eq hab hbc hphi
  · exact outer_gaps_ordered hm heven hc_eq hab hbc hphi
  · apply hcyc a₀ b₀ hphi; apply hswap12 b₀ c₀
    have hphi' : Real.exp (-8 * c₀) + Real.exp (-8 * b₀) + Real.exp (-8 * ((m : ℝ) - c₀ - b₀)) =
        outerTarget := by
      have : (m : ℝ) - c₀ - b₀ = a₀ := by linarith
      rw [this]; linarith
    have hord := outer_gaps_ordered hm heven (show a₀ = (m : ℝ) - c₀ - b₀ by linarith)
      hcb (by linarith) (by linarith)
    simpa only [show (m : ℝ) - c₀ - b₀ = a₀ by linarith,
      show (m : ℝ) - b₀ - c₀ = a₀ by linarith,
      add_comm (Real.exp (-8 * b₀) / outerTarget ^ 2)] using hord
  · apply hcyc a₀ b₀ hphi; apply hcyc b₀ c₀ (by
      have : (m : ℝ) - b₀ - c₀ = a₀ := by linarith
      rw [this]; linarith)
    have hord := outer_gaps_ordered hm heven (show b₀ = (m : ℝ) - c₀ - a₀ by linarith)
      hca hab (by linarith)
    simpa only [show (m : ℝ) - c₀ - a₀ = b₀ by linarith,
      show (m : ℝ) - b₀ - c₀ = a₀ by linarith] using hord
  · apply hswap12 a₀ b₀
    exact outer_gaps_ordered hm heven (show c₀ = (m : ℝ) - b₀ - a₀ by linarith)
      hba hac (by linarith)
  · apply hcyc a₀ b₀ hphi
    have hord := outer_gaps_ordered hm heven (show a₀ = (m : ℝ) - b₀ - c₀ by linarith)
      hbc hca (by linarith)
    simpa only [show (m : ℝ) - b₀ - c₀ = a₀ by linarith] using hord
  · apply hswap12 a₀ b₀
    exact outer_gaps_ordered hm heven (show c₀ = (m : ℝ) - b₀ - a₀ by linarith)
      hba hac (by linarith)
  · apply hswap12 a₀ b₀; apply hcyc b₀ a₀ (by
      have : (m : ℝ) - b₀ - a₀ = c₀ := by linarith
      rw [this]; linarith)
    apply hswap12 a₀ c₀
    have hord := outer_gaps_ordered hm heven (show b₀ = (m : ℝ) - c₀ - a₀ by linarith)
      hca hba (by linarith)
    simpa only [show (m : ℝ) - c₀ - a₀ = b₀ by linarith,
      show (m : ℝ) - a₀ - c₀ = b₀ by linarith] using hord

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
  linear_combination -L * hsq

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
        rw [pow_succ, Derivation.leibniz, map_add, map_mul, map_mul, pderiv_X_self,
          eval_X, eval_one, Matrix.cons_val_zero]
        push_cast; have := congr_arg (· * p.1) ih; ring_nf at this ⊢; linarith
    have hy0 : MvPolynomial.eval ![p.1, p.2] (pderiv 0 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ q.2)) = 0 := by
      induction q.2 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, map_add, map_mul, map_mul,
          pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, ih]; ring
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, map_mul, eval_C, map_add, map_mul, map_mul,
      hy0, mul_zero, add_zero]
    simp only [map_pow, eval_X, Matrix.cons_val_one]
    linear_combination c * p.2 ^ q.2 * hx
  have hd1 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 1 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) * p.2 =
      (q.2 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    have hy : MvPolynomial.eval ![p.1, p.2] (pderiv 1 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ q.2)) * p.2 =
        (q.2 : ℝ) * p.2 ^ q.2 := by
      induction q.2 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, map_add, map_mul, map_mul, pderiv_X_self,
          eval_X, eval_one, Matrix.cons_val_one]
        push_cast; have := congr_arg (· * p.2) ih; ring_nf at this ⊢; linarith
    have hx0 : MvPolynomial.eval ![p.1, p.2] (pderiv 1 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1)) = 0 := by
      induction q.1 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, map_add, map_mul, map_mul,
          pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, ih]; ring
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, map_mul, eval_C, map_add, map_mul, map_mul,
      hx0, zero_mul, zero_add]
    simp only [map_pow, eval_X, Matrix.cons_val_zero]
    linear_combination c * p.1 ^ q.1 * hy
  have hmon : c * p.1 ^ q.1 * p.2 ^ q.2 =
      Real.exp (L * hexQ α β) * Real.exp (-L * evenEnergy m q α β) := by
    dsimp only [c, p, hexLogMap]; simp only [one_mul, ← Real.exp_nat_mul]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; unfold evenQMod evenEnergy; linear_combination -L * hexQ_complete_square (q.1 : ℝ) (q.2 : ℝ) α β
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
      Finset.single_le_sum (fun q _ ↦ (Real.exp_pos _).le) hqs_mem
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
      Finset.single_le_sum (fun q _ ↦ (Real.exp_pos _).le) hqo_mem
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
        Finset.single_le_sum (fun q _ ↦ (Real.exp_pos _).le) hqo_mem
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
          (collarB₀ B θ + u * collarNb B θ))) (L * (2 * collarNa B θ + collarNb B θ)) s := by
        convert (h1.add h2).const_mul L using 1; ring
      convert hlin.exp.const_mul 1 using 1; simp [Ψ, hexLogMap]; ring
    have hy : HasDerivAt (fun u ↦ (Ψ θ u).2)
        ((Ψ θ s).2 * (L * (collarNa B θ + 2 * collarNb B θ))) s := by
      have h1 := ((hasDerivAt_id s).mul_const (collarNa B θ)).const_add (collarA₀ B θ)
      have h2 := (((hasDerivAt_id s).mul_const (collarNb B θ)).const_add (collarB₀ B θ)).const_mul 2
      have hlin : HasDerivAt (fun u ↦ L * ((collarA₀ B θ + u * collarNa B θ) +
          2 * (collarB₀ B θ + u * collarNb B θ))) (L * (collarNa B θ + 2 * collarNb B θ)) s := by
        convert (h1.add h2).const_mul L using 1; ring
      convert hlin.exp.const_mul 1 using 1; simp [Ψ, hexLogMap]; ring
    exact ((hasDerivAt_eval_mv2 f_opp _ _ _ _ s hx hy).div
      (hasDerivAt_eval_mv2 f_same _ _ _ _ s hx hy) (hB_ne θ s)).sub_const 1
  have hφ_dθ : ∀ θ s, HasDerivAt (fun t ↦ φ t s) (φ_θ θ s) θ := fun θ s ↦ by
    have hαd := (collarA₀_deriv B θ).add ((collarNa_deriv B θ).const_mul s)
    have hβd := (collarB₀_deriv B θ).add ((collarNb_deriv B θ).const_mul s)
    have hx : HasDerivAt (fun t ↦ (Ψ t s).1)
        ((Ψ θ s).1 * (L * (2 * (collarA₀' B θ + s * collarNa' B θ) +
          (collarB₀' B θ + s * collarNb' B θ)))) θ := by
      convert (((hαd.const_mul 2).add hβd).const_mul L).exp.const_mul 1 using 1
      simp [Ψ, hexLogMap]; ring
    have hy : HasDerivAt (fun t ↦ (Ψ t s).2)
        ((Ψ θ s).2 * (L * ((collarA₀' B θ + s * collarNa' B θ) +
          2 * (collarB₀' B θ + s * collarNb' B θ)))) θ := by
      convert ((hαd.add (hβd.const_mul 2)).const_mul L).exp.const_mul 1 using 1
      simp [Ψ, hexLogMap]; ring
    exact ((hasDerivAt_eval_mv2 f_opp _ _ _ _ θ hx hy).div
      (hasDerivAt_eval_mv2 f_same _ _ _ _ θ hx hy) (hB_ne θ s)).sub_const 1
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
    exact ⟨s, ⟨lt_of_le_of_ne hs_mem.1 (fun h0 ↦ by rw [← h0] at hs_eq; linarith),
      lt_of_le_of_ne hs_mem.2 (fun h0 ↦ by rw [h0] at hs_eq; linarith)⟩, hs_eq⟩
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
    apply hs_uniq (θ + 2 * Real.pi) (s_fn θ) ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩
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
      rwa [hs_zero θ₀] at this
    have hhi_gt : 0 < φ θ₀ (s₀ + ε') := by
      have := hmono θ₀ ⟨le_of_lt (hs_mem θ₀).1, le_of_lt (hs_mem θ₀).2⟩ hm2 (by linarith)
      rwa [hs_zero θ₀] at this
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
    hasDerivAt_implicit_1d (fun p ↦ φ p.1 p.2) (fun p ↦ φ_θ p.1 p.2) (fun p ↦ φ_s p.1 p.2)
      s_fn θ (fun p ↦ hφ_dθ p.1 p.2) (fun p ↦ hφ_ds p.1 p.2)
      hφθ_cont.continuousAt hφs_cont.continuousAt hs_cont.continuousAt hs_zero
      (ne_of_gt (hφs_pos θ (s_fn θ) ⟨le_of_lt (hs_mem θ).1, le_of_lt (hs_mem θ).2⟩))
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
      (continuous_phiTri m).continuousAt.comp (continuous_hexLogInv hL (ne_of_gt hq.1) (ne_of_gt hq.2))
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
        (fun θ ↦ by
          convert (((B.hr₀_deriv θ).mul (Real.hasDerivAt_cos θ)).const_mul c₁).const_add
            ((m : ℝ) / 3) using 1; unfold collarA₀'; ring)
        (fun θ ↦ by
          convert (((B.hr₀_deriv θ).mul (Real.hasDerivAt_sin θ)).const_mul c₁).const_add
            ((m : ℝ) / 3) using 1; unfold collarB₀'; ring)
        (fun θ ↦ by
          convert ((B.hr₀_deriv θ).mul (Real.hasDerivAt_cos θ)).const_mul (c₂ - c₁) using 1
          unfold collarA₀'; ring)
        (fun θ ↦ by
          convert ((B.hr₀_deriv θ).mul (Real.hasDerivAt_sin θ)).const_mul (c₂ - c₁) using 1
          unfold collarB₀'; ring)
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
      dsimp only [I_scale]
      convert h using 2 <;> (ext θ; congr 1 <;> ring_nf)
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
      have hx : HasDerivAt (fun t ↦ (γ t).1) ((γ θ).1 * (L * (2 * α' θ + β' θ))) θ := by
        convert (((hαd.const_mul 2).add hβd).const_mul L).exp.const_mul 1 using 1
        simp [γ, Ψ, hexLogMap]; ring
      have hy : HasDerivAt (fun t ↦ (γ t).2) ((γ θ).2 * (L * (α' θ + 2 * β' θ))) θ := by
        convert ((hαd.add (hβd.const_mul 2)).const_mul L).exp.const_mul 1 using 1
        simp [γ, Ψ, hexLogMap]; ring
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
      have hinj_log := hexLogMap_injective (by norm_num) (by norm_num) hL hEq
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
