/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveCore

/-!
# Section 4: Hexagonal Log-Polar Smooth Oval Engine (Viro Patchworking Core)

Provides the reusable hexagonal log-polar geometry, softmax dominance bounds,
linear-homotopy signed-area proof, and `SmoothOval` constructor for Viro's
hexagonal patchworking polynomials:
1. `hexQ`, `hexInner`: the hexagonal quadratic form `Q(a, b) = a² + b² + a b`
   and its associated bilinear form.
2. `hexLogMap`, `hexLogInv`: the exponential log-linear diffeomorphism from `ℝ²`
   onto each open quadrant `{σx * x > 0, σy * y > 0}`.
3. `smoothOval_of_hexStar`: constructs a `SmoothOval f` inside a `Q`-ball
   `{Q(α - cα, β - cβ) < R²}` in quadrant `(σx, σy)` from strict sign change
   on `[0, r_min]` vs `R` and strict radial monotonicity on `[r_min, R]`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. Hexagonal Quadratic Form & Log-Linear Coordinate Map -/

/-- Hexagonal quadratic form `Q(a, b) = a² + b² + a b`. -/
def hexQ (a b : ℝ) : ℝ := a ^ 2 + b ^ 2 + a * b

/-- Associated bilinear form `⟨(a, b), (da, db)⟩_Q = (2a + b) da + (a + 2b) db`. -/
def hexInner (a b da db : ℝ) : ℝ := (2 * a + b) * da + (a + 2 * b) * db

lemma hexQ_nonneg (a b : ℝ) : 0 ≤ hexQ a b := by
  unfold hexQ
  nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]

lemma hexQ_eq_zero_iff (a b : ℝ) : hexQ a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    unfold hexQ at h
    have h1 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by nlinarith
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    have ha : a = 0 := by nlinarith [sq_nonneg (2 * a + b)]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩; unfold hexQ; ring

lemma hexQ_barycentric (a b : ℝ) :
    hexQ a b = (a ^ 2 + b ^ 2 + (-a - b) ^ 2) / 2 := by
  unfold hexQ; ring

lemma hexQ_complete_square (i j α β : ℝ) :
    i * (2 * α + β) + j * (α + 2 * β) - hexQ i j =
      hexQ α β - hexQ (i - α) (j - β) := by
  unfold hexQ; ring

lemma hexInner_sq_le (a b da db : ℝ) :
    (hexInner a b da db) ^ 2 ≤ 4 * hexQ a b * hexQ da db := by
  unfold hexInner hexQ
  nlinarith [sq_nonneg (a * db - b * da)]

lemma abs_hexInner_le_two_mul_sqrt (a b da db : ℝ) :
    |hexInner a b da db| ≤ 2 * Real.sqrt (hexQ a b * hexQ da db) := by
  have h1 : (hexInner a b da db) ^ 2 ≤ (2 * Real.sqrt (hexQ a b * hexQ da db)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hexQ_nonneg a b) (hexQ_nonneg da db))]
    linarith [hexInner_sq_le a b da db]
  have h2 : 0 ≤ 2 * Real.sqrt (hexQ a b * hexQ da db) := by positivity
  nlinarith [sq_abs (hexInner a b da db), abs_nonneg (hexInner a b da db)]

/-- `Q`-orthonormal polar direction `(cos θ - sin θ / √3, 2 sin θ / √3)`. -/
noncomputable def hexDirA (θ : ℝ) : ℝ := Real.cos θ - Real.sin θ / Real.sqrt 3

/-- Second coordinate of the `Q`-orthonormal polar direction. -/
noncomputable def hexDirB (θ : ℝ) : ℝ := 2 * Real.sin θ / Real.sqrt 3

/-- Derivative of `hexDirA`. -/
noncomputable def hexDirA' (θ : ℝ) : ℝ := -Real.sin θ - Real.cos θ / Real.sqrt 3

/-- Derivative of `hexDirB`. -/
noncomputable def hexDirB' (θ : ℝ) : ℝ := 2 * Real.cos θ / Real.sqrt 3

lemma hexQ_hexDir (θ : ℝ) : hexQ (hexDirA θ) (hexDirB θ) = 1 := by
  unfold hexQ hexDirA hexDirB
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hcs := Real.cos_sq_add_sin_sq θ
  field_simp [hne]
  linear_combination 3 * hcs + (Real.cos θ ^ 2 - 1) * h3

lemma hasDerivAt_hexDirA (θ : ℝ) : HasDerivAt hexDirA (hexDirA' θ) θ := by
  unfold hexDirA hexDirA'
  exact (Real.hasDerivAt_cos θ).sub ((Real.hasDerivAt_sin θ).div_const (Real.sqrt 3))

lemma hasDerivAt_hexDirB (θ : ℝ) : HasDerivAt hexDirB (hexDirB' θ) θ := by
  unfold hexDirB hexDirB'
  have h := ((Real.hasDerivAt_sin θ).const_mul 2).div_const (Real.sqrt 3)
  simpa [mul_div_assoc] using h

lemma hexDir_det (θ : ℝ) :
    hexDirA θ * hexDirB' θ - hexDirB θ * hexDirA' θ = 2 / Real.sqrt 3 := by
  unfold hexDirA hexDirB hexDirA' hexDirB'
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hcs := Real.cos_sq_add_sin_sq θ
  field_simp [hne]
  linear_combination Real.sqrt 3 * hcs

lemma hexDirA_periodic (θ : ℝ) : hexDirA (θ + 2 * Real.pi) = hexDirA θ := by
  simp [hexDirA, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma hexDirB_periodic (θ : ℝ) : hexDirB (θ + 2 * Real.pi) = hexDirB θ := by
  simp [hexDirB, Real.sin_add_two_pi]

private lemma continuous_hexDirA : Continuous hexDirA :=
  Real.continuous_cos.sub (Real.continuous_sin.div_const _)

private lemma continuous_hexDirB : Continuous hexDirB :=
  (continuous_const.mul Real.continuous_sin).div_const _

private lemma continuous_hexDirA' : Continuous hexDirA' :=
  Real.continuous_sin.neg.sub (Real.continuous_cos.div_const _)

private lemma continuous_hexDirB' : Continuous hexDirB' :=
  (continuous_const.mul Real.continuous_cos).div_const _

lemma hexDir_to_cos_sin (a b θ : ℝ) :
    (a = hexDirA θ ∧ b = hexDirB θ) ↔
      (Real.cos θ = a + b / 2 ∧ Real.sin θ = Real.sqrt 3 * b / 2) := by
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  constructor
  · rintro ⟨rfl, rfl⟩
    unfold hexDirA hexDirB
    constructor <;> field_simp [hne] <;> ring
  · rintro ⟨hc, hs⟩
    unfold hexDirA hexDirB
    constructor
    · rw [hc, hs]; field_simp [hne]; ring
    · rw [hs]; field_simp [hne]

/-- Every nonzero `(a, b) ∈ ℝ²` has a unique `Q`-polar representation `r > 0`, `θ ∈ [0, 2π)`. -/
lemma hexDir_polar_exists {a b : ℝ} (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ r > 0, ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      a = r * hexDirA θ ∧ b = r * hexDirB θ ∧ r ^ 2 = hexQ a b := by
  have hQpos : 0 < hexQ a b := by
    have hge := hexQ_nonneg a b
    rcases eq_or_lt_of_le hge with h0 | hlt
    · exfalso
      have := (hexQ_eq_zero_iff a b).mp h0.symm
      rcases hne with ha | hb
      · exact ha this.1
      · exact hb this.2
    · exact hlt
  let r := Real.sqrt (hexQ a b)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hQpos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = hexQ a b := Real.sq_sqrt (le_of_lt hQpos)
  let u := (a + b / 2) / r
  let v := (Real.sqrt 3 * b / 2) / r
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnum : (a + b / 2) ^ 2 + (Real.sqrt 3 * b / 2) ^ 2 = hexQ a b := by
      unfold hexQ
      linear_combination (b ^ 2 / 4) * h3
    change ((a + b / 2) / r) ^ 2 + ((Real.sqrt 3 * b / 2) / r) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, hnum, ← hr_sq, div_self (pow_ne_zero 2 hr_ne)]
  let z : ℂ := ⟨u, v⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z, huv]
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  let φ := Complex.arg z
  have hcos_φ : Real.cos φ = u := by
    have := Complex.cos_arg hz_ne
    simpa [φ, z, hz_norm] using this
  have hsin_φ : Real.sin φ = v := by
    have := Complex.sin_arg z
    simpa [φ, z, hz_norm] using this
  let θ := if 0 ≤ φ then φ else φ + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    have harg := Complex.neg_pi_lt_arg z
    have harg2 := Complex.arg_le_pi z
    by_cases h0 : 0 ≤ φ
    · simp only [θ, if_pos h0, Set.mem_Ico]; exact ⟨h0, by linarith [Real.pi_pos]⟩
    · simp only [θ, h0, ↓reduceIte, Set.mem_Ico]; exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_θ : Real.cos θ = u := by
    by_cases h0 : 0 ≤ φ
    · simp [θ, h0, hcos_φ]
    · simp [θ, h0, Real.cos_add_two_pi, hcos_φ]
  have hsin_θ : Real.sin θ = v := by
    by_cases h0 : 0 ≤ φ
    · simp [θ, h0, hsin_φ]
    · simp [θ, h0, Real.sin_add_two_pi, hsin_φ]
  have hpair := (hexDir_to_cos_sin (a / r) (b / r) θ).mpr
    ⟨by rw [hcos_θ]; simp only [u]; ring, by rw [hsin_θ]; simp only [v]; ring⟩
  refine ⟨r, hr_pos, θ, hθ_mem, ?_, ?_, hr_sq⟩
  · have h1 := hpair.1; field_simp [hr_ne] at h1; linarith
  · have h2 := hpair.2; field_simp [hr_ne] at h2; linarith

/-- Hexagonal log-linear map from `(α, β) ∈ ℝ²` into open quadrant `(σx, σy)`. -/
noncomputable def hexLogMap (σx σy L α β : ℝ) : ℝ × ℝ :=
  (σx * Real.exp (L * (2 * α + β)), σy * Real.exp (L * (α + 2 * β)))

/-- Inverse of `hexLogMap` on any open quadrant. -/
noncomputable def hexLogInv (L x y : ℝ) : ℝ × ℝ :=
  ((2 * Real.log |x| - Real.log |y|) / (3 * L),
   (2 * Real.log |y| - Real.log |x|) / (3 * L))

lemma hexLogInv_hexLogMap {σx σy L : ℝ} (hσx : |σx| = 1) (hσy : |σy| = 1)
    (hL : 0 < L) (α β : ℝ) :
    hexLogInv L (hexLogMap σx σy L α β).1 (hexLogMap σx σy L α β).2 = (α, β) := by
  have hLne : L ≠ 0 := ne_of_gt hL
  unfold hexLogInv hexLogMap
  simp only [abs_mul, hσx, hσy, one_mul, abs_of_pos (Real.exp_pos _), Real.log_exp]
  ext <;> field_simp [hLne] <;> ring

lemma hexLogMap_hexLogInv {σx σy L x y : ℝ} (hσx : σx = 1 ∨ σx = -1) (hσy : σy = 1 ∨ σy = -1)
    (hL : 0 < L) (hx : 0 < σx * x) (hy : 0 < σy * y) :
    hexLogMap σx σy L (hexLogInv L x y).1 (hexLogInv L x y).2 = (x, y) := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hx_abs : σx * |x| = x := by
    rcases hσx with rfl | rfl
    · rw [one_mul] at hx ⊢; exact abs_of_pos hx
    · rw [neg_one_mul] at hx ⊢; rw [abs_of_neg (by linarith)]; ring
  have hy_abs : σy * |y| = y := by
    rcases hσy with rfl | rfl
    · rw [one_mul] at hy ⊢; exact abs_of_pos hy
    · rw [neg_one_mul] at hy ⊢; rw [abs_of_neg (by linarith)]; ring
  have hx_ne : |x| ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hx_abs; rw [← hx_abs, mul_zero] at hx; exact lt_irrefl 0 hx
  have hy_ne : |y| ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hy_abs; rw [← hy_abs, mul_zero] at hy; exact lt_irrefl 0 hy
  have hx_pos : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx_ne)
  have hy_pos : 0 < |y| := lt_of_le_of_ne (abs_nonneg y) (Ne.symm hy_ne)
  unfold hexLogMap hexLogInv
  have h1 : L * (2 * ((2 * Real.log |x| - Real.log |y|) / (3 * L)) +
      (2 * Real.log |y| - Real.log |x|) / (3 * L)) = Real.log |x| := by
    field_simp [hLne]; ring
  have h2 : L * ((2 * Real.log |x| - Real.log |y|) / (3 * L) +
      2 * ((2 * Real.log |y| - Real.log |x|) / (3 * L))) = Real.log |y| := by
    field_simp [hLne]; ring
  rw [h1, h2, Real.exp_log hx_pos, Real.exp_log hy_pos, hx_abs, hy_abs]

lemma hexLogMap_injective {σx σy L : ℝ} (hσx : |σx| = 1) (hσy : |σy| = 1) (hL : 0 < L) :
    Function.Injective (fun p : ℝ × ℝ ↦ hexLogMap σx σy L p.1 p.2) := by
  intro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ hEq
  have h1 := congr_arg (fun q : ℝ × ℝ ↦ hexLogInv L q.1 q.2) hEq
  simpa [hexLogInv_hexLogMap hσx hσy hL] using h1

lemma hexLogMap_quad_pos {σx σy L α β : ℝ} (hσx : σx = 1 ∨ σx = -1) (hσy : σy = 1 ∨ σy = -1) :
    0 < σx * (hexLogMap σx σy L α β).1 ∧ 0 < σy * (hexLogMap σx σy L α β).2 := by
  unfold hexLogMap
  have hσx2 : σx * σx = 1 := by rcases hσx with rfl | rfl <;> norm_num
  have hσy2 : σy * σy = 1 := by rcases hσy with rfl | rfl <;> norm_num
  constructor
  · rw [← mul_assoc, hσx2, one_mul]; exact Real.exp_pos _
  · rw [← mul_assoc, hσy2, one_mul]; exact Real.exp_pos _

lemma continuous_hexLogInv {L : ℝ} (hL : 0 < L) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ hexLogInv L p.1 p.2) (x, y) := by
  unfold hexLogInv
  have hcx : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log |p.1|) (x, y) :=
    ContinuousAt.comp (f := Real.log) (g := fun p : ℝ × ℝ ↦ |p.1|)
      (Real.continuousAt_log (abs_ne_zero.mpr hx))
      ((continuous_abs (α := ℝ)).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).continuousAt
  have hcy : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log |p.2|) (x, y) :=
    ContinuousAt.comp (f := Real.log) (g := fun p : ℝ × ℝ ↦ |p.2|)
      (Real.continuousAt_log (abs_ne_zero.mpr hy))
      ((continuous_abs (α := ℝ)).comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).continuousAt
  exact (((continuousAt_const.mul hcx).sub hcy).div_const (3 * L)).prodMk
    (((continuousAt_const.mul hcy).sub hcx).div_const (3 * L))

/-! ## 2. Linear-Homotopy Signed-Area Lemma for Star-Shaped Log-Polar Loops -/

/-- For any `C¹`, `2π`-periodic positive radius function `r_fn : ℝ → ℝ`, the hexagonal
log-polar loop `γ(θ) = hexLogMap σx σy L (cα + r_fn θ * hexDirA θ, cβ + r_fn θ * hexDirB θ)`
has strictly nonzero signed area `∫₀^{2π} (γ θ).2 * (γ' θ).1 dθ ≠ 0`. -/
lemma hexStar_signedArea_ne_zero {σx σy L cα cβ : ℝ}
    (hσx : σx = 1 ∨ σx = -1) (hσy : σy = 1 ∨ σy = -1) (hL : 0 < L)
    (r_fn r_fn' : ℝ → ℝ)
    (hr_pos : ∀ θ, 0 < r_fn θ)
    (hr_per : ∀ θ, r_fn (θ + 2 * Real.pi) = r_fn θ)
    (hr_deriv : ∀ θ, HasDerivAt r_fn (r_fn' θ) θ)
    (hr'_cont : Continuous r_fn') :
    let α := fun θ ↦ cα + r_fn θ * hexDirA θ
    let β := fun θ ↦ cβ + r_fn θ * hexDirB θ
    let α' := fun θ ↦ r_fn' θ * hexDirA θ + r_fn θ * hexDirA' θ
    let β' := fun θ ↦ r_fn' θ * hexDirB θ + r_fn θ * hexDirB' θ
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (σy * Real.exp (L * (α θ + 2 * β θ))) *
      (σx * Real.exp (L * (2 * α θ + β θ)) * (L * (2 * α' θ + β' θ)))) ≠ 0 := by
  intro α β α' β'
  have hr_cont : Continuous r_fn :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hr_deriv θ).continuousAt
  let U : ℝ → ℝ := fun θ ↦ L * r_fn θ * (2 * hexDirA θ + hexDirB θ)
  let V : ℝ → ℝ := fun θ ↦ L * r_fn θ * (hexDirA θ + 2 * hexDirB θ)
  let U' : ℝ → ℝ := fun θ ↦ L * (2 * α' θ + β' θ)
  let V' : ℝ → ℝ := fun θ ↦ L * (α' θ + 2 * β' θ)
  let c₀ : ℝ := L * (3 * cα + 3 * cβ)
  have hU_deriv : ∀ θ, HasDerivAt U (U' θ) θ := fun θ ↦ by
    have h1 := ((hr_deriv θ).const_mul L).mul
      (((hasDerivAt_hexDirA θ).const_mul 2).add (hasDerivAt_hexDirB θ))
    refine h1.congr_deriv ?_
    simp only [U', α', β', Pi.add_apply]; ring
  have hV_deriv : ∀ θ, HasDerivAt V (V' θ) θ := fun θ ↦ by
    have h1 := ((hr_deriv θ).const_mul L).mul
      ((hasDerivAt_hexDirA θ).add ((hasDerivAt_hexDirB θ).const_mul 2))
    refine h1.congr_deriv ?_
    simp only [V', α', β', Pi.add_apply]; ring
  have hU_cont : Continuous U :=
    (continuous_const.mul hr_cont).mul
      ((continuous_const.mul continuous_hexDirA).add continuous_hexDirB)
  have hV_cont : Continuous V :=
    (continuous_const.mul hr_cont).mul
      (continuous_hexDirA.add (continuous_const.mul continuous_hexDirB))
  have hα'_cont : Continuous α' :=
    (hr'_cont.mul continuous_hexDirA).add (hr_cont.mul continuous_hexDirA')
  have hβ'_cont : Continuous β' :=
    (hr'_cont.mul continuous_hexDirB).add (hr_cont.mul continuous_hexDirB')
  have hU'_cont : Continuous U' :=
    continuous_const.mul ((continuous_const.mul hα'_cont).add hβ'_cont)
  have hV'_cont : Continuous V' :=
    continuous_const.mul (hα'_cont.add (continuous_const.mul hβ'_cont))
  have hU_per : U (2 * Real.pi) = U 0 := by
    have := hr_per 0; simp only [zero_add] at this
    simp only [U, this, show hexDirA (2 * Real.pi) = hexDirA 0 by
      simpa using hexDirA_periodic 0, show hexDirB (2 * Real.pi) = hexDirB 0 by
      simpa using hexDirB_periodic 0]
  have hV_per : V (2 * Real.pi) = V 0 := by
    have := hr_per 0; simp only [zero_add] at this
    simp only [V, this, show hexDirA (2 * Real.pi) = hexDirA 0 by
      simpa using hexDirA_periodic 0, show hexDirB (2 * Real.pi) = hexDirB 0 by
      simpa using hexDirB_periodic 0]
  -- Pointwise Jacobian identity: `V θ * U' θ - U θ * V' θ = -3 * L^2 * (2 / √3) * (r_fn θ)^2`.
  have hjac : ∀ θ, V θ * U' θ - U θ * V' θ =
      -(3 * L ^ 2 * (2 / Real.sqrt 3) * (r_fn θ) ^ 2) := fun θ ↦ by
    have hdet := hexDir_det θ
    simp only [U, V, U', V', α', β']
    linear_combination -3 * L ^ 2 * (r_fn θ) ^ 2 * hdet
  -- Homotopy family `J(λ) = ∫₀^{2π} F(λ, θ) dθ`, with `J(0) = 0` and `J'(λ) = ∫₀^{2π} K(λ, θ) dθ < 0` on `(0, 1)`.
  let E : ℝ → ℝ → ℝ := fun lam θ ↦ Real.exp (c₀ + lam * (U θ + V θ))
  let F : ℝ → ℝ → ℝ := fun lam θ ↦ E lam θ * (lam * U' θ)
  let H : ℝ → ℝ → ℝ := fun lam θ ↦ E lam θ * U θ
  let F_lam : ℝ → ℝ → ℝ := fun lam θ ↦ E lam θ * (1 + lam * (U θ + V θ)) * U' θ
  let H_th : ℝ → ℝ → ℝ := fun lam θ ↦ E lam θ * (lam * (U' θ + V' θ) * U θ + U' θ)
  let K : ℝ → ℝ → ℝ := fun lam θ ↦ E lam θ * lam * (V θ * U' θ - U θ * V' θ)
  let J : ℝ → ℝ := fun lam ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F lam θ
  let J' : ℝ → ℝ := fun lam ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), K lam θ
  have hK_eq : ∀ lam θ, F_lam lam θ - H_th lam θ = K lam θ := fun lam θ ↦ by
    simp only [F_lam, H_th, K]; ring
  have hF_deriv : ∀ θ lam, HasDerivAt (fun s ↦ F s θ) (F_lam lam θ) lam := fun θ lam ↦ by
    have hE : HasDerivAt (fun s ↦ E s θ) (E lam θ * (U θ + V θ)) lam := by
      have h1 := ((hasDerivAt_id lam).mul_const (U θ + V θ)).const_add c₀
      simpa [E, one_mul] using h1.exp
    have h2 : HasDerivAt (fun s ↦ s * U' θ) (U' θ) lam := by
      simpa using (hasDerivAt_id lam).mul_const (U' θ)
    refine (hE.mul h2).congr_deriv ?_
    simp only [F_lam]; ring
  have hH_deriv : ∀ lam θ, HasDerivAt (fun t ↦ H lam t) (H_th lam θ) θ := fun lam θ ↦ by
    have hE : HasDerivAt (fun t ↦ E lam t) (E lam θ * (lam * (U' θ + V' θ))) θ := by
      have h1 := (((hU_deriv θ).add (hV_deriv θ)).const_mul lam).const_add c₀
      simpa [E] using h1.exp
    refine (hE.mul (hU_deriv θ)).congr_deriv ?_
    simp only [H_th]; ring
  have hE_cont2 : Continuous (fun p : ℝ × ℝ ↦ E p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.add
      (continuous_fst.mul ((hU_cont.comp continuous_snd).add (hV_cont.comp continuous_snd))))
  have hFl_cont2 : Continuous (fun p : ℝ × ℝ ↦ F_lam p.1 p.2) :=
    (hE_cont2.mul (continuous_const.add (continuous_fst.mul
      ((hU_cont.comp continuous_snd).add (hV_cont.comp continuous_snd))))).mul
      (hU'_cont.comp continuous_snd)
  have hHt_cont2 : Continuous (fun p : ℝ × ℝ ↦ H_th p.1 p.2) :=
    hE_cont2.mul (((continuous_fst.mul
      ((hU'_cont.comp continuous_snd).add (hV'_cont.comp continuous_snd))).mul
      (hU_cont.comp continuous_snd)).add (hU'_cont.comp continuous_snd))
  have hF_cont : ∀ lam, Continuous (fun θ ↦ F lam θ) := fun lam ↦
    (hE_cont2.comp (continuous_const.prodMk continuous_id)).mul (continuous_const.mul hU'_cont)
  -- Compute `∫_θ H_th(λ, θ) dθ = 0` by `2π`-periodicity.
  have hIntH : ∀ lam, ∫ θ in (0 : ℝ)..(2 * Real.pi), H_th lam θ = 0 := fun lam ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hH_deriv lam θ)
      ((hHt_cont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
    have hHper : H lam (2 * Real.pi) = H lam 0 := by simp [H, E, hU_per, hV_per]
    rw [hftc, hHper, sub_self]
  -- Differentiate `J` under the integral sign via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
  have hJ_deriv : ∀ lam₀ : ℝ, HasDerivAt J (J' lam₀) lam₀ := fun lam₀ ↦ by
    have hK_comp : IsCompact (Set.Icc (lam₀ - 1) (lam₀ + 1) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hFl_cont2.continuousOn
    have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds lam₀ zero_lt_one)
      (Filter.Eventually.of_forall fun lam ↦ (hF_cont lam).aestronglyMeasurable)
      ((hF_cont lam₀).intervalIntegrable 0 (2 * Real.pi))
      ((hFl_cont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ hθ lam hlam ↦ by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hlam
        exact hM (lam, θ) ⟨⟨by linarith, by linarith⟩, ⟨le_of_lt hθ.1, hθ.2⟩⟩)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ M) MeasureTheory.volume 0 (2 * Real.pi))
      (Filter.Eventually.of_forall fun θ _ lam _ ↦ hF_deriv θ lam)
    have hFl_int : IntervalIntegrable (fun θ ↦ F_lam lam₀ θ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hFl_cont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have hHt_int : IntervalIntegrable (fun θ ↦ H_th lam₀ θ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hHt_cont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
    have heq_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), F_lam lam₀ θ) = J' lam₀ := by
      calc (∫ θ in (0 : ℝ)..(2 * Real.pi), F_lam lam₀ θ)
          = (∫ θ in (0 : ℝ)..(2 * Real.pi), F_lam lam₀ θ) -
              (∫ θ in (0 : ℝ)..(2 * Real.pi), H_th lam₀ θ) := by rw [hIntH lam₀, sub_zero]
        _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (F_lam lam₀ θ - H_th lam₀ θ) :=
              (intervalIntegral.integral_sub hFl_int hHt_int).symm
        _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), K lam₀ θ :=
              intervalIntegral.integral_congr fun θ _ ↦ hK_eq lam₀ θ
    rw [heq_int] at hdiff
    exact hdiff.2
  -- Show `J' lam < 0` for all `lam > 0`.
  have hJ'_neg : ∀ lam : ℝ, 0 < lam → J' lam < 0 := fun lam hlam ↦ by
    have hK_cont : Continuous (fun θ ↦ K lam θ) :=
      ((hE_cont2.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
        ((hV_cont.mul hU'_cont).sub (hU_cont.mul hV'_cont))
    have hneg_pt : ∀ θ, 0 < -K lam θ := fun θ ↦ by
      rw [show -K lam θ = E lam θ * lam * (3 * L ^ 2 * (2 / Real.sqrt 3) * (r_fn θ) ^ 2) by
        simp only [K, hjac θ]; ring]
      have hEpos : 0 < E lam θ := Real.exp_pos _
      have hrpos : 0 < r_fn θ := hr_pos θ
      have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    have hpos_neg : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), (-K lam θ) :=
      intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        hK_cont.neg.continuousOn (fun θ _ ↦ le_of_lt (hneg_pt θ))
        ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, hneg_pt 0⟩
    rw [intervalIntegral.integral_neg] at hpos_neg
    linarith
  have hanti : StrictAntiOn J (Set.Icc (0 : ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1)
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hJ_deriv t).continuousAt).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hJ_deriv t).deriv]
      exact hJ'_neg t ht.1
  have hJ0 : J 0 = 0 := by simp [J, F]
  have hI1_neg : ∫ θ in (0 : ℝ)..(2 * Real.pi), F 1 θ < 0 := by
    have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    rwa [hJ0] at hlt
  -- Relate the target integral to `σx * σy * ∫ F(1, θ) dθ`.
  have hrel : (fun θ ↦ (σy * Real.exp (L * (α θ + 2 * β θ))) *
      (σx * Real.exp (L * (2 * α θ + β θ)) * (L * (2 * α' θ + β' θ)))) =
      fun θ ↦ (σx * σy) * F 1 θ := by
    ext θ
    simp only [F, E, U, V, U', c₀, α, β, one_mul]
    have hexp : Real.exp (L * (cα + r_fn θ * hexDirA θ + 2 * (cβ + r_fn θ * hexDirB θ))) *
        Real.exp (L * (2 * (cα + r_fn θ * hexDirA θ) + (cβ + r_fn θ * hexDirB θ))) =
        Real.exp (L * (3 * cα + 3 * cβ) +
          (L * r_fn θ * (2 * hexDirA θ + hexDirB θ) +
            L * r_fn θ * (hexDirA θ + 2 * hexDirB θ))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination (σx * σy * (L * (2 * α' θ + β' θ))) * hexp
  rw [hrel, intervalIntegral.integral_const_mul]
  have hσ_ne : σx * σy ≠ 0 := by
    rcases hσx with rfl | rfl <;> rcases hσy with rfl | rfl <;> norm_num
  exact mul_ne_zero hσ_ne (ne_of_lt hI1_neg)

/-! ## 3. Star-Shaped Hexagonal Log-Polar SmoothOval Constructor -/

private noncomputable def hexStarPsi (σx σy L cα cβ θ r : ℝ) : ℝ × ℝ :=
  hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)

private noncomputable def hexStarE (L cα cβ θ r : ℝ) : ℝ :=
  Real.exp (-L * hexQ (cα + r * hexDirA θ) (cβ + r * hexDirB θ))

private noncomputable def hexStarPhi (f : MvPolynomial (Fin 2) ℝ)
    (σx σy sgn L cα cβ θ r : ℝ) : ℝ :=
  hexStarE L cα cβ θ r *
    (sgn * MvPolynomial.eval ![(hexStarPsi σx σy L cα cβ θ r).1,
      (hexStarPsi σx σy L cα cβ θ r).2] f)

private noncomputable def hexStarPhiR (f : MvPolynomial (Fin 2) ℝ)
    (σx σy sgn L cα cβ θ r : ℝ) : ℝ :=
  let Ψ := hexStarPsi σx σy L cα cβ θ r
  hexStarE L cα cβ θ r * (sgn * (
    MvPolynomial.eval ![Ψ.1, Ψ.2] (pderiv 0 f) *
      (Ψ.1 * (L * (2 * hexDirA θ + hexDirB θ))) +
    MvPolynomial.eval ![Ψ.1, Ψ.2] (pderiv 1 f) *
      (Ψ.2 * (L * (hexDirA θ + 2 * hexDirB θ))) -
    L * hexInner (cα + r * hexDirA θ) (cβ + r * hexDirB θ) (hexDirA θ) (hexDirB θ) *
      MvPolynomial.eval ![Ψ.1, Ψ.2] f))

private noncomputable def hexStarPhiTheta (f : MvPolynomial (Fin 2) ℝ)
    (σx σy sgn L cα cβ θ r : ℝ) : ℝ :=
  let Ψ := hexStarPsi σx σy L cα cβ θ r
  hexStarE L cα cβ θ r * (sgn * (
    MvPolynomial.eval ![Ψ.1, Ψ.2] (pderiv 0 f) *
      (Ψ.1 * (L * r * (2 * hexDirA' θ + hexDirB' θ))) +
    MvPolynomial.eval ![Ψ.1, Ψ.2] (pderiv 1 f) *
      (Ψ.2 * (L * r * (hexDirA' θ + 2 * hexDirB' θ))) -
    L * r * hexInner (cα + r * hexDirA θ) (cβ + r * hexDirB θ) (hexDirA' θ) (hexDirB' θ) *
      MvPolynomial.eval ![Ψ.1, Ψ.2] f))

private lemma continuous_hexStarPsi (σx σy L cα cβ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ hexStarPsi σx σy L cα cβ p.1 p.2) := by
  have hα : Continuous (fun p : ℝ × ℝ ↦ cα + p.2 * hexDirA p.1) :=
    continuous_const.add (continuous_snd.mul (continuous_hexDirA.comp continuous_fst))
  have hβ : Continuous (fun p : ℝ × ℝ ↦ cβ + p.2 * hexDirB p.1) :=
    continuous_const.add (continuous_snd.mul (continuous_hexDirB.comp continuous_fst))
  exact (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_const.mul hα).add hβ)))).prodMk
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (hα.add (continuous_const.mul hβ)))))

private lemma continuous_hexStarE (L cα cβ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ hexStarE L cα cβ p.1 p.2) := by
  have hα : Continuous (fun p : ℝ × ℝ ↦ cα + p.2 * hexDirA p.1) :=
    continuous_const.add (continuous_snd.mul (continuous_hexDirA.comp continuous_fst))
  have hβ : Continuous (fun p : ℝ × ℝ ↦ cβ + p.2 * hexDirB p.1) :=
    continuous_const.add (continuous_snd.mul (continuous_hexDirB.comp continuous_fst))
  exact Real.continuous_exp.comp (continuous_const.mul
    (((hα.pow 2).add (hβ.pow 2)).add (hα.mul hβ)))

private lemma continuous_hexStarPhiR (f : MvPolynomial (Fin 2) ℝ) (σx σy sgn L cα cβ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ hexStarPhiR f σx σy sgn L cα cβ p.1 p.2) := by
  have hΨ := continuous_hexStarPsi σx σy L cα cβ
  have hE := continuous_hexStarE L cα cβ
  have hf := (continuous_eval_mv2 f).comp hΨ
  have hf0 := (continuous_eval_mv2 (pderiv 0 f)).comp hΨ
  have hf1 := (continuous_eval_mv2 (pderiv 1 f)).comp hΨ
  have hα : Continuous (fun p : ℝ × ℝ ↦ cα + p.2 * hexDirA p.1) :=
    continuous_const.add (continuous_snd.mul (continuous_hexDirA.comp continuous_fst))
  have hβ : Continuous (fun p : ℝ × ℝ ↦ cβ + p.2 * hexDirB p.1) :=
    continuous_const.add (continuous_snd.mul (continuous_hexDirB.comp continuous_fst))
  have hIn : Continuous (fun p : ℝ × ℝ ↦
      hexInner (cα + p.2 * hexDirA p.1) (cβ + p.2 * hexDirB p.1) (hexDirA p.1) (hexDirB p.1)) :=
    (((continuous_const.mul hα).add hβ).mul (continuous_hexDirA.comp continuous_fst)).add
      ((hα.add (continuous_const.mul hβ)).mul (continuous_hexDirB.comp continuous_fst))
  exact hE.mul (continuous_const.mul
    (((hf0.mul ((continuous_fst.comp hΨ).mul
      (continuous_const.mul ((continuous_const.mul (continuous_hexDirA.comp continuous_fst)).add
        (continuous_hexDirB.comp continuous_fst))))).add
     (hf1.mul ((continuous_snd.comp hΨ).mul
      (continuous_const.mul ((continuous_hexDirA.comp continuous_fst).add
        (continuous_const.mul (continuous_hexDirB.comp continuous_fst))))))).sub
     ((continuous_const.mul hIn).mul hf)))

private lemma continuous_hexStarPhiTheta (f : MvPolynomial (Fin 2) ℝ) (σx σy sgn L cα cβ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ hexStarPhiTheta f σx σy sgn L cα cβ p.1 p.2) := by
  have hΨ := continuous_hexStarPsi σx σy L cα cβ
  have hE := continuous_hexStarE L cα cβ
  have hf := (continuous_eval_mv2 f).comp hΨ
  have hf0 := (continuous_eval_mv2 (pderiv 0 f)).comp hΨ
  have hf1 := (continuous_eval_mv2 (pderiv 1 f)).comp hΨ
  have hα : Continuous (fun p : ℝ × ℝ ↦ cα + p.2 * hexDirA p.1) :=
    continuous_const.add (continuous_snd.mul (continuous_hexDirA.comp continuous_fst))
  have hβ : Continuous (fun p : ℝ × ℝ ↦ cβ + p.2 * hexDirB p.1) :=
    continuous_const.add (continuous_snd.mul (continuous_hexDirB.comp continuous_fst))
  have hIn : Continuous (fun p : ℝ × ℝ ↦
      hexInner (cα + p.2 * hexDirA p.1) (cβ + p.2 * hexDirB p.1) (hexDirA' p.1) (hexDirB' p.1)) :=
    (((continuous_const.mul hα).add hβ).mul (continuous_hexDirA'.comp continuous_fst)).add
      ((hα.add (continuous_const.mul hβ)).mul (continuous_hexDirB'.comp continuous_fst))
  exact hE.mul (continuous_const.mul
    (((hf0.mul ((continuous_fst.comp hΨ).mul
      ((continuous_const.mul continuous_snd).mul
        ((continuous_const.mul (continuous_hexDirA'.comp continuous_fst)).add
          (continuous_hexDirB'.comp continuous_fst))))).add
     (hf1.mul ((continuous_snd.comp hΨ).mul
      ((continuous_const.mul continuous_snd).mul
        ((continuous_hexDirA'.comp continuous_fst).add
          (continuous_const.mul (continuous_hexDirB'.comp continuous_fst))))))).sub
     (((continuous_const.mul continuous_snd).mul hIn).mul hf)))

private lemma hasDerivAt_hexStarPhi_r (f : MvPolynomial (Fin 2) ℝ)
    (σx σy sgn L cα cβ θ r : ℝ) :
    HasDerivAt (fun u ↦ hexStarPhi f σx σy sgn L cα cβ θ u)
      (hexStarPhiR f σx σy sgn L cα cβ θ r) r := by
  have hαd : HasDerivAt (fun u ↦ cα + u * hexDirA θ) (hexDirA θ) r := by
    simpa using ((hasDerivAt_id r).mul_const (hexDirA θ)).const_add cα
  have hβd : HasDerivAt (fun u ↦ cβ + u * hexDirB θ) (hexDirB θ) r := by
    simpa using ((hasDerivAt_id r).mul_const (hexDirB θ)).const_add cβ
  have hx : HasDerivAt (fun u ↦ (hexStarPsi σx σy L cα cβ θ u).1)
      ((hexStarPsi σx σy L cα cβ θ r).1 * (L * (2 * hexDirA θ + hexDirB θ))) r := by
    have hlin : HasDerivAt (fun u ↦ L * (2 * (cα + u * hexDirA θ) + (cβ + u * hexDirB θ)))
        (L * (2 * hexDirA θ + hexDirB θ)) r :=
      (((hαd.const_mul 2).add hβd).const_mul L).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp only [Pi.add_apply])
    refine (hlin.exp.const_mul σx).congr_deriv ?_
    simp only [hexStarPsi, hexLogMap]; ring
  have hy : HasDerivAt (fun u ↦ (hexStarPsi σx σy L cα cβ θ u).2)
      ((hexStarPsi σx σy L cα cβ θ r).2 * (L * (hexDirA θ + 2 * hexDirB θ))) r := by
    have hlin : HasDerivAt (fun u ↦ L * ((cα + u * hexDirA θ) + 2 * (cβ + u * hexDirB θ)))
        (L * (hexDirA θ + 2 * hexDirB θ)) r :=
      ((hαd.add (hβd.const_mul 2)).const_mul L).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp only [Pi.add_apply])
    refine (hlin.exp.const_mul σy).congr_deriv ?_
    simp only [hexStarPsi, hexLogMap]; ring
  have hF := (hasDerivAt_eval_mv2 f hx hy).const_mul sgn
  have hQ : HasDerivAt (fun u ↦ hexQ (cα + u * hexDirA θ) (cβ + u * hexDirB θ))
      (hexInner (cα + r * hexDirA θ) (cβ + r * hexDirB θ) (hexDirA θ) (hexDirB θ)) r := by
    refine (((hαd.pow 2).add (hβd.pow 2)).add (hαd.mul hβd)).congr_deriv ?_
    unfold hexInner; ring
  have hE : HasDerivAt (fun u ↦ hexStarE L cα cβ θ u)
      (hexStarE L cα cβ θ r *
        (-L * hexInner (cα + r * hexDirA θ) (cβ + r * hexDirB θ) (hexDirA θ) (hexDirB θ))) r := by
    refine ((hQ.const_mul (-L)).exp).congr_deriv ?_
    simp only [hexStarE]
  refine (hE.mul hF).congr_deriv ?_
  simp only [hexStarPhiR]; ring

private lemma hasDerivAt_hexStarPhi_θ (f : MvPolynomial (Fin 2) ℝ)
    (σx σy sgn L cα cβ θ r : ℝ) :
    HasDerivAt (fun t ↦ hexStarPhi f σx σy sgn L cα cβ t r)
      (hexStarPhiTheta f σx σy sgn L cα cβ θ r) θ := by
  have hαd : HasDerivAt (fun t ↦ cα + r * hexDirA t) (r * hexDirA' θ) θ :=
    ((hasDerivAt_hexDirA θ).const_mul r).const_add cα
  have hβd : HasDerivAt (fun t ↦ cβ + r * hexDirB t) (r * hexDirB' θ) θ :=
    ((hasDerivAt_hexDirB θ).const_mul r).const_add cβ
  have hx : HasDerivAt (fun t ↦ (hexStarPsi σx σy L cα cβ t r).1)
      ((hexStarPsi σx σy L cα cβ θ r).1 * (L * r * (2 * hexDirA' θ + hexDirB' θ))) θ := by
    have hlin : HasDerivAt (fun t ↦ L * (2 * (cα + r * hexDirA t) + (cβ + r * hexDirB t)))
        (L * r * (2 * hexDirA' θ + hexDirB' θ)) θ :=
      ((((hαd.const_mul 2).add hβd).const_mul L).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.add_apply])).congr_deriv
        (by ring)
    refine (hlin.exp.const_mul σx).congr_deriv ?_
    simp only [hexStarPsi, hexLogMap]; ring
  have hy : HasDerivAt (fun t ↦ (hexStarPsi σx σy L cα cβ t r).2)
      ((hexStarPsi σx σy L cα cβ θ r).2 * (L * r * (hexDirA' θ + 2 * hexDirB' θ))) θ := by
    have hlin : HasDerivAt (fun t ↦ L * ((cα + r * hexDirA t) + 2 * (cβ + r * hexDirB t)))
        (L * r * (hexDirA' θ + 2 * hexDirB' θ)) θ :=
      (((hαd.add (hβd.const_mul 2)).const_mul L).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.add_apply])).congr_deriv
        (by ring)
    refine (hlin.exp.const_mul σy).congr_deriv ?_
    simp only [hexStarPsi, hexLogMap]; ring
  have hF := (hasDerivAt_eval_mv2 f hx hy).const_mul sgn
  have hQ : HasDerivAt (fun t ↦ hexQ (cα + r * hexDirA t) (cβ + r * hexDirB t))
      (r * hexInner (cα + r * hexDirA θ) (cβ + r * hexDirB θ) (hexDirA' θ) (hexDirB' θ)) θ := by
    refine (((hαd.pow 2).add (hβd.pow 2)).add (hαd.mul hβd)).congr_deriv ?_
    unfold hexInner; ring
  have hE : HasDerivAt (fun t ↦ hexStarE L cα cβ t r)
      (hexStarE L cα cβ θ r *
        (-L * (r * hexInner (cα + r * hexDirA θ) (cβ + r * hexDirB θ)
          (hexDirA' θ) (hexDirB' θ)))) θ := by
    refine ((hQ.const_mul (-L)).exp).congr_deriv ?_
    simp only [hexStarE]
  refine (hE.mul hF).congr_deriv ?_
  simp only [hexStarPhiTheta]; ring

private lemma implicit_root_continuous {r_min R : ℝ}
    (φ : ℝ → ℝ → ℝ) (r_fn : ℝ → ℝ)
    (hφ_cont : Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2))
    (hmono : ∀ θ, StrictMonoOn (fun r ↦ φ θ r) (Set.Icc r_min R))
    (hr_mem : ∀ θ, r_fn θ ∈ Set.Ioo r_min R)
    (hr_zero : ∀ θ, φ θ (r_fn θ) = 0) :
    Continuous r_fn := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let r₀ := r_fn θ₀
  let ε' := min (ε / 2) (min (r₀ - r_min) (R - r₀))
  have hε'_pos : 0 < ε' := by
    have h1 := (hr_mem θ₀).1
    have h2 := (hr_mem θ₀).2
    positivity
  have hmem1 : r₀ - ε' ∈ Set.Icc r_min R :=
    ⟨by linarith [min_le_right (ε / 2) (min (r₀ - r_min) (R - r₀)), min_le_left (r₀ - r_min) (R - r₀)],
     by linarith [(hr_mem θ₀).2]⟩
  have hmem2 : r₀ + ε' ∈ Set.Icc r_min R :=
    ⟨by linarith [(hr_mem θ₀).1],
     by linarith [min_le_right (ε / 2) (min (r₀ - r_min) (R - r₀)), min_le_right (r₀ - r_min) (R - r₀)]⟩
  have hlo_lt : φ θ₀ (r₀ - ε') < 0 := by
    have hlt := hmono θ₀ hmem1 ⟨le_of_lt (hr_mem θ₀).1, le_of_lt (hr_mem θ₀).2⟩ (by linarith)
    dsimp only at hlt
    rwa [hr_zero θ₀] at hlt
  have hhi_gt : 0 < φ θ₀ (r₀ + ε') := by
    have hlt := hmono θ₀ ⟨le_of_lt (hr_mem θ₀).1, le_of_lt (hr_mem θ₀).2⟩ hmem2 (by linarith)
    dsimp only at hlt
    rwa [hr_zero θ₀] at hlt
  have hcont_lo : ContinuousAt (fun θ ↦ φ θ (r₀ - ε')) θ₀ :=
    (hφ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hcont_hi : ContinuousAt (fun θ ↦ φ θ (r₀ + ε')) θ₀ :=
    (hφ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp (hcont_lo.eventually (gt_mem_nhds hlo_lt))
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp (hcont_hi.eventually (lt_mem_nhds hhi_gt))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ ↦ ?_⟩
  have hlo' : φ θ (r₀ - ε') < 0 := h1 (lt_of_lt_of_le hθ (min_le_left _ _))
  have hhi' : 0 < φ θ (r₀ + ε') := h2 (lt_of_lt_of_le hθ (min_le_right _ _))
  have hlt1 : r₀ - ε' < r_fn θ := by
    by_contra hge; push Not at hge
    have hle := (hmono θ).monotoneOn ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩ hmem1 hge
    rw [hr_zero θ] at hle; linarith
  have hlt2 : r_fn θ < r₀ + ε' := by
    by_contra hge; push Not at hge
    have hle := (hmono θ).monotoneOn hmem2 ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩ hge
    rw [hr_zero θ] at hle; linarith
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith

private lemma isOpen_hexStarW {σx σy L cα cβ R : ℝ} (hL : 0 < L) :
    IsOpen {p : ℝ × ℝ | 0 < σx * p.1 ∧ 0 < σy * p.2 ∧
      hexQ ((hexLogInv L p.1 p.2).1 - cα) ((hexLogInv L p.1 p.2).2 - cβ) < R ^ 2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hx_ne : p.1 ≠ 0 := fun h0 ↦ by
    have := hp.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hy_ne : p.2 ≠ 0 := fun h0 ↦ by
    have := hp.2.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ σx * q.1) p :=
    (continuous_const.mul continuous_fst).continuousAt
  have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ σy * q.2) p :=
    (continuous_const.mul continuous_snd).continuousAt
  have hcQ : ContinuousAt (fun q : ℝ × ℝ ↦
      hexQ ((hexLogInv L q.1 q.2).1 - cα) ((hexLogInv L q.1 q.2).2 - cβ)) p := by
    have hinv := continuous_hexLogInv hL hx_ne hy_ne
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (hexLogInv L q.1 q.2).1 - cα) p :=
      (continuous_fst.continuousAt.comp hinv).sub continuousAt_const
    have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (hexLogInv L q.1 q.2).2 - cβ) p :=
      (continuous_snd.continuousAt.comp hinv).sub continuousAt_const
    exact ((h1.pow 2).add (h2.pow 2)).add (h1.mul h2)
  filter_upwards [hc1.eventually (lt_mem_nhds hp.1), hc2.eventually (lt_mem_nhds hp.2.1),
    hcQ.eventually (gt_mem_nhds hp.2.2)] with q hq1 hq2 hq3
  exact ⟨hq1, hq2, hq3⟩

private lemma hexStar_loop_inj {σx σy L cα cβ : ℝ}
    (hσx_abs : |σx| = 1) (hσy_abs : |σy| = 1) (hL : 0 < L)
    (r_fn : ℝ → ℝ) (hr_pos : ∀ θ, 0 < r_fn θ) :
    Set.InjOn (fun θ ↦ hexStarPsi σx σy L cα cβ θ (r_fn θ)) (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hEq
  have hinj_log := @hexLogMap_injective σx σy L hσx_abs hσy_abs hL
    (cα + r_fn s * hexDirA s, cβ + r_fn s * hexDirB s)
    (cα + r_fn t * hexDirA t, cβ + r_fn t * hexDirB t) hEq
  have h1 : r_fn s * hexDirA s = r_fn t * hexDirA t := by
    have := congr_arg Prod.fst hinj_log; dsimp only at this; linarith
  have h2 : r_fn s * hexDirB s = r_fn t * hexDirB t := by
    have := congr_arg Prod.snd hinj_log; dsimp only at this; linarith
  have hr_sq : r_fn s ^ 2 = r_fn t ^ 2 := by
    have hQs : hexQ (r_fn s * hexDirA s) (r_fn s * hexDirB s) = r_fn s ^ 2 := by
      have := hexQ_hexDir s; unfold hexQ at this ⊢; linear_combination r_fn s ^ 2 * this
    have hQt : hexQ (r_fn t * hexDirA t) (r_fn t * hexDirB t) = r_fn t ^ 2 := by
      have := hexQ_hexDir t; unfold hexQ at this ⊢; linear_combination r_fn t ^ 2 * this
    rw [← hQs, h1, h2, hQt]
  have hrs : r_fn s = r_fn t := by
    have hs0 : 0 < r_fn s := hr_pos s
    have ht0 : 0 < r_fn t := hr_pos t
    nlinarith
  have hrne : r_fn s ≠ 0 := ne_of_gt (hr_pos s)
  have hA : hexDirA s = hexDirA t := mul_left_cancel₀ hrne (h1.trans (by rw [hrs]))
  have hB : hexDirB s = hexDirB t := mul_left_cancel₀ hrne (h2.trans (by rw [hrs]))
  have hcs := (hexDir_to_cos_sin (hexDirA t) (hexDirB t) s).mp ⟨hA.symm, hB.symm⟩
  have hct := (hexDir_to_cos_sin (hexDirA t) (hexDirB t) t).mp ⟨rfl, rfl⟩
  have hcos : Real.cos s = Real.cos t := hcs.1.trans hct.1.symm
  have hsin : Real.sin s = Real.sin t := hcs.2.trans hct.2.symm
  have hsub : Real.cos (s - t) = 1 := by
    rw [Real.cos_sub, hcos, hsin]; simpa [sq] using Real.cos_sq_add_sin_sq t
  rw [Real.cos_eq_one_iff] at hsub
  rcases hsub with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have hpi := Real.pi_pos
    have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hs.1, ht.2]
    have h2 : (k : ℝ) < 1 := by nlinarith [hs.2, ht.1]
    have h1z : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2z : k < 1 := by exact_mod_cast h2
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

private lemma hexStar_loop_deriv_ne_zero {σx σy L cα cβ : ℝ}
    (hσx : σx = 1 ∨ σx = -1) (hσy : σy = 1 ∨ σy = -1) (hL : 0 < L)
    (r_fn r_fn' : ℝ → ℝ) (hr_pos : ∀ θ, 0 < r_fn θ) (θ : ℝ) :
    let p := hexStarPsi σx σy L cα cβ θ (r_fn θ)
    let α' := r_fn' θ * hexDirA θ + r_fn θ * hexDirA' θ
    let β' := r_fn' θ * hexDirB θ + r_fn θ * hexDirB' θ
    ((p.1 * (L * (2 * α' + β')), p.2 * (L * (α' + 2 * β'))) : ℝ × ℝ) ≠ 0 := by
  intro p α' β' h0
  have h1 := congr_arg Prod.fst h0
  have h2 := congr_arg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hx_ne : p.1 ≠ 0 := by
    have hq := (hexLogMap_quad_pos (L := L) (α := cα + r_fn θ * hexDirA θ)
      (β := cβ + r_fn θ * hexDirB θ) hσx hσy).1
    intro hz; change 0 < σx * p.1 at hq; rw [hz, mul_zero] at hq; exact lt_irrefl 0 hq
  have hy_ne : p.2 ≠ 0 := by
    have hq := (hexLogMap_quad_pos (L := L) (α := cα + r_fn θ * hexDirA θ)
      (β := cβ + r_fn θ * hexDirB θ) hσx hσy).2
    intro hz; change 0 < σy * p.2 at hq; rw [hz, mul_zero] at hq; exact lt_irrefl 0 hq
  have hLne : L ≠ 0 := ne_of_gt hL
  have hA : 2 * α' + β' = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hx_ne
    · exact (mul_eq_zero.mp h).resolve_left hLne
  have hB : α' + 2 * β' = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hy_ne
    · exact (mul_eq_zero.mp h).resolve_left hLne
  have hα'0 : α' = 0 := by linarith
  have hβ'0 : β' = 0 := by linarith
  have hdet : hexDirA θ * β' - hexDirB θ * α' = r_fn θ * (2 / Real.sqrt 3) := by
    have := hexDir_det θ
    simp only [α', β']; linear_combination r_fn θ * this
  rw [hα'0, hβ'0, mul_zero, mul_zero, sub_zero] at hdet
  have hrpos : 0 < r_fn θ := hr_pos θ
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have : 0 < r_fn θ * (2 / Real.sqrt 3) := by positivity
  linarith

/-- **Hexagonal Log-Polar Star-Shaped Oval Lemma**:
Given `f : MvPolynomial (Fin 2) ℝ`, quadrant signs `σx, σy ∈ {±1}`, scale `L > 0`,
center `(cα, cβ)`, annulus `0 < r_min < R`, and a sign `sgn ∈ {±1}` such that
`φ(θ, r) := exp(-L Q(α, β)) * sgn * f(hexLogMap σx σy L (cα + r hexDirA θ, cβ + r hexDirB θ))`
satisfies:
- `sgn * f < 0` for all `r ∈ [0, r_min]`,
- `0 < sgn * f` at `r = R`, and
- `∂_r φ(θ, r) > 0` for all `r ∈ [r_min, R]`,
then `{f = 0}` inside the open `Q`-disk `W = {hexLogMap(α, β) | hexQ (α - cα) (β - cβ) < R^2}`
is a single `SmoothOval f` with period `2π` and `O.W = W`. -/
lemma smoothOval_of_hexStar (f : MvPolynomial (Fin 2) ℝ)
    (σx σy sgn L cα cβ r_min R : ℝ)
    (hσx : σx = 1 ∨ σx = -1) (hσy : σy = 1 ∨ σy = -1) (hsgn : sgn = 1 ∨ sgn = -1)
    (hL : 0 < L) (hr_min : 0 < r_min) (hR : r_min < R)
    (hneg : ∀ θ : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) r_min,
      sgn * MvPolynomial.eval
        ![(hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).1,
          (hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).2] f < 0)
    (hpos : ∀ θ : ℝ,
      0 < sgn * MvPolynomial.eval
        ![(hexLogMap σx σy L (cα + R * hexDirA θ) (cβ + R * hexDirB θ)).1,
          (hexLogMap σx σy L (cα + R * hexDirA θ) (cβ + R * hexDirB θ)).2] f)
    (hderiv_pos : ∀ θ : ℝ, ∀ r ∈ Set.Icc r_min R,
      0 < sgn * (
        MvPolynomial.eval
          ![(hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).1,
            (hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).2] (pderiv 0 f) *
          ((hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).1 *
            (L * (2 * hexDirA θ + hexDirB θ))) +
        MvPolynomial.eval
          ![(hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).1,
            (hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).2] (pderiv 1 f) *
          ((hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).2 *
            (L * (hexDirA θ + 2 * hexDirB θ))) -
        L * hexInner (cα + r * hexDirA θ) (cβ + r * hexDirB θ) (hexDirA θ) (hexDirB θ) *
          MvPolynomial.eval
            ![(hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).1,
              (hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).2] f)) :
    ∃ O : SmoothOval f,
      O.T = 2 * Real.pi ∧
      O.W = {p : ℝ × ℝ | 0 < σx * p.1 ∧ 0 < σy * p.2 ∧
        hexQ ((hexLogInv L p.1 p.2).1 - cα) ((hexLogInv L p.1 p.2).2 - cβ) < R ^ 2} ∧
      ∀ θ : ℝ, ∃ r ∈ Set.Ioo r_min R,
        O.γ θ = hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ) := by
  have hσx_abs : |σx| = 1 := by rcases hσx with rfl | rfl <;> norm_num
  have hσy_abs : |σy| = 1 := by rcases hσy with rfl | rfl <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  let φ := hexStarPhi f σx σy sgn L cα cβ
  let φ_r := hexStarPhiR f σx σy sgn L cα cβ
  let φ_θ := hexStarPhiTheta f σx σy sgn L cα cβ
  have hΨ_cont := continuous_hexStarPsi σx σy L cα cβ
  have hE_cont := continuous_hexStarE L cα cβ
  have hφ_cont : Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2) :=
    hE_cont.mul (continuous_const.mul ((continuous_eval_mv2 f).comp hΨ_cont))
  have hφ_r_cont : Continuous (fun p : ℝ × ℝ ↦ φ_r p.1 p.2) :=
    continuous_hexStarPhiR f σx σy sgn L cα cβ
  have hφ_θ_cont : Continuous (fun p : ℝ × ℝ ↦ φ_θ p.1 p.2) :=
    continuous_hexStarPhiTheta f σx σy sgn L cα cβ
  -- Step 1: Unique root `r_fn θ ∈ (r_min, R)` for each `θ` by IVT + strict monotonicity.
  have hmono : ∀ θ, StrictMonoOn (fun r ↦ φ θ r) (Set.Icc r_min R) := fun θ ↦ by
    apply strictMonoOn_of_deriv_pos (convex_Icc r_min R)
    · exact (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hasDerivAt_hexStarPhi_r f σx σy sgn L cα cβ θ r).deriv]
      exact mul_pos (Real.exp_pos _) (hderiv_pos θ r ⟨le_of_lt hr.1, le_of_lt hr.2⟩)
  have hex_r : ∀ θ : ℝ, ∃ r ∈ Set.Ioo r_min R, φ θ r = 0 := fun θ ↦ by
    have hcont_r : ContinuousOn (fun r ↦ φ θ r) (Set.Icc r_min R) :=
      (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hlo : φ θ r_min < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos _) (hneg θ r_min ⟨le_of_lt hr_min, le_rfl⟩)
    have hhi : 0 < φ θ R := mul_pos (Real.exp_pos _) (hpos θ)
    obtain ⟨r, hr_mem, hr_eq⟩ :=
      intermediate_value_Icc (le_of_lt hR) hcont_r ⟨le_of_lt hlo, le_of_lt hhi⟩
    have hr1 : r_min < r := lt_of_le_of_ne hr_mem.1 (fun h0 ↦ by rw [← h0] at hr_eq; linarith)
    have hr2 : r < R := lt_of_le_of_ne hr_mem.2 (fun h0 ↦ by rw [h0] at hr_eq; linarith)
    exact ⟨r, ⟨hr1, hr2⟩, hr_eq⟩
  choose r_fn hr_mem hr_zero using hex_r
  have hr_uniq : ∀ θ r, r ∈ Set.Icc r_min R → φ θ r = 0 → r = r_fn θ := fun θ r hr h0 ↦
    (hmono θ).injOn hr ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩ (h0.trans (hr_zero θ).symm)
  have hr_per : ∀ θ, r_fn (θ + 2 * Real.pi) = r_fn θ := fun θ ↦ by
    symm
    apply hr_uniq (θ + 2 * Real.pi) (r_fn θ) ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩
    have hper : φ (θ + 2 * Real.pi) (r_fn θ) = φ θ (r_fn θ) := by
      simp only [φ, hexStarPhi, hexStarPsi, hexStarE, hexDirA_periodic, hexDirB_periodic]
    rw [hper]
    exact hr_zero θ
  -- Step 2: `r_fn` is `C¹` via `implicit_root_continuous` and `hasDerivAt_implicit_1d`.
  have hr_cont : Continuous r_fn :=
    implicit_root_continuous φ r_fn hφ_cont hmono hr_mem hr_zero
  let r_fn' : ℝ → ℝ := fun θ ↦ -φ_θ θ (r_fn θ) / φ_r θ (r_fn θ)
  have hr_deriv : ∀ θ, HasDerivAt r_fn (r_fn' θ) θ := fun θ ↦ by
    have hφ_r_ne : φ_r θ (r_fn θ) ≠ 0 :=
      ne_of_gt (mul_pos (Real.exp_pos _)
        (hderiv_pos θ (r_fn θ) ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩))
    exact hasDerivAt_implicit_1d
      (fun p : ℝ × ℝ ↦ φ p.1 p.2) (fun p : ℝ × ℝ ↦ φ_θ p.1 p.2) (fun p : ℝ × ℝ ↦ φ_r p.1 p.2)
      r_fn θ
      (Filter.Eventually.of_forall hr_zero)
      (hasDerivAt_hexStarPhi_θ f σx σy sgn L cα cβ θ (r_fn θ))
      (Filter.Eventually.of_forall fun p ↦ hasDerivAt_hexStarPhi_r f σx σy sgn L cα cβ p.1 p.2)
      hφ_r_cont.continuousAt
      hφ_r_ne
      hr_cont.continuousAt
  have hr'_cont : Continuous r_fn' :=
    (hφ_θ_cont.comp (continuous_id.prodMk hr_cont)).neg.div
      (hφ_r_cont.comp (continuous_id.prodMk hr_cont))
      (fun θ ↦ ne_of_gt (mul_pos (Real.exp_pos _)
        (hderiv_pos θ (r_fn θ) ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩)))
  -- Step 3: Build `SmoothOval f`.
  let γ : ℝ → ℝ × ℝ := fun θ ↦ hexStarPsi σx σy L cα cβ θ (r_fn θ)
  let α' : ℝ → ℝ := fun θ ↦ r_fn' θ * hexDirA θ + r_fn θ * hexDirA' θ
  let β' : ℝ → ℝ := fun θ ↦ r_fn' θ * hexDirB θ + r_fn θ * hexDirB' θ
  let γ' : ℝ → ℝ × ℝ := fun θ ↦
    ((γ θ).1 * (L * (2 * α' θ + β' θ)), (γ θ).2 * (L * (α' θ + 2 * β' θ)))
  let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < σx * p.1 ∧ 0 < σy * p.2 ∧
    hexQ ((hexLogInv L p.1 p.2).1 - cα) ((hexLogInv L p.1 p.2).2 - cβ) < R ^ 2}
  have hr_pos : ∀ θ, 0 < r_fn θ := fun θ ↦ lt_trans hr_min (hr_mem θ).1
  refine ⟨{
    T := 2 * Real.pi
    hT := by linarith [Real.pi_pos]
    γ := γ
    γ' := γ'
    hper := fun θ ↦ by simp only [γ, hexStarPsi, hr_per, hexDirA_periodic, hexDirB_periodic]
    hderiv := fun θ ↦ by
      have hαd : HasDerivAt (fun t ↦ cα + r_fn t * hexDirA t) (α' θ) θ :=
        ((hr_deriv θ).mul (hasDerivAt_hexDirA θ)).const_add cα
      have hβd : HasDerivAt (fun t ↦ cβ + r_fn t * hexDirB t) (β' θ) θ :=
        ((hr_deriv θ).mul (hasDerivAt_hexDirB θ)).const_add cβ
      have hx : HasDerivAt (fun t ↦ (γ t).1) ((γ θ).1 * (L * (2 * α' θ + β' θ))) θ := by
        have hlin : HasDerivAt (fun t ↦ L * (2 * (cα + r_fn t * hexDirA t) + (cβ + r_fn t * hexDirB t)))
            (L * (2 * α' θ + β' θ)) θ :=
          (((hαd.const_mul 2).add hβd).const_mul L).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.add_apply])
        refine (hlin.exp.const_mul σx).congr_deriv ?_
        simp only [γ, hexStarPsi, hexLogMap]; ring
      have hy : HasDerivAt (fun t ↦ (γ t).2) ((γ θ).2 * (L * (α' θ + 2 * β' θ))) θ := by
        have hlin : HasDerivAt (fun t ↦ L * ((cα + r_fn t * hexDirA t) + 2 * (cβ + r_fn t * hexDirB t)))
            (L * (α' θ + 2 * β' θ)) θ :=
          ((hαd.add (hβd.const_mul 2)).const_mul L).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.add_apply])
        refine (hlin.exp.const_mul σy).congr_deriv ?_
        simp only [γ, hexStarPsi, hexLogMap]; ring
      exact hx.prodMk hy
    hcont' := by
      have hα'_cont : Continuous α' :=
        (hr'_cont.mul continuous_hexDirA).add (hr_cont.mul continuous_hexDirA')
      have hβ'_cont : Continuous β' :=
        (hr'_cont.mul continuous_hexDirB).add (hr_cont.mul continuous_hexDirB')
      have hγ_cont : Continuous γ := hΨ_cont.comp (continuous_id.prodMk hr_cont)
      exact ((continuous_fst.comp hγ_cont).mul
        (continuous_const.mul ((continuous_const.mul hα'_cont).add hβ'_cont))).prodMk
        ((continuous_snd.comp hγ_cont).mul
          (continuous_const.mul (hα'_cont.add (continuous_const.mul hβ'_cont))))
    hγ'_ne := fun θ ↦ hexStar_loop_deriv_ne_zero hσx hσy hL r_fn r_fn' hr_pos θ
    hinj := hexStar_loop_inj hσx_abs hσy_abs hL r_fn hr_pos
    hon := fun θ ↦
      (mul_eq_zero.mp
        ((mul_eq_zero.mp (hr_zero θ)).resolve_left (ne_of_gt (Real.exp_pos _)))).resolve_left
        hsgn_ne
    hgrad := fun θ ↦ by
      by_contra h
      push Not at h
      have hf0 : MvPolynomial.eval ![(γ θ).1, (γ θ).2] f = 0 :=
        (mul_eq_zero.mp
          ((mul_eq_zero.mp (hr_zero θ)).resolve_left (ne_of_gt (Real.exp_pos _)))).resolve_left
          hsgn_ne
      have hdp := hderiv_pos θ (r_fn θ) ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩
      simp only [γ, hexStarPsi] at hf0 h
      simp only [h.1, h.2, hf0, zero_mul, add_zero, mul_zero, sub_zero] at hdp
      exact lt_irrefl 0 hdp
    harea := hexStar_signedArea_ne_zero hσx hσy hL r_fn r_fn' hr_pos hr_per hr_deriv hr'_cont
    W := W
    hW_open := isOpen_hexStarW hL
    hγW := fun p hp ↦ by
      rcases hp with ⟨θ, rfl⟩
      dsimp only [γ, hexStarPsi]
      refine ⟨(hexLogMap_quad_pos hσx hσy).1, (hexLogMap_quad_pos hσx hσy).2, ?_⟩
      rw [hexLogInv_hexLogMap hσx_abs hσy_abs hL]
      simp only [add_sub_cancel_left]
      have hQ : hexQ (r_fn θ * hexDirA θ) (r_fn θ * hexDirB θ) = r_fn θ ^ 2 := by
        have := hexQ_hexDir θ; unfold hexQ at this ⊢; linear_combination r_fn θ ^ 2 * this
      rw [hQ]
      have h1 := (hr_mem θ).1
      have h2 := (hr_mem θ).2
      nlinarith
    hW_isol := fun p hp hf0 ↦ by
      set α := (hexLogInv L p.1 p.2).1
      set β := (hexLogInv L p.1 p.2).2
      have hp_eq : p = hexLogMap σx σy L α β := (hexLogMap_hexLogInv hσx hσy hL hp.1 hp.2.1).symm
      by_cases h0 : α - cα = 0 ∧ β - cβ = 0
      · exfalso
        have hαc : α = cα := sub_eq_zero.mp h0.1
        have hβc : β = cβ := sub_eq_zero.mp h0.2
        have hneg0 := hneg 0 0 ⟨le_rfl, le_of_lt hr_min⟩
        simp only [zero_mul, add_zero] at hneg0
        rw [hp_eq, hαc, hβc] at hf0
        rw [hf0, mul_zero] at hneg0
        exact lt_irrefl 0 hneg0
      · have hne : α - cα ≠ 0 ∨ β - cβ ≠ 0 := by tauto
        obtain ⟨r, hr_p, θ, _, hαr, hβr, hr_sq⟩ := hexDir_polar_exists hne
        have hα_eq : α = cα + r * hexDirA θ := by linarith
        have hβ_eq : β = cβ + r * hexDirB θ := by linarith
        have hr_lt_R : r < R := by
          have hlt := hp.2.2
          rw [← hr_sq] at hlt
          nlinarith [lt_trans hr_min hR]
        have hφ0 : φ θ r = 0 := by
          simp only [φ, hexStarPhi, hexStarPsi, ← hα_eq, ← hβ_eq, ← hp_eq, hf0, mul_zero]
        have hr_gt_min : r_min < r := by
          by_contra hle; push Not at hle
          have hlt := mul_neg_of_pos_of_neg
            (Real.exp_pos (-L * hexQ (cα + r * hexDirA θ) (cβ + r * hexDirB θ)))
            (hneg θ r ⟨le_of_lt hr_p, hle⟩)
          change φ θ r < 0 at hlt
          linarith
        have hreq : r = r_fn θ := hr_uniq θ r ⟨le_of_lt hr_gt_min, le_of_lt hr_lt_R⟩ hφ0
        exact ⟨θ, by simp only [γ, hexStarPsi, ← hreq, ← hα_eq, ← hβ_eq, hp_eq]⟩
  }, rfl, rfl, fun θ ↦ ⟨r_fn θ, hr_mem θ, rfl⟩⟩

end LogarithmicRigidity
