/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveCore

/-!
# Section 4: Möbius-Reparametrized Star-Shaped Annulus & Unimodal Lens Ovals

Proves `smoothOval_of_mobius_annulus`, extending `smoothOval_of_starShaped_annulus` to the
asymmetric Möbius bijection `mobiusX x₀ a_L a_R : [-1, 1] → [x₀ - a_L, x₀ + a_R]` sending `0 ↦ x₀`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. Auxiliary Antiderivative for Möbius Signed Area -/

/-- `mobiusAreaJ a_L a_R u = ∫₀ᵘ t · mobiusX' a_L a_R t dt`. -/
noncomputable def mobiusAreaJ (a_L a_R u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, t * mobiusX' a_L a_R t

/-- `mobiusAreaP a_L a_R u = (1 / u²) ∫₀ᵘ t · mobiusX' a_L a_R t dt` for `u ≠ 0`, and
`mobiusX' a_L a_R 0 / 2` at `u = 0`. -/
noncomputable def mobiusAreaP (a_L a_R u : ℝ) : ℝ :=
  if u = 0 then mobiusX' a_L a_R 0 / 2 else mobiusAreaJ a_L a_R u / u ^ 2

/-- `mobiusAreaQ a_L a_R u = u · mobiusAreaP a_L a_R u`. -/
noncomputable def mobiusAreaQ (a_L a_R u : ℝ) : ℝ :=
  u * mobiusAreaP a_L a_R u

private lemma continuousOn_mobiusX' {a_L a_R : ℝ} (haL : 0 < a_L) (haR : 0 < a_R) :
    ContinuousOn (mobiusX' a_L a_R) (Set.Icc (-1 : ℝ) 1) := by
  intro u hu
  have hd : (a_L + a_R) + (a_L - a_R) * u ≠ 0 :=
    ne_of_gt (mobiusX_denom_pos haL haR (abs_le.mpr hu))
  have hcont : ContinuousAt (mobiusX' a_L a_R) u := by
    unfold mobiusX'
    exact continuousAt_const.div
      (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2))
      (pow_ne_zero 2 hd)
  exact hcont.continuousWithinAt

private lemma intervalIntegrable_t_mobiusX' {a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R)
    (hu : |u| ≤ 1) :
    IntervalIntegrable (fun t ↦ t * mobiusX' a_L a_R t) MeasureTheory.volume 0 u := by
  apply ContinuousOn.intervalIntegrable
  have hsub : Set.uIcc 0 u ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    have hu' := abs_le.mp hu
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  exact (continuousOn_id.mul (continuousOn_mobiusX' haL haR)).mono hsub

private lemma mobiusX'_ge_min {a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R) (hu : |u| ≤ 1) :
    (2 * a_L * a_R * (a_L + a_R)) / (2 * (a_L + a_R)) ^ 2 ≤ mobiusX' a_L a_R u := by
  unfold mobiusX'
  have hd_pos : 0 < (a_L + a_R) + (a_L - a_R) * u := mobiusX_denom_pos haL haR hu
  have hd_le : (a_L + a_R) + (a_L - a_R) * u ≤ 2 * (a_L + a_R) := by
    have h1 := (abs_le.mp hu).1
    have h2 := (abs_le.mp hu).2
    nlinarith
  have hsq : ((a_L + a_R) + (a_L - a_R) * u) ^ 2 ≤ (2 * (a_L + a_R)) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq

private lemma mobiusAreaP_ge {a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R) (hu : |u| ≤ 1) :
    (a_L * a_R) / (4 * (a_L + a_R)) ≤ mobiusAreaP a_L a_R u := by
  set m₀ : ℝ := (2 * a_L * a_R * (a_L + a_R)) / (2 * (a_L + a_R)) ^ 2
  have hm₀_eq : m₀ / 2 = (a_L * a_R) / (4 * (a_L + a_R)) := by
    dsimp only [m₀]
    have hne : a_L + a_R ≠ 0 := ne_of_gt (by linarith)
    field_simp [hne]; ring
  rw [← hm₀_eq]
  unfold mobiusAreaP
  by_cases hu0 : u = 0
  · rw [if_pos hu0]
    have hge := mobiusX'_ge_min haL haR (by simp : |(0 : ℝ)| ≤ 1)
    linarith
  · rw [if_neg hu0, le_div_iff₀ (sq_pos_of_ne_zero hu0)]
    unfold mobiusAreaJ
    rcases lt_or_gt_of_ne hu0 with hlt | hgt
    · -- `u < 0`: `∫₀ᵘ t M'(t) dt = ∫ᵤ⁰ (-t) M'(t) dt ≥ ∫ᵤ⁰ (-t) m₀ dt = m₀ u² / 2`.
      rw [intervalIntegral.integral_symm]
      have hint1 : IntervalIntegrable (fun t ↦ m₀ * (-t)) MeasureTheory.volume u 0 :=
        (continuous_const.mul continuous_id.neg).intervalIntegrable u 0
      have hint2 : IntervalIntegrable (fun t ↦ -(t * mobiusX' a_L a_R t)) MeasureTheory.volume u 0 :=
        (intervalIntegrable_t_mobiusX' haL haR hu).symm.neg
      have hmono := intervalIntegral.integral_mono_on (le_of_lt hlt) hint1 hint2 fun t ht ↦ by
        have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [(abs_le.mp hu).1, ht.1], by linarith [ht.2]⟩
        have hge := mobiusX'_ge_min haL haR ht_abs
        dsimp only
        nlinarith [ht.2]
      have heval : ∫ t in u..(0 : ℝ), m₀ * (-t) = m₀ / 2 * u ^ 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t ↦ -(m₀ / 2) * t ^ 2) (f' := fun t ↦ m₀ * (-t))
          (fun t _ ↦ by
            have h1 := ((hasDerivAt_id t).pow 2).const_mul (-(m₀ / 2))
            convert h1 using 1; ring)
          hint1
        rw [hftc]; ring
      rw [heval, intervalIntegral.integral_neg] at hmono
      linarith
    · -- `0 < u`: `∫₀ᵘ t M'(t) dt ≥ ∫₀ᵘ t m₀ dt = m₀ u² / 2`.
      have hint1 : IntervalIntegrable (fun t ↦ m₀ * t) MeasureTheory.volume 0 u :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 u
      have hint2 : IntervalIntegrable (fun t ↦ t * mobiusX' a_L a_R t) MeasureTheory.volume 0 u :=
        intervalIntegrable_t_mobiusX' haL haR hu
      have hmono := intervalIntegral.integral_mono_on (le_of_lt hgt) hint1 hint2 fun t ht ↦ by
        have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [(abs_le.mp hu).2, ht.2]⟩
        have hge := mobiusX'_ge_min haL haR ht_abs
        dsimp only
        nlinarith [ht.1]
      have heval : ∫ t in (0 : ℝ)..u, m₀ * t = m₀ / 2 * u ^ 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t ↦ (m₀ / 2) * t ^ 2) (f' := fun t ↦ m₀ * t)
          (fun t _ ↦ by
            have h1 := ((hasDerivAt_id t).pow 2).const_mul (m₀ / 2)
            convert h1 using 1; ring)
          hint1
        rw [hftc]; ring
      rw [heval] at hmono
      linarith

private lemma hasDerivAt_mobiusAreaJ {a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R)
    (hu : |u| < 1) :
    HasDerivAt (mobiusAreaJ a_L a_R) (u * mobiusX' a_L a_R u) u := by
  have hd : (a_L + a_R) + (a_L - a_R) * u ≠ 0 :=
    ne_of_gt (mobiusX_denom_pos haL haR (le_of_lt hu))
  have hcontAt : ContinuousAt (fun t ↦ t * mobiusX' a_L a_R t) u := by
    refine continuousAt_id.mul ?_
    unfold mobiusX'
    exact continuousAt_const.div
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
      (pow_ne_zero 2 hd)
  have hfilt : MeasureTheory.StronglyMeasurableAtFilter
      (fun t ↦ t * mobiusX' a_L a_R t) (nhds u) MeasureTheory.volume := by
    have hopen : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
    have hmem : u ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hu
    have hcontOn : ContinuousOn (fun t ↦ t * mobiusX' a_L a_R t) (Set.Ioo (-1 : ℝ) 1) :=
      (continuousOn_id.mul (continuousOn_mobiusX' haL haR)).mono Set.Ioo_subset_Icc_self
    exact hcontOn.stronglyMeasurableAtFilter hopen hmem
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_t_mobiusX' haL haR (le_of_lt hu)) hfilt hcontAt

private lemma hasDerivAt_mobiusAreaQ {a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R)
    (hu : |u| < 1) :
    HasDerivAt (mobiusAreaQ a_L a_R) (mobiusX' a_L a_R u - mobiusAreaP a_L a_R u) u := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hQ0 : mobiusAreaQ a_L a_R 0 = 0 := by simp [mobiusAreaQ]
    have hP0 : mobiusAreaP a_L a_R 0 = mobiusX' a_L a_R 0 / 2 := by simp [mobiusAreaP]
    rw [hQ0, hP0]
    have hgoal_eq : mobiusX' a_L a_R 0 - mobiusX' a_L a_R 0 / 2 = mobiusX' a_L a_R 0 / 2 := by ring
    rw [hgoal_eq]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcontAt : ContinuousAt (mobiusX' a_L a_R) 0 := by
      unfold mobiusX'
      exact continuousAt_const.div
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
        (pow_ne_zero 2 (by linarith))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcontAt ε hε
    refine Filter.eventually_iff_exists_mem.mpr
      ⟨Set.Ioo (-min δ (1 / 2)) (min δ (1 / 2)) \ {0},
        (isOpen_Ioo.mem_nhds (by simp [hδ_pos])).diff_singleton_mem_nhdsWithin, ?_⟩
    intro t ht
    have ht_ne : t ≠ 0 := ht.2
    have ht_abs : |t| < min δ (1 / 2) := abs_lt.mpr ht.1
    have ht_lt1 : |t| ≤ 1 := by linarith [min_le_right δ (1 / 2)]
    have hslope : t⁻¹ • (mobiusAreaQ a_L a_R (0 + t) - 0) = mobiusAreaJ a_L a_R t / t ^ 2 := by
      simp only [zero_add, sub_zero, smul_eq_mul, mobiusAreaQ, mobiusAreaP, if_neg ht_ne]
      field_simp [ht_ne]
    rw [hslope, Real.dist_eq]
    have hM0 : ∀ s ∈ Set.uIcc 0 t, |mobiusX' a_L a_R s - mobiusX' a_L a_R 0| < ε := fun s hs ↦ by
      have hs_abs : |s| ≤ |t| := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
      have hdist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hs_abs (lt_of_lt_of_le ht_abs (min_le_left _ _))
      simpa [Real.dist_eq] using hδ hdist
    have hJ_sub : mobiusAreaJ a_L a_R t - (mobiusX' a_L a_R 0 / 2) * t ^ 2 =
        ∫ s in (0 : ℝ)..t, s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0) := by
      unfold mobiusAreaJ
      have hint1 := intervalIntegrable_t_mobiusX' haL haR ht_lt1
      have hint2 : IntervalIntegrable (fun s ↦ s * mobiusX' a_L a_R 0) MeasureTheory.volume 0 t :=
        (continuous_id.mul continuous_const).intervalIntegrable 0 t
      have heval : ∫ s in (0 : ℝ)..t, s * mobiusX' a_L a_R 0 = (mobiusX' a_L a_R 0 / 2) * t ^ 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ (mobiusX' a_L a_R 0 / 2) * s ^ 2) (f' := fun s ↦ s * mobiusX' a_L a_R 0)
          (fun s _ ↦ by
            have h1 := ((hasDerivAt_id s).pow 2).const_mul (mobiusX' a_L a_R 0 / 2)
            convert h1 using 1; ring)
          hint2
        rw [hftc]; ring
      rw [← heval, ← intervalIntegral.integral_sub hint1 hint2]
      congr 1; ext s; ring
    have hdiv_eq : mobiusAreaJ a_L a_R t / t ^ 2 - mobiusX' a_L a_R 0 / 2 =
        (mobiusAreaJ a_L a_R t - (mobiusX' a_L a_R 0 / 2) * t ^ 2) / t ^ 2 := by
      field_simp [ht_ne]
    rw [hdiv_eq, abs_div, abs_of_pos (sq_pos_of_ne_zero ht_ne), div_lt_iff₀ (sq_pos_of_ne_zero ht_ne),
      hJ_sub]
    have hbound : |∫ s in (0 : ℝ)..t, s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0)| ≤
        (ε / 2) * t ^ 2 := by
      rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · rw [intervalIntegral.integral_symm, abs_neg]
        have hint : IntervalIntegrable (fun s ↦ s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0))
            MeasureTheory.volume t 0 :=
          ((intervalIntegrable_t_mobiusX' haL haR ht_lt1).sub
            ((continuous_id.mul continuous_const).intervalIntegrable 0 t)).symm.congr
            (fun s _ ↦ by ring)
        have hle1 : |∫ s in t..(0 : ℝ), s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0)| ≤
            ∫ s in t..(0 : ℝ), |s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0)| :=
          intervalIntegral.abs_integral_le_integral_abs (le_of_lt hlt)
        have hint_r : IntervalIntegrable (fun s ↦ ε * (-s)) MeasureTheory.volume t 0 :=
          (continuous_const.mul continuous_id.neg).intervalIntegrable t 0
        have hle2 : ∫ s in t..(0 : ℝ), |s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0)| ≤
            ∫ s in t..(0 : ℝ), ε * (-s) := by
          apply intervalIntegral.integral_mono_on (le_of_lt hlt) hint.abs hint_r
          intro s hs
          rw [abs_mul, abs_of_nonpos hs.2]
          have hlt' := hM0 s (Set.mem_uIcc.mpr (Or.inr hs))
          nlinarith [hs.2]
        have heval : ∫ s in t..(0 : ℝ), ε * (-s) = (ε / 2) * t ^ 2 := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s ↦ -(ε / 2) * s ^ 2) (f' := fun s ↦ ε * (-s))
            (fun s _ ↦ by
              have h1 := ((hasDerivAt_id s).pow 2).const_mul (-(ε / 2))
              convert h1 using 1; ring)
            hint_r
          rw [hftc]; ring
        linarith
      · have hint : IntervalIntegrable (fun s ↦ s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0))
            MeasureTheory.volume 0 t :=
          ((intervalIntegrable_t_mobiusX' haL haR ht_lt1).sub
            ((continuous_id.mul continuous_const).intervalIntegrable 0 t)).congr
            (fun s _ ↦ by ring)
        have hle1 : |∫ s in (0 : ℝ)..t, s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0)| ≤
            ∫ s in (0 : ℝ)..t, |s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0)| :=
          intervalIntegral.abs_integral_le_integral_abs (le_of_lt hgt)
        have hint_r : IntervalIntegrable (fun s ↦ ε * s) MeasureTheory.volume 0 t :=
          (continuous_const.mul continuous_id).intervalIntegrable 0 t
        have hle2 : ∫ s in (0 : ℝ)..t, |s * (mobiusX' a_L a_R s - mobiusX' a_L a_R 0)| ≤
            ∫ s in (0 : ℝ)..t, ε * s := by
          apply intervalIntegral.integral_mono_on (le_of_lt hgt) hint.abs hint_r
          intro s hs
          rw [abs_mul, abs_of_nonneg hs.1]
          have hlt' := hM0 s (Set.mem_uIcc.mpr (Or.inl hs))
          nlinarith [hs.1]
        have heval : ∫ s in (0 : ℝ)..t, ε * s = (ε / 2) * t ^ 2 := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s ↦ (ε / 2) * s ^ 2) (f' := fun s ↦ ε * s)
            (fun s _ ↦ by
              have h1 := ((hasDerivAt_id s).pow 2).const_mul (ε / 2)
              convert h1 using 1; ring)
            hint_r
          rw [hftc]; ring
        linarith
    have hsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
    nlinarith
  · -- `u ≠ 0`: `Q(t) = J(t) / t` on a neighborhood of `u`.
    have hev : mobiusAreaQ a_L a_R =ᶠ[nhds u] fun t ↦ mobiusAreaJ a_L a_R t / t := by
      filter_upwards [isOpen_ne.mem_nhds hu0] with t ht
      simp only [mobiusAreaQ, mobiusAreaP, if_neg ht]
      field_simp [ht]
    have hJ := hasDerivAt_mobiusAreaJ haL haR hu
    have hdiv := hJ.div (hasDerivAt_id u) hu0
    have hderiv : HasDerivAt (mobiusAreaQ a_L a_R)
        ((u * mobiusX' a_L a_R u * u - mobiusAreaJ a_L a_R u * 1) / u ^ 2) u :=
      hdiv.congr_of_eventuallyEq hev
    convert hderiv using 1
    simp only [mobiusAreaP, if_neg hu0]
    field_simp [hu0]

/-! ## 2. Möbius-Reparametrized Star-Shaped Annulus Lemma -/

/-- **Möbius-Reparametrized Star-Shaped Annulus Lemma**:
Generalizes `smoothOval_of_starShaped_annulus` to asymmetric horizontal radii `a_L, a_R > 0`
centered at `x₀` via `mobiusX x₀ a_L a_R (r · cos θ)` for `0 < r_min < R < 1`. -/
theorem smoothOval_of_mobius_annulus (f : MvPolynomial (Fin 2) ℝ)
    (h h' : ℝ → ℝ) (hh_deriv : ∀ x, HasDerivAt h (h' x) x) (hh'_cont : Continuous h')
    (x₀ a_L a_R a_y r_min R c : ℝ) (haL : 0 < a_L) (haR : 0 < a_R) (hay : 0 < a_y)
    (hr_min : 0 < r_min) (hR : r_min < R) (hR1 : R < 1) (hc : 0 < c)
    (hneg : ∀ θ : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) r_min,
      MvPolynomial.eval ![mobiusX x₀ a_L a_R (r * Real.cos θ),
        h (mobiusX x₀ a_L a_R (r * Real.cos θ)) + r * a_y * Real.sin θ] f < 0)
    (hpos : ∀ θ : ℝ,
      0 < MvPolynomial.eval ![mobiusX x₀ a_L a_R (R * Real.cos θ),
        h (mobiusX x₀ a_L a_R (R * Real.cos θ)) + R * a_y * Real.sin θ] f)
    (hderiv_ge : ∀ θ : ℝ, ∀ r ∈ Set.Icc r_min R,
      c ≤ MvPolynomial.eval ![mobiusX x₀ a_L a_R (r * Real.cos θ),
            h (mobiusX x₀ a_L a_R (r * Real.cos θ)) + r * a_y * Real.sin θ] (pderiv 0 f) *
            (mobiusX' a_L a_R (r * Real.cos θ) * Real.cos θ) +
          MvPolynomial.eval ![mobiusX x₀ a_L a_R (r * Real.cos θ),
            h (mobiusX x₀ a_L a_R (r * Real.cos θ)) + r * a_y * Real.sin θ] (pderiv 1 f) *
            (h' (mobiusX x₀ a_L a_R (r * Real.cos θ)) *
              (mobiusX' a_L a_R (r * Real.cos θ) * Real.cos θ) + a_y * Real.sin θ)) :
    ∃ O : SmoothOval f,
      O.T = 2 * Real.pi ∧
      ∀ θ : ℝ, ∃ r ∈ Set.Ioo r_min R,
        O.γ θ = (mobiusX x₀ a_L a_R (r * Real.cos θ),
          h (mobiusX x₀ a_L a_R (r * Real.cos θ)) + r * a_y * Real.sin θ) := by
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ (hh_deriv x).continuousAt
  have hR_pos : 0 < R := lt_trans hr_min hR
  let Ψ : ℝ → ℝ → ℝ × ℝ := fun θ r ↦
    (mobiusX x₀ a_L a_R (r * Real.cos θ),
      h (mobiusX x₀ a_L a_R (r * Real.cos θ)) + r * a_y * Real.sin θ)
  let φ : ℝ → ℝ → ℝ := fun θ r ↦ MvPolynomial.eval ![(Ψ θ r).1, (Ψ θ r).2] f
  let φ_r : ℝ → ℝ → ℝ := fun θ r ↦
    MvPolynomial.eval ![(Ψ θ r).1, (Ψ θ r).2] (pderiv 0 f) *
      (mobiusX' a_L a_R (r * Real.cos θ) * Real.cos θ) +
    MvPolynomial.eval ![(Ψ θ r).1, (Ψ θ r).2] (pderiv 1 f) *
      (h' (Ψ θ r).1 * (mobiusX' a_L a_R (r * Real.cos θ) * Real.cos θ) + a_y * Real.sin θ)
  let φ_θ : ℝ → ℝ → ℝ := fun θ r ↦
    MvPolynomial.eval ![(Ψ θ r).1, (Ψ θ r).2] (pderiv 0 f) *
      (mobiusX' a_L a_R (r * Real.cos θ) * (-r * Real.sin θ)) +
    MvPolynomial.eval ![(Ψ θ r).1, (Ψ θ r).2] (pderiv 1 f) *
      (h' (Ψ θ r).1 * (mobiusX' a_L a_R (r * Real.cos θ) * (-r * Real.sin θ)) +
        r * a_y * Real.cos θ)
  have hu_le : ∀ θ r, r ∈ Set.Icc (0 : ℝ) R → |r * Real.cos θ| ≤ R := fun θ r hr ↦ by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact le_trans (mul_le_of_le_one_right hr.1 (Real.abs_cos_le_one θ)) hr.2
  have hu_lt1 : ∀ θ r, r ∈ Set.Icc (0 : ℝ) R → |r * Real.cos θ| < 1 := fun θ r hr ↦
    lt_of_le_of_lt (hu_le θ r hr) hR1
  have hφ_dr : ∀ θ, ∀ r ∈ Set.Icc (0 : ℝ) R, HasDerivAt (fun u ↦ φ θ u) (φ_r θ r) r := by
    intro θ r hr
    have hu : HasDerivAt (fun u ↦ u * Real.cos θ) (Real.cos θ) r := by
      simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
    have hx : HasDerivAt (fun u ↦ mobiusX x₀ a_L a_R (u * Real.cos θ))
        (mobiusX' a_L a_R (r * Real.cos θ) * Real.cos θ) r :=
      (mobiusX_deriv haL haR (le_of_lt (hu_lt1 θ r hr))).comp r hu
    have hy : HasDerivAt (fun u ↦ h (mobiusX x₀ a_L a_R (u * Real.cos θ)) + u * a_y * Real.sin θ)
        (h' (Ψ θ r).1 * (mobiusX' a_L a_R (r * Real.cos θ) * Real.cos θ) + a_y * Real.sin θ) r := by
      have h1 := ((hh_deriv (Ψ θ r).1).comp r hx).add
        (((hasDerivAt_id r).mul_const a_y).mul_const (Real.sin θ))
      convert h1 using 1; ring
    exact hasDerivAt_eval_mv2 f hx hy
  have hφ_dθ : ∀ θ, ∀ r ∈ Set.Icc (0 : ℝ) R, HasDerivAt (fun u ↦ φ u r) (φ_θ θ r) θ := by
    intro θ r hr
    have hu : HasDerivAt (fun u ↦ r * Real.cos u) (-r * Real.sin θ) θ := by
      have h1 := (Real.hasDerivAt_cos θ).const_mul r
      convert h1 using 1; ring
    have hx : HasDerivAt (fun u ↦ mobiusX x₀ a_L a_R (r * Real.cos u))
        (mobiusX' a_L a_R (r * Real.cos θ) * (-r * Real.sin θ)) θ :=
      (mobiusX_deriv haL haR (le_of_lt (hu_lt1 θ r hr))).comp θ hu
    have hy : HasDerivAt (fun u ↦ h (mobiusX x₀ a_L a_R (r * Real.cos u)) + r * a_y * Real.sin u)
        (h' (Ψ θ r).1 * (mobiusX' a_L a_R (r * Real.cos θ) * (-r * Real.sin θ)) +
          r * a_y * Real.cos θ) θ := by
      have h1 := ((hh_deriv (Ψ θ r).1).comp θ hx).add
        ((Real.hasDerivAt_sin θ).const_mul (r * a_y))
      convert h1 using 1; ring
    exact hasDerivAt_eval_mv2 f hx hy
  have hΨ_contAt : ∀ θ r, |r| < 1 → ContinuousAt (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (θ, r) := by
    intro θ r hr
    have hu1 : |r * Real.cos θ| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)) hr
    have hmob : ContinuousAt (mobiusX x₀ a_L a_R) (r * Real.cos θ) :=
      (mobiusX_deriv haL haR (le_of_lt hu1)).continuousAt
    have hprod : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 * Real.cos p.1) (θ, r) :=
      continuousAt_snd.mul (Real.continuous_cos.continuousAt.comp continuousAt_fst)
    have hx : ContinuousAt (fun p : ℝ × ℝ ↦ mobiusX x₀ a_L a_R (p.2 * Real.cos p.1)) (θ, r) :=
      hmob.comp hprod
    have hy : ContinuousAt (fun p : ℝ × ℝ ↦
        h (mobiusX x₀ a_L a_R (p.2 * Real.cos p.1)) + p.2 * a_y * Real.sin p.1) (θ, r) :=
      (hh_cont.continuousAt.comp hx).add
        ((continuousAt_snd.mul continuousAt_const).mul
          (Real.continuous_sin.continuousAt.comp continuousAt_fst))
    exact hx.prodMk hy
  have hmob'_contAt : ∀ θ r, |r| < 1 →
      ContinuousAt (fun p : ℝ × ℝ ↦ mobiusX' a_L a_R (p.2 * Real.cos p.1)) (θ, r) := by
    intro θ r hr
    have hu1 : |r * Real.cos θ| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)) hr
    have hd : (a_L + a_R) + (a_L - a_R) * (r * Real.cos θ) ≠ 0 :=
      ne_of_gt (mobiusX_denom_pos haL haR (le_of_lt hu1))
    have hprod : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 * Real.cos p.1) (θ, r) :=
      continuousAt_snd.mul (Real.continuous_cos.continuousAt.comp continuousAt_fst)
    have h1 : ContinuousAt (mobiusX' a_L a_R) (r * Real.cos θ) := by
      unfold mobiusX'
      exact continuousAt_const.div
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
        (pow_ne_zero 2 hd)
    exact h1.comp hprod
  have hφ_r_contAt : ∀ θ r, |r| < 1 → ContinuousAt (fun p : ℝ × ℝ ↦ φ_r p.1 p.2) (θ, r) := by
    intro θ r hr
    have hΨ := hΨ_contAt θ r hr
    have hm' := hmob'_contAt θ r hr
    have hcos : ContinuousAt (fun p : ℝ × ℝ ↦ Real.cos p.1) (θ, r) :=
      Real.continuous_cos.continuousAt.comp continuousAt_fst
    have hsin : ContinuousAt (fun p : ℝ × ℝ ↦ Real.sin p.1) (θ, r) :=
      Real.continuous_sin.continuousAt.comp continuousAt_fst
    exact (((continuous_eval_mv2 (pderiv 0 f)).continuousAt.comp hΨ).mul (hm'.mul hcos)).add
      (((continuous_eval_mv2 (pderiv 1 f)).continuousAt.comp hΨ).mul
        (((hh'_cont.continuousAt.comp (continuousAt_fst.comp hΨ)).mul (hm'.mul hcos)).add
          (continuousAt_const.mul hsin)))
  have hφ_θ_contAt : ∀ θ r, |r| < 1 → ContinuousAt (fun p : ℝ × ℝ ↦ φ_θ p.1 p.2) (θ, r) := by
    intro θ r hr
    have hΨ := hΨ_contAt θ r hr
    have hm' := hmob'_contAt θ r hr
    have hcos : ContinuousAt (fun p : ℝ × ℝ ↦ Real.cos p.1) (θ, r) :=
      Real.continuous_cos.continuousAt.comp continuousAt_fst
    have hsin : ContinuousAt (fun p : ℝ × ℝ ↦ Real.sin p.1) (θ, r) :=
      Real.continuous_sin.continuousAt.comp continuousAt_fst
    have hneg_rsin : ContinuousAt (fun p : ℝ × ℝ ↦ -p.2 * Real.sin p.1) (θ, r) :=
      continuousAt_snd.neg.mul hsin
    exact (((continuous_eval_mv2 (pderiv 0 f)).continuousAt.comp hΨ).mul (hm'.mul hneg_rsin)).add
      (((continuous_eval_mv2 (pderiv 1 f)).continuousAt.comp hΨ).mul
        (((hh'_cont.continuousAt.comp (continuousAt_fst.comp hΨ)).mul (hm'.mul hneg_rsin)).add
          ((continuousAt_snd.mul continuousAt_const).mul hcos)))
  -- MVT lower bound on `[r_min, R]`.
  have hmvt : ∀ θ, ∀ r₁ ∈ Set.Icc r_min R, ∀ r₂ ∈ Set.Icc r_min R,
      c * |r₁ - r₂| ≤ |φ θ r₁ - φ θ r₂| := by
    intro θ r₁ hr₁ r₂ hr₂
    have hcont : ContinuousOn (fun u ↦ φ θ u) (Set.Icc r_min R) :=
      fun u hu ↦ (hφ_dr θ u ⟨le_trans (le_of_lt hr_min) hu.1, hu.2⟩).continuousAt.continuousWithinAt
    by_cases heq : r₁ = r₂
    · simp [heq]
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hsub : Set.Icc r₁ r₂ ⊆ Set.Icc r_min R :=
          fun u hu ↦ ⟨le_trans hr₁.1 hu.1, le_trans hu.2 hr₂.2⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ φ θ u) (fun u ↦ φ_r θ u)
          hlt (hcont.mono hsub) (fun u hu ↦
            hφ_dr θ u ⟨le_trans (le_of_lt hr_min) (hsub (Set.Ioo_subset_Icc_self hu)).1,
              (hsub (Set.Ioo_subset_Icc_self hu)).2⟩)
        have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hξ_eq
        have hge := hderiv_ge θ ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have habs : |φ θ r₁ - φ θ r₂| = |φ_r θ ξ| * |r₁ - r₂| := by
          rw [abs_sub_comm (φ θ r₁), abs_sub_comm r₁, ← abs_mul, hmul]
        rw [habs]; exact mul_le_mul_of_nonneg_right (le_trans hge (le_abs_self _)) (abs_nonneg _)
      · have hsub : Set.Icc r₂ r₁ ⊆ Set.Icc r_min R :=
          fun u hu ↦ ⟨le_trans hr₂.1 hu.1, le_trans hu.2 hr₁.2⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ φ θ u) (fun u ↦ φ_r θ u)
          hgt (hcont.mono hsub) (fun u hu ↦
            hφ_dr θ u ⟨le_trans (le_of_lt hr_min) (hsub (Set.Ioo_subset_Icc_self hu)).1,
              (hsub (Set.Ioo_subset_Icc_self hu)).2⟩)
        have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp hξ_eq
        have hge := hderiv_ge θ ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have habs : |φ θ r₁ - φ θ r₂| = |φ_r θ ξ| * |r₁ - r₂| := by
          rw [← abs_mul, hmul]
        rw [habs]; exact mul_le_mul_of_nonneg_right (le_trans hge (le_abs_self _)) (abs_nonneg _)
  -- Existence and uniqueness of `r_fn θ ∈ (r_min, R)` with `φ θ (r_fn θ) = 0`.
  have hex_r : ∀ θ : ℝ, ∃ r ∈ Set.Ioo r_min R, φ θ r = 0 := by
    intro θ
    have hcont : ContinuousOn (fun u ↦ φ θ u) (Set.Icc r_min R) :=
      fun u hu ↦ (hφ_dr θ u ⟨le_trans (le_of_lt hr_min) hu.1, hu.2⟩).continuousAt.continuousWithinAt
    have h1 : φ θ r_min < 0 := hneg θ r_min ⟨le_of_lt hr_min, le_rfl⟩
    have h2 : 0 < φ θ R := hpos θ
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc (le_of_lt hR) hcont ⟨le_of_lt h1, le_of_lt h2⟩
    have hr_ne1 : r ≠ r_min := fun h ↦ by rw [h] at hr0; linarith
    have hr_ne2 : r ≠ R := fun h ↦ by rw [h] at hr0; linarith
    exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 hr_ne1.symm, lt_of_le_of_ne hr_mem.2 hr_ne2⟩, hr0⟩
  choose r_fn hr_mem hr_zero using hex_r
  have hr_abs_lt1 : ∀ θ, |r_fn θ| < 1 := fun θ ↦ by
    rw [abs_of_pos (lt_trans hr_min (hr_mem θ).1)]
    exact lt_trans (hr_mem θ).2 hR1
  have hr_uniq : ∀ θ, ∀ r₁ ∈ Set.Icc r_min R, ∀ r₂ ∈ Set.Icc r_min R,
      φ θ r₁ = 0 → φ θ r₂ = 0 → r₁ = r₂ := by
    intro θ r₁ hr₁ r₂ hr₂ h1 h2
    have hle := hmvt θ r₁ hr₁ r₂ hr₂
    rw [h1, h2, sub_self, abs_zero] at hle
    have habs0 : |r₁ - r₂| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
    linarith [abs_eq_zero.mp habs0]
  have hr_per : ∀ θ, r_fn (θ + 2 * Real.pi) = r_fn θ := fun θ ↦ by
    refine hr_uniq θ (r_fn (θ + 2 * Real.pi)) (Set.Ioo_subset_Icc_self (hr_mem _))
      (r_fn θ) (Set.Ioo_subset_Icc_self (hr_mem _)) ?_ (hr_zero θ)
    have h1 : φ (θ + 2 * Real.pi) (r_fn (θ + 2 * Real.pi)) = φ θ (r_fn (θ + 2 * Real.pi)) := by
      simp [φ, Ψ, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [← h1]; exact hr_zero (θ + 2 * Real.pi)
  have hr_cont : Continuous r_fn := by
    rw [Metric.continuous_iff]
    intro θ₀ η hη
    have hφt : ContinuousAt (fun θ ↦ φ θ (r_fn θ₀)) θ₀ :=
      (continuous_eval_mv2 f).continuousAt.comp
        ((hΨ_contAt θ₀ (r_fn θ₀) (hr_abs_lt1 θ₀)).comp (continuousAt_id.prodMk continuousAt_const))
    obtain ⟨δ_c, hδ_c, hFc⟩ := Metric.continuousAt_iff.mp hφt (c * η) (by positivity)
    refine ⟨δ_c, hδ_c, fun θ hθ ↦ ?_⟩
    have h1 : |φ θ (r_fn θ₀)| < c * η := by
      have h2 := hFc hθ; rw [Real.dist_eq, hr_zero θ₀, sub_zero] at h2; exact h2
    have h2 := hmvt θ (r_fn θ) (Set.Ioo_subset_Icc_self (hr_mem θ))
      (r_fn θ₀) (Set.Ioo_subset_Icc_self (hr_mem θ₀))
    rw [hr_zero θ, zero_sub, abs_neg] at h2
    rw [Real.dist_eq]; nlinarith
  let r'_fn : ℝ → ℝ := fun θ ↦ -(φ_θ θ (r_fn θ)) / φ_r θ (r_fn θ)
  have hφ_r_ne : ∀ θ, φ_r θ (r_fn θ) ≠ 0 := fun θ ↦
    ne_of_gt (lt_of_lt_of_le hc (hderiv_ge θ (r_fn θ) (Set.Ioo_subset_Icc_self (hr_mem θ))))
  have hr_deriv : ∀ θ, HasDerivAt r_fn (r'_fn θ) θ := fun θ ↦ by
    have hmem_open : Set.Ioo (0 : ℝ) R ∈ nhds (r_fn θ) :=
      isOpen_Ioo.mem_nhds ⟨lt_trans hr_min (hr_mem θ).1, (hr_mem θ).2⟩
    have hEv_dr : ∀ᶠ p : ℝ × ℝ in nhds (θ, r_fn θ),
        HasDerivAt (fun u ↦ φ p.1 u) (φ_r p.1 p.2) p.2 := by
      have hopen : IsOpen (Set.univ ×ˢ Set.Ioo (0 : ℝ) R) := isOpen_univ.prod isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨Set.mem_univ θ, lt_trans hr_min (hr_mem θ).1, (hr_mem θ).2⟩]
        with p hp
      exact hφ_dr p.1 p.2 ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩
    exact hasDerivAt_implicit_1d
      (fun p ↦ φ p.1 p.2) (fun p ↦ φ_θ p.1 p.2) (fun p ↦ φ_r p.1 p.2) r_fn θ
      (Filter.Eventually.of_forall hr_zero)
      (hφ_dθ θ (r_fn θ) ⟨le_of_lt (lt_trans hr_min (hr_mem θ).1), le_of_lt (hr_mem θ).2⟩)
      hEv_dr (hφ_r_contAt θ (r_fn θ) (hr_abs_lt1 θ)) (hφ_r_ne θ) hr_cont.continuousAt
  have hr'_cont : Continuous r'_fn := by
    refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
    have hp : ContinuousAt (fun t ↦ (t, r_fn t)) θ := continuousAt_id.prodMk hr_cont.continuousAt
    exact (((hφ_θ_contAt θ (r_fn θ) (hr_abs_lt1 θ)).comp hp).neg).div
      ((hφ_r_contAt θ (r_fn θ) (hr_abs_lt1 θ)).comp hp) (hφ_r_ne θ)
  let u_fn : ℝ → ℝ := fun θ ↦ r_fn θ * Real.cos θ
  let u'_fn : ℝ → ℝ := fun θ ↦ r'_fn θ * Real.cos θ - r_fn θ * Real.sin θ
  let v_fn : ℝ → ℝ := fun θ ↦ r_fn θ * Real.sin θ
  let v'_fn : ℝ → ℝ := fun θ ↦ r'_fn θ * Real.sin θ + r_fn θ * Real.cos θ
  let x_fn : ℝ → ℝ := fun θ ↦ mobiusX x₀ a_L a_R (u_fn θ)
  let x'_fn : ℝ → ℝ := fun θ ↦ mobiusX' a_L a_R (u_fn θ) * u'_fn θ
  let y'_fn : ℝ → ℝ := fun θ ↦ h' (x_fn θ) * x'_fn θ + a_y * v'_fn θ
  let γ : ℝ → ℝ × ℝ := fun θ ↦ Ψ θ (r_fn θ)
  let γ' : ℝ → ℝ × ℝ := fun θ ↦ (x'_fn θ, y'_fn θ)
  have hu_abs_lt1 : ∀ θ, |u_fn θ| < 1 := fun θ ↦
    hu_lt1 θ (r_fn θ) ⟨le_of_lt (lt_trans hr_min (hr_mem θ).1), le_of_lt (hr_mem θ).2⟩
  have hu_deriv : ∀ θ, HasDerivAt u_fn (u'_fn θ) θ := fun θ ↦ by
    have h1 := (hr_deriv θ).mul (Real.hasDerivAt_cos θ)
    convert h1 using 1; dsimp only [u'_fn]; ring
  have hv_deriv : ∀ θ, HasDerivAt v_fn (v'_fn θ) θ := fun θ ↦ by
    have h1 := (hr_deriv θ).mul (Real.hasDerivAt_sin θ)
    convert h1 using 1; dsimp only [v'_fn]; ring
  have hx_deriv : ∀ θ, HasDerivAt x_fn (x'_fn θ) θ := fun θ ↦
    (mobiusX_deriv haL haR (le_of_lt (hu_abs_lt1 θ))).comp θ (hu_deriv θ)
  have hγ_deriv : ∀ θ, HasDerivAt γ (γ' θ) θ := fun θ ↦ by
    have hy : HasDerivAt (fun t ↦ h (x_fn t) + r_fn t * a_y * Real.sin t) (y'_fn θ) θ := by
      have h1 := ((hh_deriv (x_fn θ)).comp θ (hx_deriv θ)).add ((hv_deriv θ).const_mul a_y)
      have heq : (fun t ↦ h (x_fn t) + r_fn t * a_y * Real.sin t) =
          fun t ↦ h (x_fn t) + a_y * v_fn t := by ext t; dsimp only [v_fn]; ring
      rw [heq]; exact h1
    exact (hx_deriv θ).prodMk hy
  have hx_cont : Continuous x_fn := continuous_iff_continuousAt.mpr fun θ ↦ (hx_deriv θ).continuousAt
  have hx'_cont : Continuous x'_fn := by
    refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
    have hp : ContinuousAt (fun t ↦ (t, r_fn t)) θ := continuousAt_id.prodMk hr_cont.continuousAt
    have hm' : ContinuousAt (fun t ↦ mobiusX' a_L a_R (u_fn t)) θ :=
      (hmob'_contAt θ (r_fn θ) (hr_abs_lt1 θ)).comp hp
    have hu' : ContinuousAt u'_fn θ :=
      (hr'_cont.continuousAt.mul Real.continuous_cos.continuousAt).sub
        (hr_cont.continuousAt.mul Real.continuous_sin.continuousAt)
    exact hm'.mul hu'
  have hv'_cont : Continuous v'_fn :=
    (hr'_cont.mul Real.continuous_sin).add (hr_cont.mul Real.continuous_cos)
  have hγ'_cont : Continuous γ' :=
    hx'_cont.prodMk (((hh'_cont.comp hx_cont).mul hx'_cont).add (continuous_const.mul hv'_cont))
  have hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ := fun θ ↦ by
    simp [γ, Ψ, hr_per, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hγ'_ne : ∀ θ, γ' θ ≠ 0 := fun θ h0 ↦ by
    have h1 : x'_fn θ = 0 := congr_arg Prod.fst h0
    have h2 : y'_fn θ = 0 := congr_arg Prod.snd h0
    have hm'_pos : 0 < mobiusX' a_L a_R (u_fn θ) :=
      mobiusX'_pos haL haR (le_of_lt (hu_abs_lt1 θ))
    have hu0 : u'_fn θ = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hm'_pos)
    have hv0 : v'_fn θ = 0 := by
      dsimp only [y'_fn] at h2; rw [h1, mul_zero, zero_add] at h2
      exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hay)
    have hr0 : r_fn θ = 0 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      dsimp only [u'_fn, v'_fn] at hu0 hv0
      nlinarith [hu0, hv0, hcs]
    linarith [(hr_mem θ).1]
  have hγ_inj : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hx_eq : mobiusX x₀ a_L a_R (u_fn θ₁) = mobiusX x₀ a_L a_R (u_fn θ₂) :=
      congr_arg Prod.fst heq
    have hu_eq : u_fn θ₁ = u_fn θ₂ := by
      have h1 := congr_arg (mobiusXInv x₀ a_L a_R) hx_eq
      rwa [mobiusXInv_mobiusX haL haR (le_of_lt (hu_abs_lt1 θ₁)),
        mobiusXInv_mobiusX haL haR (le_of_lt (hu_abs_lt1 θ₂))] at h1
    have hy_eq : h (x_fn θ₁) + r_fn θ₁ * a_y * Real.sin θ₁ =
        h (x_fn θ₂) + r_fn θ₂ * a_y * Real.sin θ₂ := congr_arg Prod.snd heq
    have hv_eq : v_fn θ₁ = v_fn θ₂ := by
      rw [show x_fn θ₁ = x_fn θ₂ from hx_eq] at hy_eq
      have : a_y * (v_fn θ₁ - v_fn θ₂) = 0 := by dsimp only [v_fn]; linarith
      linarith [(mul_eq_zero.mp this).resolve_left (ne_of_gt hay)]
    have hr_sq : r_fn θ₁ ^ 2 = r_fn θ₂ ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ₁
      have h2 := Real.cos_sq_add_sin_sq θ₂
      dsimp only [u_fn, v_fn] at hu_eq hv_eq
      nlinarith
    have hr1_pos : 0 < r_fn θ₁ := lt_trans hr_min (hr_mem θ₁).1
    have hr2_pos : 0 < r_fn θ₂ := lt_trans hr_min (hr_mem θ₂).1
    have hr_eq : r_fn θ₁ = r_fn θ₂ := by nlinarith
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      dsimp only [u_fn] at hu_eq; rw [hr_eq] at hu_eq
      exact mul_left_cancel₀ (ne_of_gt hr2_pos) hu_eq
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by
      dsimp only [v_fn] at hv_eq; rw [hr_eq] at hv_eq
      exact mul_left_cancel₀ (ne_of_gt hr2_pos) hv_eq
    have hsub : Real.cos (θ₁ - θ₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin]; exact Real.cos_sq_add_sin_sq θ₂
    rw [Real.cos_eq_one_iff] at hsub
    rcases hsub with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos, hθ₁.1, hθ₂.2]
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [Real.pi_pos, hθ₁.2, hθ₂.1]
    rw [hk0] at hk; simp at hk; linarith
  have hγ_grad : ∀ θ,
      MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 0 f) ≠ 0 ∨
      MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 1 f) ≠ 0 := fun θ ↦ by
    by_contra hboth; push Not at hboth
    have h0 : φ_r θ (r_fn θ) = 0 := by
      dsimp only [φ_r]
      rw [show Ψ θ (r_fn θ) = γ θ from rfl, hboth.1, hboth.2]; ring
    exact hφ_r_ne θ h0
  -- Signed area via `F_ant(θ) = H(x_fn θ) + a_y * v_fn θ * mobiusAreaQ a_L a_R (u_fn θ)`.
  have hγ_area : ∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ).2 * (γ' θ).1 ≠ 0 := by
    let H : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, h t
    have hH_deriv : ∀ u, HasDerivAt H (h u) u := fun u ↦
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 u)
        hh_cont.stronglyMeasurableAtFilter hh_cont.continuousAt
    let F_ant : ℝ → ℝ := fun θ ↦ H (x_fn θ) + a_y * (v_fn θ * mobiusAreaQ a_L a_R (u_fn θ))
    have hF_deriv : ∀ θ, HasDerivAt F_ant
        ((γ θ).2 * (γ' θ).1 + a_y * mobiusAreaP a_L a_R (u_fn θ) * r_fn θ ^ 2) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun t ↦ H (x_fn t)) (h (x_fn θ) * x'_fn θ) θ :=
        (hH_deriv (x_fn θ)).comp θ (hx_deriv θ)
      have hQ : HasDerivAt (fun t ↦ mobiusAreaQ a_L a_R (u_fn t))
          ((mobiusX' a_L a_R (u_fn θ) - mobiusAreaP a_L a_R (u_fn θ)) * u'_fn θ) θ :=
        (hasDerivAt_mobiusAreaQ haL haR (hu_abs_lt1 θ)).comp θ (hu_deriv θ)
      have h2 := ((hv_deriv θ).mul hQ).const_mul a_y
      have hsum := h1.add h2
      convert hsum using 1
      have hcs := Real.cos_sq_add_sin_sq θ
      dsimp only [γ, Ψ, γ', x_fn, x'_fn, u_fn, u'_fn, v_fn, v'_fn, mobiusAreaQ]
      nlinarith [hcs]
    have hint1 : IntervalIntegrable (fun θ ↦ (γ θ).2 * (γ' θ).1)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (((hh_cont.comp hx_cont).add ((hr_cont.mul continuous_const).mul Real.continuous_sin)).mul
        hx'_cont).intervalIntegrable 0 (2 * Real.pi)
    have hP_cont : Continuous (fun θ ↦ a_y * mobiusAreaP a_L a_R (u_fn θ) * r_fn θ ^ 2) := by
      have h1 : Continuous (fun θ ↦ (γ θ).2 * (γ' θ).1 +
          a_y * mobiusAreaP a_L a_R (u_fn θ) * r_fn θ ^ 2) := by
        have hP0 : Continuous (fun θ ↦ mobiusAreaP a_L a_R (u_fn θ)) := by
          refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
          have hu_cont : ContinuousAt u_fn θ := (hu_deriv θ).continuousAt
          by_cases hu0 : u_fn θ = 0
          · have hlim : Filter.Tendsto (mobiusAreaP a_L a_R) (nhds 0)
                (nhds (mobiusAreaP a_L a_R 0)) := by
              have hderiv0 := hasDerivAt_mobiusAreaQ haL haR (by simp : |(0 : ℝ)| < 1)
              rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv0
              have hP0_eq : mobiusX' a_L a_R 0 - mobiusAreaP a_L a_R 0 = mobiusAreaP a_L a_R 0 := by
                simp [mobiusAreaP]; ring
              rw [hP0_eq] at hderiv0
              rw [Metric.tendsto_nhds] at hderiv0 ⊢
              intro ε hε
              obtain ⟨s, hs, hbound⟩ := Filter.eventually_iff_exists_mem.mp (hderiv0 ε hε)
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs
              obtain ⟨t, ht, hsub⟩ := hs
              refine Filter.eventually_iff_exists_mem.mpr ⟨t, ht, fun x hx ↦ ?_⟩
              by_cases hx0 : x = 0
              · subst hx0; simpa using hε
              · have hmem : x ∈ s := hsub ⟨hx, hx0⟩
                have hb := hbound x hmem
                have hslope : x⁻¹ • (mobiusAreaQ a_L a_R (0 + x) - mobiusAreaQ a_L a_R 0) =
                    mobiusAreaP a_L a_R x := by
                  simp only [zero_add, mobiusAreaQ, zero_mul, sub_zero, smul_eq_mul]
                  field_simp [hx0]
                rwa [hslope] at hb
            rw [ContinuousAt, hu0]
            exact hlim.comp (by rwa [← hu0] at hu_cont)
          · have hcontAt : ContinuousAt (mobiusAreaP a_L a_R) (u_fn θ) := by
              have hev : mobiusAreaP a_L a_R =ᶠ[nhds (u_fn θ)]
                  fun t ↦ mobiusAreaJ a_L a_R t / t ^ 2 := by
                filter_upwards [isOpen_ne.mem_nhds hu0] with t ht
                simp [mobiusAreaP, if_neg ht]
              exact ((hasDerivAt_mobiusAreaJ haL haR (hu_abs_lt1 θ)).continuousAt.div
                (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).congr hev.symm
            exact hcontAt.comp hu_cont
        exact (((hh_cont.comp hx_cont).add
          ((hr_cont.mul continuous_const).mul Real.continuous_sin)).mul hx'_cont).add
          ((continuous_const.mul hP0).mul (hr_cont.pow 2))
      have hsub := h1.sub
        (((hh_cont.comp hx_cont).add
          ((hr_cont.mul continuous_const).mul Real.continuous_sin)).mul hx'_cont)
      simpa using hsub
    have hint2 : IntervalIntegrable (fun θ ↦ a_y * mobiusAreaP a_L a_R (u_fn θ) * r_fn θ ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      hP_cont.intervalIntegrable 0 (2 * Real.pi)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hF_deriv θ) (hint1.add hint2)
    have hF_per : F_ant (2 * Real.pi) = F_ant 0 := by
      have hu2 : u_fn (2 * Real.pi) = u_fn 0 := by
        have := hr_per 0; simp only [zero_add] at this
        simp [u_fn, this, Real.cos_two_pi, Real.cos_zero]
      have hx2 : x_fn (2 * Real.pi) = x_fn 0 := by simp [x_fn, hu2]
      simp [F_ant, hx2, v_fn, Real.sin_two_pi, Real.sin_zero]
    rw [hF_per, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
    set p_min : ℝ := (a_L * a_R) / (4 * (a_L + a_R))
    have hp_min_pos : 0 < p_min := by positivity
    have hpos_int : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi),
        a_y * mobiusAreaP a_L a_R (u_fn θ) * r_fn θ ^ 2 := by
      have hle := intervalIntegral.integral_mono_on (le_of_lt Real.two_pi_pos)
        intervalIntegrable_const hint2 (fun θ _ ↦ show a_y * p_min * r_min ^ 2 ≤
          a_y * mobiusAreaP a_L a_R (u_fn θ) * r_fn θ ^ 2 by
            have h1 := (hr_mem θ).1
            have h2 : r_min ^ 2 ≤ r_fn θ ^ 2 := by nlinarith
            have h3 : p_min ≤ mobiusAreaP a_L a_R (u_fn θ) :=
              mobiusAreaP_ge haL haR (le_of_lt (hu_abs_lt1 θ))
            nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt hay)])
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      have hstrict : 0 < 2 * Real.pi * (a_y * p_min * r_min ^ 2) := by
        have := Real.two_pi_pos; positivity
      linarith
    linarith
  -- Isolating open neighborhood `W`.
  let W : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | x₀ - a_L < p.1 ∧ p.1 < x₀ + a_R ∧
      (mobiusXInv x₀ a_L a_R p.1) ^ 2 + ((p.2 - h p.1) / a_y) ^ 2 < R ^ 2}
  have hW_open : IsOpen W := by
    let U₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | x₀ - a_L < p.1 ∧ p.1 < x₀ + a_R}
    have hU₁ : IsOpen U₁ :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    have hcontOn : ContinuousOn
        (fun p : ℝ × ℝ ↦ (mobiusXInv x₀ a_L a_R p.1) ^ 2 + ((p.2 - h p.1) / a_y) ^ 2) U₁ := by
      intro p hp
      have hd : 2 * a_L * a_R - (a_L - a_R) * (p.1 - x₀) ≠ 0 :=
        ne_of_gt (mobiusXInv_denom_pos haL haR ⟨le_of_lt hp.1, le_of_lt hp.2⟩)
      have hinv : ContinuousAt (fun q : ℝ × ℝ ↦ mobiusXInv x₀ a_L a_R q.1) p := by
        unfold mobiusXInv
        exact (continuousAt_const.mul (continuousAt_fst.sub continuousAt_const)).div
          (continuousAt_const.sub (continuousAt_const.mul (continuousAt_fst.sub continuousAt_const)))
          hd
      exact ((hinv.pow 2).add
        (((continuousAt_snd.sub (hh_cont.continuousAt.comp continuousAt_fst)).div_const a_y).pow 2)).continuousWithinAt
    have hpre : W = U₁ ∩ (fun p : ℝ × ℝ ↦
        (mobiusXInv x₀ a_L a_R p.1) ^ 2 + ((p.2 - h p.1) / a_y) ^ 2) ⁻¹' Set.Iio (R ^ 2) := by
      ext p; simp [W, U₁, and_assoc]
    rw [hpre]
    exact hcontOn.isOpen_inter_preimage hU₁ isOpen_Iio
  have hγ_W : Set.range γ ⊆ W := by
    rintro _ ⟨θ, rfl⟩
    have hu1 : |u_fn θ| < 1 := hu_abs_lt1 θ
    have hx_mem : x_fn θ ∈ Set.Ioo (x₀ - a_L) (x₀ + a_R) := by
      have hmono := mobiusX_strictMonoOn (x₀ := x₀) haL haR
      have hu_Icc : u_fn θ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mpr (le_of_lt <$> abs_lt.mp hu1)
      constructor
      · rw [← mobiusX_neg_one haR]
        exact hmono ⟨le_rfl, by norm_num⟩ hu_Icc (abs_lt.mp hu1).1
      · rw [← mobiusX_one haL]
        exact hmono hu_Icc ⟨by norm_num, le_rfl⟩ (abs_lt.mp hu1).2
    refine ⟨hx_mem.1, hx_mem.2, ?_⟩
    have h1 : mobiusXInv x₀ a_L a_R (γ θ).1 = r_fn θ * Real.cos θ :=
      mobiusXInv_mobiusX haL haR (le_of_lt hu1)
    have h2 : ((γ θ).2 - h (γ θ).1) / a_y = r_fn θ * Real.sin θ := by
      dsimp only [γ, Ψ]; field_simp [ne_of_gt hay]; ring
    rw [h1, h2]
    have hcs := Real.cos_sq_add_sin_sq θ
    have h3 : (r_fn θ * Real.cos θ) ^ 2 + (r_fn θ * Real.sin θ) ^ 2 = r_fn θ ^ 2 := by nlinarith
    rw [h3]
    have hlt := (hr_mem θ).2
    have hpos_r : 0 < r_fn θ := lt_trans hr_min (hr_mem θ).1
    nlinarith
  have hW_isol : ∀ p ∈ W, MvPolynomial.eval ![p.1, p.2] f = 0 → p ∈ Set.range γ := by
    intro p hpW hp0
    let u : ℝ := mobiusXInv x₀ a_L a_R p.1
    let v : ℝ := (p.2 - h p.1) / a_y
    let r : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hr_lt_R : r < R := by
      have hsq : r ^ 2 < R ^ 2 := by rw [hr_sq]; exact hpW.2.2
      nlinarith [hR_pos]
    have hx_Icc : p.1 ∈ Set.Icc (x₀ - a_L) (x₀ + a_R) := ⟨le_of_lt hpW.1, le_of_lt hpW.2.1⟩
    by_cases hr_le : r ≤ r_min
    · exfalso
      by_cases hr0 : r = 0
      · have hu0 : u = 0 := by nlinarith [hr_sq, hr0]
        have hv0 : v = 0 := by nlinarith [hr_sq, hr0]
        have hp1 : p.1 = x₀ := by
          have h1 := mobiusX_mobiusXInv haL haR hx_Icc
          rw [show mobiusXInv x₀ a_L a_R p.1 = 0 from hu0, mobiusX_zero] at h1
          exact h1.symm
        have hp2 : p.2 = h x₀ := by
          have : (p.2 - h p.1) / a_y = 0 := hv0
          have := (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hay); linarith [hp1]
        have hlt := hneg 0 0 ⟨le_rfl, le_of_lt hr_min⟩
        simp only [zero_mul, mobiusX_zero, add_zero] at hlt
        rw [hp1, hp2] at hp0; linarith
      · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
        let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
        have hz_ne : z ≠ 0 := by
          intro h0
          have hre := congr_arg Complex.re h0
          have him := congr_arg Complex.im h0
          simp [z] at hre him
          nlinarith [hr_sq]
        have hz_norm : ‖z‖ = r := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp [z, r, sq]
        let θ : ℝ := Complex.arg z
        have hcos : Real.cos θ = u / r := by
          have h1 := Complex.cos_arg hz_ne
          rw [hz_norm] at h1; simpa [θ, z] using h1
        have hsin : Real.sin θ = v / r := by
          have h1 := Complex.sin_arg z
          rw [hz_norm] at h1; simpa [θ, z] using h1
        have hrcos : r * Real.cos θ = u := by rw [hcos]; field_simp [ne_of_gt hr_pos]
        have hp_eq : p = Ψ θ r := by
          apply Prod.ext
          · dsimp only [Ψ]; rw [hrcos]; exact (mobiusX_mobiusXInv haL haR hx_Icc).symm
          · dsimp only [Ψ]; rw [hrcos, mobiusX_mobiusXInv haL haR hx_Icc, hsin]
            dsimp only [v]; field_simp [ne_of_gt hr_pos, ne_of_gt hay]; ring
        have hlt := hneg θ r ⟨hr_nonneg, hr_le⟩
        rw [hp_eq] at hp0; exact absurd hp0 (ne_of_lt hlt)
    · push Not at hr_le
      have hr_pos : 0 < r := lt_trans hr_min hr_le
      let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
      have hz_ne : z ≠ 0 := by
        intro h0
        have hre := congr_arg Complex.re h0
        have him := congr_arg Complex.im h0
        simp [z] at hre him
        nlinarith [hr_sq]
      have hz_norm : ‖z‖ = r := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [z, r, sq]
      let θ : ℝ := Complex.arg z
      have hcos : Real.cos θ = u / r := by
        have h1 := Complex.cos_arg hz_ne
        rw [hz_norm] at h1; simpa [θ, z] using h1
      have hsin : Real.sin θ = v / r := by
        have h1 := Complex.sin_arg z
        rw [hz_norm] at h1; simpa [θ, z] using h1
      have hrcos : r * Real.cos θ = u := by rw [hcos]; field_simp [ne_of_gt hr_pos]
      have hp_eq : p = Ψ θ r := by
        apply Prod.ext
        · dsimp only [Ψ]; rw [hrcos]; exact (mobiusX_mobiusXInv haL haR hx_Icc).symm
        · dsimp only [Ψ]; rw [hrcos, mobiusX_mobiusXInv haL haR hx_Icc, hsin]
          dsimp only [v]; field_simp [ne_of_gt hr_pos, ne_of_gt hay]; ring
      have hφ0 : φ θ r = 0 := by dsimp only [φ]; rw [← hp_eq]; exact hp0
      have hr_eq : r = r_fn θ := hr_uniq θ r ⟨le_of_lt hr_le, le_of_lt hr_lt_R⟩
        (r_fn θ) (Set.Ioo_subset_Icc_self (hr_mem θ)) hφ0 (hr_zero θ)
      exact ⟨θ, by rw [hp_eq, hr_eq]⟩
  exact ⟨{
    T := 2 * Real.pi
    hT := Real.two_pi_pos
    γ := γ
    γ' := γ'
    hper := hγ_per
    hderiv := hγ_deriv
    hcont' := hγ'_cont
    hγ'_ne := hγ'_ne
    hinj := hγ_inj
    hon := hr_zero
    hgrad := hγ_grad
    harea := hγ_area
    W := W
    hW_open := hW_open
    hγW := hγ_W
    hW_isol := hW_isol
  }, rfl, fun θ ↦ ⟨r_fn θ, hr_mem θ, rfl⟩⟩

end LogarithmicRigidity
