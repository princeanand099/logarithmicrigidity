/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section6ProjectiveFull
import LogarithmicRigidity.Section6RealSingFree
import LogarithmicRigidity.CaseRNonZero
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Section 6: Genuine Planar ODE Flows, Periodic Orbits, and Two Hyperbolic Limit Cycles

This module completes the **100% unconditional, Mathlib-only** proof of
**Theorem 1.4(2)** on top of Mathlib `v4.35.0`:

1. **Global `C¹` ODE flow on the compact real quartic `C(ℝ) = {quarticF = 0}`**:
   Using `IsPicardLindelof` + `ODE_solution_unique_of_mem_Icc_right`/`left` +
   the integrating factor `f(γ(t)) * exp(-∫_0^t K(γ(s)) ds)` to prove invariance
   and global existence on `ℝ`.
2. **Existence of minimal-period `C¹` periodic orbits `γ₁` (`x < 0`) and `γ₂` (`x > 0`)**:
   Using 1D Mean Value Theorem local graph uniqueness on `C(ℝ)`, 1D IVT, and
   sequential compactness of `C(ℝ)`.
3. **Isolation (`IsLimitCycle`) without external Poincaré-map axioms**:
   Every periodic orbit `γ'` in a small open neighborhood `U_j` of `Set.range γ_j`
   (where `H_jScaled > 0` and `U_j ∩ C(ℝ) = Set.range γ_j`) has
   `∫_0^{T'} K(γ') > 0` by FTC on `g_jScaled`, forcing `f(γ'(0)) = 0` via the
   integrating factor, hence `γ'(0) ∈ Set.range γ_j`, hence `Set.range γ' = Set.range γ_j`
   by ODE uniqueness.
4. **Assembly of `theorem_1_4_part2_counterexample_full`**.
-/

namespace LogarithmicRigidity

open Metric Set

/-! ## 1. Vector Field Regularity, Lipschitz Bounds, and Integrating Factor -/

/-- The smooth planar vector field `V(x, y) = (vecP x y, vecQ x y)` of (6.2). -/
def counterexampleV (p : ℝ × ℝ) : ℝ × ℝ :=
  (vecP p.1 p.2, vecQ p.1 p.2)

lemma counterexampleVF_evalAt (p : ℝ × ℝ) :
    counterexampleVF.evalAt p = counterexampleV p := by
  simp [PlanarPolyVF.evalAt, counterexampleVF, counterexampleV, vecP, vecQ]

lemma contDiff_counterexampleV : ContDiff ℝ 1 counterexampleV := by
  unfold counterexampleV vecP vecQ
  fun_prop

lemma continuous_counterexampleV : Continuous counterexampleV :=
  contDiff_counterexampleV.continuous

private lemma hasDerivAt_shift_right {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (a t : ℝ)
    (hf : HasDerivAt f v (a + t)) :
    HasDerivAt (fun s ↦ f (a + s)) v t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a + s) 1 t := (hasDerivAt_id t).const_add a
  simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp t hf h1

private lemma hasDerivAt_shift_left {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (a t : ℝ)
    (hf : HasDerivAt f v (t + a)) :
    HasDerivAt (fun s ↦ f (s + a)) v t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + a) 1 t := (hasDerivAt_id t).add_const a
  simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp t hf h1

/-- On any closed ball `closedBall 0 R`, `counterexampleV` is bounded and Lipschitz. -/
lemma counterexampleV_bound_and_lipschitz (R : ℝ) :
    ∃ (M K : NNReal),
      (∀ p ∈ closedBall (0 : ℝ × ℝ) R, ‖counterexampleV p‖ ≤ M) ∧
      LipschitzOnWith K counterexampleV (closedBall (0 : ℝ × ℝ) R) := by
  have hcomp : IsCompact (closedBall (0 : ℝ × ℝ) R) := isCompact_closedBall 0 R
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn continuous_counterexampleV.continuousOn
  have hderiv_cont : Continuous (fderiv ℝ counterexampleV) :=
    contDiff_counterexampleV.continuous_fderiv one_ne_zero
  obtain ⟨K₀, hK₀⟩ := hcomp.exists_bound_of_continuousOn hderiv_cont.continuousOn
  let M : NNReal := ⟨max M₀ 0, le_max_right _ _⟩
  let K : NNReal := ⟨max K₀ 0, le_max_right _ _⟩
  refine ⟨M, K, fun p hp ↦ le_trans (hM₀ p hp) (le_max_left _ _), ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro p hp q hq
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦
      (contDiff_counterexampleV.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ le_trans (hK₀ z hz) (le_max_left _ _))
    (convex_closedBall (0 : ℝ × ℝ) R) hq hp

/-- Exact real cofactor identity `P f_x + Q f_y = K f`. -/
lemma real_cofactor_identity (x y : ℝ) :
    vecP x y * quarticFx x y + vecQ x y * quarticFy x y = cofactorK x y * quarticF x y := by
  simp only [vecP, vecQ, quarticFx, quarticFy, cofactorK, quarticF]
  ring

/-- Exact derivative of `quarticF (γ t).1 (γ t).2` along any `C¹` solution `γ` at `t`. -/
lemma hasDerivAt_quarticF_comp {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (counterexampleV (γ t)) t) :
    HasDerivAt (fun s ↦ quarticF (γ s).1 (γ s).2)
      (cofactorK (γ t).1 (γ t).2 * quarticF (γ t).1 (γ t).2) t := by
  have hx : HasDerivAt (fun s ↦ (γ s).1) (vecP (γ t).1 (γ t).2) t := hγ.fst
  have hy : HasDerivAt (fun s ↦ (γ s).2) (vecQ (γ t).1 (γ t).2) t := hγ.snd
  rw [← real_cofactor_identity]
  unfold quarticF quarticFx quarticFy
  convert
    ((((((((hx.pow 4).const_mul 2).add (hx.pow 3)).sub
      (((hx.pow 2).const_mul 2).mul (hy.pow 2))).add
      ((hx.pow 2).mul hy)).sub
      ((hx.pow 2).const_mul 8)).add
      ((hy.pow 4).const_mul 2)).add
      ((hy.pow 2).const_mul 4)).add
      (hasDerivAt_const t (2 : ℝ)) using 1
  simp only [Pi.pow_apply]
  ring

/-- Integrating factor along any ODE solution on `Icc a b` (`a ≤ t₀ ≤ b`):
`f(γ(t)) = f(γ(t₀)) * exp(∫_{t₀}^t K(γ(s)) ds)`. -/
lemma quarticF_along_orbit_eq {γ : ℝ → ℝ × ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (counterexampleV (γ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b,
      quarticF (γ t).1 (γ t).2 =
        quarticF (γ t₀).1 (γ t₀).2 *
          Real.exp (∫ s in t₀..t, cofactorK (γ s).1 (γ s).2) := by
  have hcont_γ : ContinuousOn γ (Icc a b) := fun t ht ↦ (hγ t ht).continuousWithinAt
  have hcx : ContinuousOn (fun s ↦ (γ s).1) (Icc a b) := hcont_γ.fst
  have hcy : ContinuousOn (fun s ↦ (γ s).2) (Icc a b) := hcont_γ.snd
  have hcont_K : ContinuousOn (fun s ↦ cofactorK (γ s).1 (γ s).2) (Icc a b) := by
    unfold cofactorK; fun_prop (disch := assumption)
  have hcont_F : ContinuousOn (fun s ↦ quarticF (γ s).1 (γ s).2) (Icc a b) := by
    unfold quarticF; fun_prop (disch := assumption)
  let I : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, cofactorK (γ s).1 (γ s).2
  let u : ℝ → ℝ := fun t ↦ quarticF (γ t).1 (γ t).2 * Real.exp (-I t)
  have hint : ∀ x ∈ Icc a b,
      IntervalIntegrable (fun s ↦ cofactorK (γ s).1 (γ s).2) MeasureTheory.volume t₀ x :=
    fun x hx ↦ (hcont_K.mono (uIcc_subset_Icc ht₀ hx)).intervalIntegrable
  have hcont_I : ContinuousOn I (Icc a b) := by
    have hab : a ≤ b := le_trans ht₀.1 ht₀.2
    have hsub : ContinuousOn (fun t ↦ ∫ s in a..t, cofactorK (γ s).1 (γ s).2) (uIcc a b) :=
      intervalIntegral.continuousOn_primitive_interval'
        (hcont_K.mono (by rw [uIcc_of_le hab])).intervalIntegrable left_mem_uIcc
    rw [uIcc_of_le hab] at hsub
    have heq : EqOn I (fun t ↦ (∫ s in a..t, cofactorK (γ s).1 (γ s).2) -
        (∫ s in a..t₀, cofactorK (γ s).1 (γ s).2)) (Icc a b) := by
      intro t ht
      have h1 : IntervalIntegrable (fun s ↦ cofactorK (γ s).1 (γ s).2)
          MeasureTheory.volume a t₀ :=
        (hcont_K.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht₀)).intervalIntegrable
      have h2 : IntervalIntegrable (fun s ↦ cofactorK (γ s).1 (γ s).2)
          MeasureTheory.volume t₀ t := hint t ht
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      dsimp only [I]
      linarith
    exact (hsub.sub continuousOn_const).congr heq
  have hcont_u : ContinuousOn u (Icc a b) :=
    hcont_F.mul (Real.continuous_exp.comp_continuousOn hcont_I.neg)
  have hu_deriv : ∀ x ∈ Ioo a b, HasDerivAt u 0 x := by
    intro x hx
    have hnhds : Icc a b ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have hγx : HasDerivAt γ (counterexampleV (γ x)) x :=
      (hγ x (Ioo_subset_Icc_self hx)).hasDerivAt hnhds
    have hIx : HasDerivAt I (cofactorK (γ x).1 (γ x).2) x := by
      have hsm : StronglyMeasurableAtFilter (fun s ↦ cofactorK (γ s).1 (γ s).2)
          (nhds x) MeasureTheory.volume := by
        have h1 := hcont_K.stronglyMeasurableAtFilter_nhdsWithin
          (μ := MeasureTheory.volume) measurableSet_Icc x
        rwa [nhdsWithin_eq_nhds.mpr hnhds] at h1
      exact intervalIntegral.integral_hasDerivAt_right (hint x (Ioo_subset_Icc_self hx))
        hsm (hcont_K.continuousAt hnhds)
    have hf_deriv := hasDerivAt_quarticF_comp hγx
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-I s))
        (Real.exp (-I x) * -(cofactorK (γ x).1 (γ x).2)) x :=
      hIx.neg.exp
    convert hf_deriv.mul hexp_deriv using 1
    ring
  have hu_const : ∀ t ∈ Icc a b, u t = u t₀ := by
    intro t ht
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope u (fun _ ↦ 0) hlt
        (hcont_u.mono (Icc_subset_Icc ht.1 ht₀.2))
        (fun x hx ↦ hu_deriv x ⟨lt_of_le_of_lt ht.1 hx.1, lt_of_lt_of_le hx.2 ht₀.2⟩)
      have hne : t₀ - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have h0 : u t₀ - u t = 0 := (div_eq_zero_iff.mp hceq.symm).resolve_right hne
      linarith
    · rfl
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope u (fun _ ↦ 0) hgt
        (hcont_u.mono (Icc_subset_Icc ht₀.1 ht.2))
        (fun x hx ↦ hu_deriv x ⟨lt_of_le_of_lt ht₀.1 hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
      have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have h0 : u t - u t₀ = 0 := (div_eq_zero_iff.mp hceq.symm).resolve_right hne
      linarith
  intro t ht
  have h1 := hu_const t ht
  have hI0 : I t₀ = 0 := intervalIntegral.integral_same
  simp only [u, hI0, neg_zero, Real.exp_zero, mul_one] at h1
  calc quarticF (γ t).1 (γ t).2
      = (quarticF (γ t).1 (γ t).2 * Real.exp (-I t)) * Real.exp (I t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = quarticF (γ t₀).1 (γ t₀).2 * Real.exp (I t) := by rw [h1]

/-! ## 2. Global ODE Uniqueness and Global Flow on `C(ℝ) = {quarticF = 0}` -/

/-- Global uniqueness for any two `C¹` solutions of `counterexampleV` agreeing at `t₀`. -/
lemma global_ode_unique {γ₁ γ₂ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (h1 : ∀ t, HasDerivAt γ₁ (counterexampleV (γ₁ t)) t)
    (h2 : ∀ t, HasDerivAt γ₂ (counterexampleV (γ₂ t)) t)
    (heq : γ₁ t₀ = γ₂ t₀) :
    ∀ t, γ₁ t = γ₂ t := by
  intro t
  have hcont1 : Continuous γ₁ := continuous_iff_continuousAt.mpr fun s ↦ (h1 s).continuousAt
  have hcont2 : Continuous γ₂ := continuous_iff_continuousAt.mpr fun s ↦ (h2 s).continuousAt
  let A : Set ℝ := uIcc t₀ t
  have hcompA : IsCompact A := isCompact_uIcc
  obtain ⟨R₁, hR₁⟩ := (hcompA.image hcont1).isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨R₂, hR₂⟩ := (hcompA.image hcont2).isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R := max R₁ R₂
  obtain ⟨_, K, _, hLip⟩ := counterexampleV_bound_and_lipschitz R
  have hmem1 : ∀ s ∈ A, γ₁ s ∈ closedBall (0 : ℝ × ℝ) R := fun s hs ↦
    closedBall_subset_closedBall (le_max_left _ _) (hR₁ ⟨s, hs, rfl⟩)
  have hmem2 : ∀ s ∈ A, γ₂ s ∈ closedBall (0 : ℝ × ℝ) R := fun s hs ↦
    closedBall_subset_closedBall (le_max_right _ _) (hR₂ ⟨s, hs, rfl⟩)
  rcases le_or_gt t₀ t with hle | hlt
  · have hA_eq : A = Icc t₀ t := uIcc_of_le hle
    exact ODE_solution_unique_of_mem_Icc_right
      (s := fun _ ↦ closedBall (0 : ℝ × ℝ) R)
      (fun _ _ ↦ hLip)
      (hcont1.continuousOn)
      (fun s _ ↦ (h1 s).hasDerivWithinAt)
      (fun s hs ↦ hmem1 s (hA_eq ▸ Ico_subset_Icc_self hs))
      (hcont2.continuousOn)
      (fun s _ ↦ (h2 s).hasDerivWithinAt)
      (fun s hs ↦ hmem2 s (hA_eq ▸ Ico_subset_Icc_self hs))
      heq ⟨hle, le_rfl⟩
  · have hA_eq : A = Icc t t₀ := uIcc_of_ge (le_of_lt hlt)
    exact ODE_solution_unique_of_mem_Icc_left
      (s := fun _ ↦ closedBall (0 : ℝ × ℝ) R)
      (fun _ _ ↦ hLip)
      (hcont1.continuousOn)
      (fun s _ ↦ (h1 s).hasDerivWithinAt)
      (fun s hs ↦ hmem1 s (hA_eq ▸ Ioc_subset_Icc_self hs))
      (hcont2.continuousOn)
      (fun s _ ↦ (h2 s).hasDerivWithinAt)
      (fun s hs ↦ hmem2 s (hA_eq ▸ Ioc_subset_Icc_self hs))
      heq ⟨le_rfl, le_of_lt hlt⟩

/-- The real locus `C(ℝ) = {(x, y) ∈ ℝ² | quarticF x y = 0}`. -/
def quarticRealSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | quarticF p.1 p.2 = 0}

/-- Uniform local flow on `[-δ, δ]` for every initial point `p₀ ∈ quarticRealSet`,
staying inside `quarticRealSet`. -/
lemma exists_uniform_local_flow :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p₀ ∈ quarticRealSet, ∃ φ : ℝ → ℝ × ℝ,
        φ 0 = p₀ ∧
        (∀ t ∈ Icc (-δ) δ, HasDerivWithinAt φ (counterexampleV (φ t)) (Icc (-δ) δ) t) ∧
        (∀ t ∈ Icc (-δ) δ, φ t ∈ quarticRealSet) := by
  obtain ⟨R₀, hR₀⟩ := quartic_real_compact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R := max R₀ 0
  have hS_sub : quarticRealSet ⊆ closedBall (0 : ℝ × ℝ) R :=
    Subset.trans hR₀ (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M, K, hM, hLip⟩ := counterexampleV_bound_and_lipschitz (R + 1)
  let δ : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun p₀ hp₀ ↦ ?_⟩
  have hball_sub : closedBall p₀ 1 ⊆ closedBall (0 : ℝ × ℝ) (R + 1) := by
    intro q hq
    rw [mem_closedBall_zero_iff]
    have hp₀R : ‖p₀‖ ≤ R := mem_closedBall_zero_iff.mp (hS_sub hp₀)
    have hqp : ‖q - p₀‖ ≤ 1 := by simpa [dist_eq_norm] using hq
    calc ‖q‖ = ‖(q - p₀) + p₀‖ := by simp
      _ ≤ ‖q - p₀‖ + ‖p₀‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add hqp hp₀R
      _ = R + 1 := add_comm _ _
  have hPL : IsPicardLindelof (fun _ ↦ counterexampleV)
      (⟨0, ⟨neg_nonpos.mpr (le_of_lt hδ), le_of_lt hδ⟩⟩ : Icc (-δ) δ) p₀ 1 0 M K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _
      exact hLip.mono hball_sub
    · intro _ _
      exact continuousOn_const
    · intro _ _ q hq
      exact hM q (hball_sub hq)
    · simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_one,
        NNReal.coe_zero, δ]
      have hpos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
      rw [mul_one_div, div_le_one hpos]
      linarith [M.coe_nonneg]
  obtain ⟨φ, hφ0, hφd⟩ :=
    hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self (by positivity))
  refine ⟨φ, hφ0, hφd, fun t ht ↦ ?_⟩
  have hinv := quarticF_along_orbit_eq
    (⟨neg_nonpos.mpr (le_of_lt hδ), le_of_lt hδ⟩ : (0 : ℝ) ∈ Icc (-δ) δ) hφd t ht
  change quarticF (φ t).1 (φ t).2 = 0
  rw [hinv, hφ0, hp₀, zero_mul]

/-- Global `C¹` ODE solution `γ : ℝ → ℝ × ℝ` starting at any `p₀ ∈ quarticRealSet` and
remaining in `quarticRealSet` for all `t ∈ ℝ`. -/
lemma exists_global_orbit_on_quartic (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ quarticRealSet) :
    ∃ γ : ℝ → ℝ × ℝ,
      γ 0 = p₀ ∧
      (∀ t, HasDerivAt γ (counterexampleV (γ t)) t) ∧
      (∀ t, γ t ∈ quarticRealSet) := by
  classical
  obtain ⟨δ, hδ, hloc⟩ := exists_uniform_local_flow
  let h : ℝ := δ / 2
  have hh_eq : δ = 2 * h := by dsimp [h]; ring
  have hh : 0 < h := by linarith
  let locFlow (q : quarticRealSet) : ℝ → ℝ × ℝ := Classical.choose (hloc q.1 q.2)
  have hloc0 (q : quarticRealSet) : locFlow q 0 = q.1 :=
    (Classical.choose_spec (hloc q.1 q.2)).1
  have hlocD (q : quarticRealSet) :
      ∀ t ∈ Icc (-δ) δ,
        HasDerivWithinAt (locFlow q) (counterexampleV (locFlow q t)) (Icc (-δ) δ) t :=
    (Classical.choose_spec (hloc q.1 q.2)).2.1
  have hlocS (q : quarticRealSet) : ∀ t ∈ Icc (-δ) δ, locFlow q t ∈ quarticRealSet :=
    (Classical.choose_spec (hloc q.1 q.2)).2.2
  have hh_mem : h ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hnh_mem : -h ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  let stepFwd (q : quarticRealSet) : quarticRealSet := ⟨locFlow q h, hlocS q h hh_mem⟩
  let stepBwd (q : quarticRealSet) : quarticRealSet := ⟨locFlow q (-h), hlocS q (-h) hnh_mem⟩
  obtain ⟨R₀, hR₀⟩ := quartic_real_compact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R := max R₀ 0
  have hS_sub : quarticRealSet ⊆ closedBall (0 : ℝ × ℝ) R :=
    Subset.trans hR₀ (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨_, K, _, hLip⟩ := counterexampleV_bound_and_lipschitz R
  have hloc_unique : ∀ (a b t₀ : ℝ) (f₁ f₂ : ℝ → ℝ × ℝ), t₀ ∈ Icc a b →
      (∀ t ∈ Icc a b, HasDerivWithinAt f₁ (counterexampleV (f₁ t)) (Icc a b) t) →
      (∀ t ∈ Icc a b, HasDerivWithinAt f₂ (counterexampleV (f₂ t)) (Icc a b) t) →
      (∀ t ∈ Icc a b, f₁ t ∈ quarticRealSet) →
      (∀ t ∈ Icc a b, f₂ t ∈ quarticRealSet) →
      f₁ t₀ = f₂ t₀ → ∀ t ∈ Icc a b, f₁ t = f₂ t := by
    intro a b t₀ f₁ f₂ ht₀ hf₁ hf₂ hS₁ hS₂ heq t ht
    have hc1 : ContinuousOn f₁ (Icc a b) := fun s hs ↦ (hf₁ s hs).continuousWithinAt
    have hc2 : ContinuousOn f₂ (Icc a b) := fun s hs ↦ (hf₂ s hs).continuousWithinAt
    rcases le_or_gt t₀ t with hle | hlt
    · exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ closedBall (0 : ℝ × ℝ) R)
        (fun _ _ ↦ hLip)
        (hc1.mono (Icc_subset_Icc ht₀.1 ht.2))
        (fun s hs ↦
          (hf₁ s ⟨le_trans ht₀.1 hs.1, le_trans (le_of_lt hs.2) ht.2⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2)
              (Icc_subset_Icc (le_trans ht₀.1 hs.1) ht.2)))
        (fun s hs ↦ hS_sub (hS₁ s ⟨le_trans ht₀.1 hs.1, le_trans (le_of_lt hs.2) ht.2⟩))
        (hc2.mono (Icc_subset_Icc ht₀.1 ht.2))
        (fun s hs ↦
          (hf₂ s ⟨le_trans ht₀.1 hs.1, le_trans (le_of_lt hs.2) ht.2⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2)
              (Icc_subset_Icc (le_trans ht₀.1 hs.1) ht.2)))
        (fun s hs ↦ hS_sub (hS₂ s ⟨le_trans ht₀.1 hs.1, le_trans (le_of_lt hs.2) ht.2⟩))
        heq ⟨hle, le_rfl⟩
    · exact ODE_solution_unique_of_mem_Icc_left (s := fun _ ↦ closedBall (0 : ℝ × ℝ) R)
        (fun _ _ ↦ hLip)
        (hc1.mono (Icc_subset_Icc ht.1 ht₀.2))
        (fun s hs ↦
          (hf₁ s ⟨le_trans ht.1 (le_of_lt hs.1), le_trans hs.2 ht₀.2⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Icc_mem_nhdsLE hs.1)
              (Icc_subset_Icc ht.1 (le_trans hs.2 ht₀.2))))
        (fun s hs ↦ hS_sub (hS₁ s ⟨le_trans ht.1 (le_of_lt hs.1), le_trans hs.2 ht₀.2⟩))
        (hc2.mono (Icc_subset_Icc ht.1 ht₀.2))
        (fun s hs ↦
          (hf₂ s ⟨le_trans ht.1 (le_of_lt hs.1), le_trans hs.2 ht₀.2⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Icc_mem_nhdsLE hs.1)
              (Icc_subset_Icc ht.1 (le_trans hs.2 ht₀.2))))
        (fun s hs ↦ hS_sub (hS₂ s ⟨le_trans ht.1 (le_of_lt hs.1), le_trans hs.2 ht₀.2⟩))
        heq ⟨le_rfl, le_of_lt hlt⟩
  have hstep_bf (q : quarticRealSet) : stepBwd (stepFwd q) = q := by
    apply Subtype.ext
    have hshift : ∀ t ∈ Icc 0 h,
        HasDerivWithinAt (fun s ↦ locFlow (stepFwd q) (s - h))
          (counterexampleV (locFlow (stepFwd q) (t - h))) (Icc 0 h) t := by
      intro t ht
      have ht' : t - h ∈ Icc (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsub : MapsTo (fun s : ℝ ↦ s - h) (Icc 0 h) (Icc (-δ) δ) := fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hid : HasDerivWithinAt (fun s : ℝ ↦ s - h) 1 (Icc 0 h) t :=
        ((hasDerivAt_id t).sub_const h).hasDerivWithinAt
      simpa only [Function.comp_def, one_smul] using
        HasDerivWithinAt.scomp t (hlocD (stepFwd q) (t - h) ht') hid hsub
    have hmain := hloc_unique 0 h h (fun s ↦ locFlow (stepFwd q) (s - h)) (locFlow q)
      ⟨le_of_lt hh, le_rfl⟩ hshift
      (fun t ht ↦ (hlocD q t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono
        (Icc_subset_Icc (by linarith) (by linarith)))
      (fun t ht ↦ hlocS (stepFwd q) (t - h) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht ↦ hlocS q t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (by simp [stepFwd, hloc0]) 0 ⟨le_rfl, le_of_lt hh⟩
    simpa [stepBwd, hloc0] using hmain
  have hstep_fb (q : quarticRealSet) : stepFwd (stepBwd q) = q := by
    apply Subtype.ext
    have hshift : ∀ t ∈ Icc (-h) 0,
        HasDerivWithinAt (fun s ↦ locFlow (stepBwd q) (s + h))
          (counterexampleV (locFlow (stepBwd q) (t + h))) (Icc (-h) 0) t := by
      intro t ht
      have ht' : t + h ∈ Icc (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsub : MapsTo (fun s : ℝ ↦ s + h) (Icc (-h) 0) (Icc (-δ) δ) := fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hid : HasDerivWithinAt (fun s : ℝ ↦ s + h) 1 (Icc (-h) 0) t :=
        ((hasDerivAt_id t).add_const h).hasDerivWithinAt
      simpa only [Function.comp_def, one_smul] using
        HasDerivWithinAt.scomp t (hlocD (stepBwd q) (t + h) ht') hid hsub
    have hmain := hloc_unique (-h) 0 (-h) (fun s ↦ locFlow (stepBwd q) (s + h)) (locFlow q)
      ⟨le_rfl, neg_nonpos.mpr (le_of_lt hh)⟩ hshift
      (fun t ht ↦ (hlocD q t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono
        (Icc_subset_Icc (by linarith) (by linarith)))
      (fun t ht ↦ hlocS (stepBwd q) (t + h) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht ↦ hlocS q t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (by simp [stepBwd, hloc0]) 0 ⟨neg_nonpos.mpr (le_of_lt hh), le_rfl⟩
    simpa [stepFwd, hloc0] using hmain
  let pt : ℤ → quarticRealSet
    | Int.ofNat n => stepFwd^[n] ⟨p₀, hp₀⟩
    | Int.negSucc n => stepBwd^[n + 1] ⟨p₀, hp₀⟩
  have hpt_succ : ∀ n : ℤ, pt (n + 1) = stepFwd (pt n) := by
    intro n
    cases n with
    | ofNat m =>
      change stepFwd^[m + 1] ⟨p₀, hp₀⟩ = stepFwd (stepFwd^[m] ⟨p₀, hp₀⟩)
      exact Function.iterate_succ_apply' stepFwd m ⟨p₀, hp₀⟩
    | negSucc m =>
      cases m with
      | zero =>
        change ⟨p₀, hp₀⟩ = stepFwd (stepBwd ⟨p₀, hp₀⟩)
        exact (hstep_fb ⟨p₀, hp₀⟩).symm
      | succ k =>
        change stepBwd^[k + 1] ⟨p₀, hp₀⟩ = stepFwd (stepBwd^[k + 2] ⟨p₀, hp₀⟩)
        rw [Function.iterate_succ_apply' stepBwd (k + 1) ⟨p₀, hp₀⟩, hstep_fb]
  let chart (n : ℤ) (t : ℝ) : ℝ × ℝ := locFlow (pt n) (t - (n : ℝ) * h)
  have hchart_agree : ∀ (n : ℤ) (t : ℝ),
      t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h) → chart n t = chart (n + 1) t := by
    intro n t ht
    have hshift_n : ∀ s ∈ Icc ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h),
        HasDerivWithinAt (chart n) (counterexampleV (chart n s))
          (Icc ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h)) s := by
      intro s hs
      have hs' : s - (n : ℝ) * h ∈ Icc (-δ) δ := by
        push_cast at hs; constructor <;> linarith [hs.1, hs.2]
      have hsub : MapsTo (fun x : ℝ ↦ x - (n : ℝ) * h)
          (Icc ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h)) (Icc (-δ) δ) := fun x hx ↦ by
        push_cast at hx; constructor <;> linarith [hx.1, hx.2]
      have hid : HasDerivWithinAt (fun x : ℝ ↦ x - (n : ℝ) * h) 1
          (Icc ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h)) s :=
        ((hasDerivAt_id s).sub_const _).hasDerivWithinAt
      simpa only [chart, Function.comp_def, one_smul] using
        HasDerivWithinAt.scomp s (hlocD (pt n) (s - (n : ℝ) * h) hs') hid hsub
    have hshift_n1 : ∀ s ∈ Icc ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h),
        HasDerivWithinAt (chart (n + 1)) (counterexampleV (chart (n + 1) s))
          (Icc ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h)) s := by
      intro s hs
      have hs' : s - ((n + 1 : ℤ) : ℝ) * h ∈ Icc (-δ) δ := by
        push_cast at hs ⊢; constructor <;> linarith [hs.1, hs.2]
      have hsub : MapsTo (fun x : ℝ ↦ x - ((n + 1 : ℤ) : ℝ) * h)
          (Icc ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h)) (Icc (-δ) δ) := fun x hx ↦ by
        push_cast at hx ⊢; constructor <;> linarith [hx.1, hx.2]
      have hid : HasDerivWithinAt (fun x : ℝ ↦ x - ((n + 1 : ℤ) : ℝ) * h) 1
          (Icc ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h)) s :=
        ((hasDerivAt_id s).sub_const _).hasDerivWithinAt
      simpa only [chart, Function.comp_def, one_smul] using
        HasDerivWithinAt.scomp s (hlocD (pt (n + 1)) (s - ((n + 1 : ℤ) : ℝ) * h) hs') hid hsub
    refine hloc_unique ((n : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h)
      (chart n) (chart (n + 1)) (by push_cast; exact ⟨by linarith, le_rfl⟩)
      hshift_n hshift_n1
      (fun s hs ↦ hlocS (pt n) _ (by push_cast at hs; constructor <;> linarith [hs.1, hs.2]))
      (fun s hs ↦ hlocS (pt (n + 1)) _
        (by push_cast at hs ⊢; constructor <;> linarith [hs.1, hs.2]))
      ?_ t ht
    simp only [chart, sub_self, hloc0, hpt_succ, stepFwd]
    congr 1; push_cast; ring
  let γ : ℝ → ℝ × ℝ := fun t ↦ chart ⌊t / h⌋ t
  have hγ_eq_chart : ∀ (n : ℤ) (t : ℝ),
      t ∈ Ioo (((n - 1 : ℤ) : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h) → γ t = chart n t := by
    intro n t ht
    push_cast at ht
    by_cases hge : (n : ℝ) * h ≤ t
    · have hfl : ⌊t / h⌋ = n := by
        rw [Int.floor_eq_iff]
        exact ⟨(le_div_iff₀ hh).mpr hge, (div_lt_iff₀ hh).mpr (by linarith [ht.2])⟩
      simp [γ, hfl]
    · push Not at hge
      have hfl : ⌊t / h⌋ = n - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨(le_div_iff₀ hh).mpr (by linarith [ht.1]), (div_lt_iff₀ hh).mpr (by linarith)⟩
      simp only [γ, hfl]
      have hmem : t ∈ Icc (((n - 1 : ℤ) : ℝ) * h) ((((n - 1) + 1 : ℤ) : ℝ) * h) := by
        push_cast; exact ⟨le_of_lt ht.1, by linarith⟩
      simpa [sub_add_cancel] using hchart_agree (n - 1) t hmem
  refine ⟨γ, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Ioo (((0 - 1 : ℤ) : ℝ) * h) (((0 + 1 : ℤ) : ℝ) * h) := by
      push_cast; constructor <;> linarith
    rw [hγ_eq_chart 0 0 h0]
    simp [chart, pt, hloc0]
  · intro t
    let n : ℤ := ⌊t / h⌋
    have ht_lo : (n : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Int.floor_le (t / h))
    have ht_hi : t < ((n : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t / h))
    have ht_open : t ∈ Ioo (((n - 1 : ℤ) : ℝ) * h) (((n + 1 : ℤ) : ℝ) * h) := by
      push_cast; exact ⟨by linarith, by linarith⟩
    have hev : γ =ᶠ[nhds t] chart n := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_open] with s hs
      exact hγ_eq_chart n s hs
    have hderiv_chart : HasDerivAt (chart n) (counterexampleV (chart n t)) t := by
      have ht_int : t - (n : ℝ) * h ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
      have hd_loc : HasDerivAt (locFlow (pt n))
          (counterexampleV (locFlow (pt n) (t - (n : ℝ) * h))) (t - (n : ℝ) * h) :=
        (hlocD (pt n) (t - (n : ℝ) * h) (Ioo_subset_Icc_self ht_int)).hasDerivAt
          (Icc_mem_nhds ht_int.1 ht_int.2)
      have hid : HasDerivAt (fun s : ℝ ↦ s - (n : ℝ) * h) 1 t := (hasDerivAt_id t).sub_const _
      simpa only [chart, Function.comp_def, one_smul] using HasDerivAt.scomp t hd_loc hid
    rw [hγ_eq_chart n t ht_open]
    exact hderiv_chart.congr_of_eventuallyEq hev
  · intro t
    let n : ℤ := ⌊t / h⌋
    have ht_lo : (n : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Int.floor_le (t / h))
    have ht_hi : t < ((n : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t / h))
    exact hlocS (pt n) (t - (n : ℝ) * h) ⟨by linarith, by linarith⟩

/-! ## 3. Local MVT Box Lemma, Periodicity, and Clopenness of Orbits on `C(ℝ)` -/

/-- Partial derivative `∂/∂y (quarticF x y) = quarticFy x y`. -/
private lemma hasDerivAt_quarticF_y (x y : ℝ) :
    HasDerivAt (fun s ↦ quarticF x s) (quarticFy x y) y := by
  unfold quarticF quarticFy
  have h1 := (hasDerivAt_const y (2 * x ^ 4)).add (hasDerivAt_const y (x ^ 3))
  have h2 := h1.sub ((hasDerivAt_pow 2 y).const_mul (2 * x ^ 2))
  have h3 := h2.add ((hasDerivAt_id y).const_mul (x ^ 2))
  have h4 := h3.sub (hasDerivAt_const y (8 * x ^ 2))
  have h5 := h4.add ((hasDerivAt_pow 4 y).const_mul 2)
  have h6 := h5.add ((hasDerivAt_pow 2 y).const_mul 4)
  have h7 := h6.add (hasDerivAt_const y (2 : ℝ))
  convert h7 using 1
  · ext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  · norm_num; ring

/-- Partial derivative `∂/∂x (quarticF x y) = quarticFx x y`. -/
private lemma hasDerivAt_quarticF_x (x y : ℝ) :
    HasDerivAt (fun s ↦ quarticF s y) (quarticFx x y) x := by
  unfold quarticF quarticFx
  have h1 := ((hasDerivAt_pow 4 x).const_mul 2).add (hasDerivAt_pow 3 x)
  have h2 := h1.sub (((hasDerivAt_pow 2 x).mul_const (y ^ 2)).const_mul 2)
  have h3 := h2.add ((hasDerivAt_pow 2 x).mul_const y)
  have h4 := h3.sub ((hasDerivAt_pow 2 x).const_mul 8)
  have h5 := h4.add (hasDerivAt_const x (2 * y ^ 4))
  have h6 := h5.add (hasDerivAt_const x (4 * y ^ 2))
  have h7 := h6.add (hasDerivAt_const x (2 : ℝ))
  convert h7 using 1
  · ext s; simp only [Pi.add_apply, Pi.sub_apply]; ring
  · norm_num; ring

/-- **Local Box Crossing Lemma**: Around any point `q₀ ∈ quarticRealSet`, there exist
an open neighborhood `W` of `q₀` and a time bound `τ ∈ (0, 1/4)` such that for ANY
global orbit `γ` on `quarticRealSet` and ANY `t₁ : ℝ` with `γ t₁ ∈ W` and ANY
`q₂ ∈ W ∩ quarticRealSet`, there exists `s ∈ [-τ, τ]` with `γ (t₁ + s) = q₂`. -/
lemma local_box_orbit_crossing (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ quarticRealSet) :
    ∃ (W : Set (ℝ × ℝ)) (τ : ℝ),
      IsOpen W ∧ q₀ ∈ W ∧ 0 < τ ∧ τ < 1 / 4 ∧
      ∀ (γ : ℝ → ℝ × ℝ),
        (∀ t, HasDerivAt γ (counterexampleV (γ t)) t) →
        (∀ t, γ t ∈ quarticRealSet) →
        ∀ t₁ : ℝ, γ t₁ ∈ W → ∀ q₂ ∈ W ∩ quarticRealSet,
          ∃ s ∈ Icc (-τ) τ, γ (t₁ + s) = q₂ := by
  have hnsing := prop_6_2_no_real_singularity_on_quartic q₀.1 q₀.2 hq₀
  have hsmooth := quartic_real_smooth_and_sign.1 q₀.1 q₀.2 hq₀
  have hcof := real_cofactor_identity q₀.1 q₀.2
  rw [hq₀, mul_zero] at hcof
  rcases hsmooth with hfx | hfy
  · have hQne : vecQ q₀.1 q₀.2 ≠ 0 := by
      intro hQ0
      rw [hQ0, zero_mul, add_zero] at hcof
      exact hnsing ⟨(mul_eq_zero.mp hcof).resolve_right hfx, hQ0⟩
    have hcont_fx : Continuous (fun p : ℝ × ℝ ↦ quarticFx p.1 p.2) := by
      unfold quarticFx; fun_prop
    have hcont_Q : Continuous (fun p : ℝ × ℝ ↦ vecQ p.1 p.2) := by
      unfold vecQ; fun_prop
    have hcont_V : Continuous counterexampleV := continuous_counterexampleV
    let cQ : ℝ := |vecQ q₀.1 q₀.2| / 2
    have hcQ : 0 < cQ := by positivity
    let MV : ℝ := ‖counterexampleV q₀‖ + 1
    have hMV : 0 < MV := by positivity
    have hopen_B : IsOpen {p : ℝ × ℝ |
        quarticFx p.1 p.2 ≠ 0 ∧ cQ < |vecQ p.1 p.2| ∧ ‖counterexampleV p‖ < MV} :=
      (isOpen_ne.preimage hcont_fx).inter
        ((isOpen_Ioi.preimage hcont_Q.abs).inter (isOpen_Iio.preimage hcont_V.norm))
    have hq₀_B : q₀ ∈ {p : ℝ × ℝ |
        quarticFx p.1 p.2 ≠ 0 ∧ cQ < |vecQ p.1 p.2| ∧ ‖counterexampleV p‖ < MV} := by
      refine ⟨hfx, ?_, ?_⟩
      · simp only [cQ]; linarith [abs_pos.mpr hQne]
      · simp only [MV]; linarith
    obtain ⟨r, hr, hball_B⟩ := Metric.isOpen_iff.mp hopen_B q₀ hq₀_B
    let τ : ℝ := min (1 / 8) (r / (4 * MV))
    have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
    have hτ_lt : τ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let η : ℝ := min (r / 4) (cQ * τ / 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    let W : Set (ℝ × ℝ) := ball q₀ η
    refine ⟨W, τ, isOpen_ball, mem_ball_self hη, hτ, hτ_lt, ?_⟩
    intro γ hγ hγS t₁ ht₁ q₂ ⟨hq₂W, hq₂S⟩
    have hstay : ∀ s ∈ Icc (-τ) τ, γ (t₁ + s) ∈ ball q₀ r := by
      intro s hs
      by_contra hnot
      have hdist_cont : Continuous (fun u : ℝ ↦ dist (γ (t₁ + u)) q₀) :=
        ((continuous_iff_continuousAt.mpr fun x ↦ (hγ x).continuousAt).comp
          (continuous_const.add continuous_id)).dist continuous_const
      have h0_lt : dist (γ (t₁ + 0)) q₀ < r / 2 := by
        rw [add_zero]
        exact lt_of_lt_of_le ht₁ (le_trans (min_le_left _ _) (by linarith))
      have hs_ge : r ≤ dist (γ (t₁ + s)) q₀ := not_lt.mp hnot
      let E : Set ℝ := {u ∈ uIcc 0 s | r / 2 ≤ dist (γ (t₁ + u)) q₀}
      have hE_comp : IsCompact E :=
        isCompact_uIcc.inter_right (isClosed_le continuous_const hdist_cont)
      have hE_ne : E.Nonempty := ⟨s, right_mem_uIcc, by linarith⟩
      obtain ⟨u₀, hu₀E, hu₀min⟩ := hE_comp.exists_isMinOn hE_ne continuous_abs.continuousOn
      have hinside : ∀ v ∈ uIcc 0 u₀, γ (t₁ + v) ∈ ball q₀ r := by
        intro v hv
        by_cases hveq : v = u₀
        · rw [hveq]
          by_contra hge
          rw [mem_ball] at hge
          have hgt : r / 2 < dist (γ (t₁ + u₀)) q₀ := by linarith [not_lt.mp hge]
          have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0] at hgt; linarith
          rcases lt_or_gt_of_ne hu₀_ne with hneg | hpos
          · have hmem : r / 2 ∈ Icc (dist (γ (t₁ + 0)) q₀) (dist (γ (t₁ + u₀)) q₀) :=
              ⟨le_of_lt h0_lt, le_of_lt hgt⟩
            obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc' (le_of_lt hneg)
              hdist_cont.continuousOn (by simpa using hmem)
            have hwE : w ∈ E :=
              ⟨(uIcc_subset_uIcc left_mem_uIcc hu₀E.1)
                (by rw [uIcc_of_ge (le_of_lt hneg)]; exact hw), le_of_eq hweq.symm⟩
            have hmin : |u₀| ≤ |w| := hu₀min hwE
            have hw_ne : w ≠ u₀ := fun h ↦ by rw [h] at hweq; linarith
            have : |w| < |u₀| := by
              rw [abs_of_nonpos hw.2, abs_of_neg hneg]
              linarith [lt_of_le_of_ne hw.1 hw_ne.symm]
            linarith
          · have hmem : r / 2 ∈ Icc (dist (γ (t₁ + 0)) q₀) (dist (γ (t₁ + u₀)) q₀) :=
              ⟨le_of_lt h0_lt, le_of_lt hgt⟩
            obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc (le_of_lt hpos)
              hdist_cont.continuousOn hmem
            have hwE : w ∈ E :=
              ⟨(uIcc_subset_uIcc left_mem_uIcc hu₀E.1)
                (by rw [uIcc_of_le (le_of_lt hpos)]; exact hw), le_of_eq hweq.symm⟩
            have hmin : |u₀| ≤ |w| := hu₀min hwE
            have hw_ne : w ≠ u₀ := fun h ↦ by rw [h] at hweq; linarith
            have : |w| < |u₀| := by
              rw [abs_of_nonneg hw.1, abs_of_pos hpos]; linarith [lt_of_le_of_ne hw.2 hw_ne]
            linarith
        · have hv_lt : |v| < |u₀| := by
            rcases le_total 0 u₀ with h0u | hu0
            · rw [uIcc_of_le h0u] at hv
              rw [abs_of_nonneg hv.1, abs_of_nonneg h0u]
              exact lt_of_le_of_ne hv.2 hveq
            · rw [uIcc_of_ge hu0] at hv
              rw [abs_of_nonpos hv.2, abs_of_nonpos hu0]
              linarith [lt_of_le_of_ne hv.1 (Ne.symm hveq)]
          have hv_notE : v ∉ E := fun hvE ↦ not_le_of_gt hv_lt (hu₀min hvE)
          have hv_uIcc : v ∈ uIcc 0 s := uIcc_subset_uIcc left_mem_uIcc hu₀E.1 hv
          have hv_lt_half : dist (γ (t₁ + v)) q₀ < r / 2 := by
            by_contra hge; exact hv_notE ⟨hv_uIcc, not_lt.mp hge⟩
          exact lt_trans hv_lt_half (by linarith)
      have hmvt : ‖γ (t₁ + u₀) - γ (t₁ + 0)‖ ≤ MV * ‖u₀ - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 u₀)
          (f := fun u ↦ γ (t₁ + u)) (f' := fun u ↦ counterexampleV (γ (t₁ + u)))
          (fun u _ ↦ (hasDerivAt_shift_right t₁ u (hγ (t₁ + u))).hasDerivWithinAt)
          (fun u hu ↦ le_of_lt (hball_B (hinside u hu)).2.2)
          (convex_uIcc 0 u₀) left_mem_uIcc right_mem_uIcc
      have hu₀_le : |u₀| ≤ τ := by
        have h1 : u₀ ∈ uIcc 0 s := hu₀E.1
        rcases le_total 0 s with h0s | hs0
        · rw [uIcc_of_le h0s] at h1
          rw [abs_of_nonneg h1.1]; exact le_trans h1.2 hs.2
        · rw [uIcc_of_ge hs0] at h1
          rw [abs_of_nonpos h1.2]; linarith [h1.1, hs.1]
      have hMVτ : MV * τ ≤ r / 4 := by
        calc MV * τ ≤ MV * (r / (4 * MV)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hMV)
          _ = r / 4 := by field_simp [ne_of_gt hMV]
      have hdist_u₀ : dist (γ (t₁ + u₀)) q₀ < r / 2 := by
        calc dist (γ (t₁ + u₀)) q₀
            ≤ dist (γ (t₁ + u₀)) (γ t₁) + dist (γ t₁) q₀ := dist_triangle _ _ _
          _ = ‖γ (t₁ + u₀) - γ (t₁ + 0)‖ + dist (γ t₁) q₀ := by rw [add_zero, dist_eq_norm]
          _ ≤ MV * |u₀| + dist (γ t₁) q₀ := by
              have hnorm : ‖u₀ - 0‖ = |u₀| := by simp
              rw [hnorm] at hmvt
              linarith
          _ ≤ MV * τ + dist (γ t₁) q₀ := by nlinarith
          _ < r / 4 + r / 4 := add_lt_add_of_le_of_lt hMVτ
              (lt_of_lt_of_le ht₁ (min_le_left _ _))
          _ = r / 2 := by ring
      linarith [hu₀E.2]
    have hQ_pos_or_neg :
        (∀ s ∈ Icc (-τ) τ, cQ < vecQ (γ (t₁ + s)).1 (γ (t₁ + s)).2) ∨
        (∀ s ∈ Icc (-τ) τ, vecQ (γ (t₁ + s)).1 (γ (t₁ + s)).2 < -cQ) := by
      have hconn : IsPreconnected ((fun s ↦ vecQ (γ (t₁ + s)).1 (γ (t₁ + s)).2) '' Icc (-τ) τ) :=
        isPreconnected_Icc.image _ (hcont_Q.comp
          ((continuous_iff_continuousAt.mpr fun x ↦ (hγ x).continuousAt).comp
            (continuous_const.add continuous_id))).continuousOn
      have hne0 : ∀ s ∈ Icc (-τ) τ, vecQ (γ (t₁ + s)).1 (γ (t₁ + s)).2 ≠ 0 := fun s hs h0 ↦ by
        have := (hball_B (hstay s hs)).2.1; rw [h0, abs_zero] at this; linarith
      rcases lt_or_gt_of_ne (hne0 0 ⟨neg_nonpos.mpr (le_of_lt hτ), le_of_lt hτ⟩) with hneg | hpos
      · right
        intro s hs
        have habs := (hball_B (hstay s hs)).2.1
        have hlt0 : vecQ (γ (t₁ + s)).1 (γ (t₁ + s)).2 < 0 := by
          by_contra hge
          have hpos' : 0 < vecQ (γ (t₁ + s)).1 (γ (t₁ + s)).2 :=
            lt_of_le_of_ne (not_lt.mp hge) (hne0 s hs).symm
          have h0mem : (0 : ℝ) ∈ (fun u ↦ vecQ (γ (t₁ + u)).1 (γ (t₁ + u)).2) '' Icc (-τ) τ :=
            hconn.Icc_subset ⟨0, ⟨neg_nonpos.mpr (le_of_lt hτ), le_of_lt hτ⟩, rfl⟩
              ⟨s, hs, rfl⟩ ⟨le_of_lt hneg, le_of_lt hpos'⟩
          rcases h0mem with ⟨u, hu, hu0⟩
          exact hne0 u hu hu0
        rw [abs_of_neg hlt0] at habs; linarith
      · left
        intro s hs
        have habs := (hball_B (hstay s hs)).2.1
        have hgt0 : 0 < vecQ (γ (t₁ + s)).1 (γ (t₁ + s)).2 := by
          by_contra hle
          have hneg' : vecQ (γ (t₁ + s)).1 (γ (t₁ + s)).2 < 0 :=
            lt_of_le_of_ne (not_lt.mp hle) (hne0 s hs)
          have h0mem : (0 : ℝ) ∈ (fun u ↦ vecQ (γ (t₁ + u)).1 (γ (t₁ + u)).2) '' Icc (-τ) τ :=
            hconn.Icc_subset ⟨s, hs, rfl⟩
              ⟨0, ⟨neg_nonpos.mpr (le_of_lt hτ), le_of_lt hτ⟩, rfl⟩ ⟨le_of_lt hneg', le_of_lt hpos⟩
          rcases h0mem with ⟨u, hu, hu0⟩
          exact hne0 u hu hu0
        rw [abs_of_pos hgt0] at habs; linarith
    have hdiff_y : |q₂.2 - (γ t₁).2| < cQ * τ := by
      have h1 : |q₂.2 - q₀.2| < η := lt_of_le_of_lt (le_max_right _ _) hq₂W
      have h2 : |(γ t₁).2 - q₀.2| < η := lt_of_le_of_lt (le_max_right _ _) ht₁
      have h3 : |q₂.2 - (γ t₁).2| ≤ |q₂.2 - q₀.2| + |(γ t₁).2 - q₀.2| := by
        simpa [abs_sub_comm] using abs_sub_le q₂.2 q₀.2 (γ t₁).2
      have h4 : η ≤ cQ * τ / 2 := min_le_right _ _
      linarith
    have hy_cont : ContinuousOn (fun s ↦ (γ (t₁ + s)).2) (Icc (-τ) τ) :=
      ((continuous_iff_continuousAt.mpr fun x ↦ (hγ x).continuousAt).comp
        (continuous_const.add continuous_id)).snd.continuousOn
    have hy_deriv : ∀ u : ℝ,
        HasDerivAt (fun s ↦ (γ (t₁ + s)).2) (vecQ (γ (t₁ + u)).1 (γ (t₁ + u)).2) u := fun u ↦
      (hasDerivAt_shift_right t₁ u (hγ (t₁ + u))).snd
    have hex_s : ∃ s ∈ Icc (-τ) τ, (γ (t₁ + s)).2 = q₂.2 := by
      rcases hQ_pos_or_neg with hpos | hneg
      · have hhi : (γ t₁).2 + cQ * τ ≤ (γ (t₁ + τ)).2 := by
          obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (γ (t₁ + u)).2)
            (fun u ↦ vecQ (γ (t₁ + u)).1 (γ (t₁ + u)).2) hτ
            (hy_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
            (fun u _ ↦ hy_deriv u)
          have hcQ' := hpos c ⟨by linarith [hc.1], le_of_lt hc.2⟩
          rw [sub_zero, eq_div_iff (ne_of_gt hτ), add_zero] at hceq
          nlinarith
        have hlo : (γ (t₁ + (-τ))).2 ≤ (γ t₁).2 - cQ * τ := by
          obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (γ (t₁ + u)).2)
            (fun u ↦ vecQ (γ (t₁ + u)).1 (γ (t₁ + u)).2) (neg_lt_zero.mpr hτ)
            (hy_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
            (fun u _ ↦ hy_deriv u)
          have hcQ' := hpos c ⟨le_of_lt hc.1, by linarith [hc.2]⟩
          rw [zero_sub, neg_neg, eq_div_iff (ne_of_gt hτ), add_zero] at hceq
          nlinarith
        have hmem : q₂.2 ∈ Icc ((γ (t₁ + (-τ))).2) ((γ (t₁ + τ)).2) := by
          rw [abs_lt] at hdiff_y; constructor <;> linarith
        exact intermediate_value_Icc (by linarith) hy_cont hmem
      · have hlo : (γ (t₁ + τ)).2 ≤ (γ t₁).2 - cQ * τ := by
          obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (γ (t₁ + u)).2)
            (fun u ↦ vecQ (γ (t₁ + u)).1 (γ (t₁ + u)).2) hτ
            (hy_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
            (fun u _ ↦ hy_deriv u)
          have hcQ' := hneg c ⟨by linarith [hc.1], le_of_lt hc.2⟩
          rw [sub_zero, eq_div_iff (ne_of_gt hτ), add_zero] at hceq
          nlinarith
        have hhi : (γ t₁).2 + cQ * τ ≤ (γ (t₁ + (-τ))).2 := by
          obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (γ (t₁ + u)).2)
            (fun u ↦ vecQ (γ (t₁ + u)).1 (γ (t₁ + u)).2) (neg_lt_zero.mpr hτ)
            (hy_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
            (fun u _ ↦ hy_deriv u)
          have hcQ' := hneg c ⟨le_of_lt hc.1, by linarith [hc.2]⟩
          rw [zero_sub, neg_neg, eq_div_iff (ne_of_gt hτ), add_zero] at hceq
          nlinarith
        have hmem : q₂.2 ∈ Icc ((γ (t₁ + τ)).2) ((γ (t₁ + (-τ))).2) := by
          rw [abs_lt] at hdiff_y; constructor <;> linarith
        exact intermediate_value_Icc' (by linarith) hy_cont hmem
    obtain ⟨s, hs, hsy⟩ := hex_s
    refine ⟨s, hs, ?_⟩
    apply Prod.ext _ hsy
    by_contra hxne
    have hball1 : γ (t₁ + s) ∈ ball q₀ r := hstay s hs
    have hball2 : q₂ ∈ ball q₀ r :=
      ball_subset_ball (le_trans (min_le_left _ _) (by linarith)) hq₂W
    have hseg : ∀ x ∈ uIcc (γ (t₁ + s)).1 q₂.1, (x, q₂.2) ∈ ball q₀ r := by
      intro x hx
      have hconv := convex_ball q₀ r
      have h1' : ((γ (t₁ + s)).1, q₂.2) ∈ ball q₀ r := by rw [← hsy]; exact hball1
      rcases le_total (γ (t₁ + s)).1 q₂.1 with hle | hge
      · rw [uIcc_of_le hle] at hx
        rcases eq_or_lt_of_le hle with hEq | hlt
        · have : x = q₂.1 := le_antisymm hx.2 (by linarith [hx.1]); subst this; exact hball2
        · let α := (x - (γ (t₁ + s)).1) / (q₂.1 - (γ (t₁ + s)).1)
          have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hle)
          have hα1 : 0 ≤ 1 - α := by
            rw [sub_nonneg, div_le_one (sub_pos.mpr hlt)]; linarith [hx.2]
          have hcomb := hconv h1' hball2 hα1 hα0 (by ring)
          convert hcomb using 1
          ext
          · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_add, α]
            field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
          · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add]; ring
      · rw [uIcc_of_ge hge] at hx
        rcases eq_or_lt_of_le hge with hEq | hlt
        · have : x = q₂.1 := le_antisymm (by linarith [hx.2]) hx.1; subst this; exact hball2
        · let α := (x - q₂.1) / ((γ (t₁ + s)).1 - q₂.1)
          have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hge)
          have hα1 : 0 ≤ 1 - α := by
            rw [sub_nonneg, div_le_one (sub_pos.mpr hlt)]; linarith [hx.2]
          have hcomb := hconv hball2 h1' hα1 hα0 (by ring)
          convert hcomb using 1
          ext
          · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_add, α]
            field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
          · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add]; ring
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun x ↦ quarticF x q₂.2)
        (fun x ↦ quarticFx x q₂.2) hlt
        (by unfold quarticF; fun_prop)
        (fun x _ ↦ hasDerivAt_quarticF_x x q₂.2)
      have hf1 : quarticF (γ (t₁ + s)).1 q₂.2 = 0 := by rw [← hsy]; exact hγS (t₁ + s)
      have hf2 : quarticF q₂.1 q₂.2 = 0 := hq₂S
      rw [hf1, hf2, sub_self, zero_div] at hceq
      exact (hball_B (hseg c (by
        rw [uIcc_of_le (le_of_lt hlt)]
        exact Ioo_subset_Icc_self hc))).1 hceq
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun x ↦ quarticF x q₂.2)
        (fun x ↦ quarticFx x q₂.2) hgt
        (by unfold quarticF; fun_prop)
        (fun x _ ↦ hasDerivAt_quarticF_x x q₂.2)
      have hf1 : quarticF (γ (t₁ + s)).1 q₂.2 = 0 := by rw [← hsy]; exact hγS (t₁ + s)
      have hf2 : quarticF q₂.1 q₂.2 = 0 := hq₂S
      rw [hf1, hf2, sub_self, zero_div] at hceq
      exact (hball_B (hseg c (by
        rw [uIcc_of_ge (le_of_lt hgt)]
        exact Ioo_subset_Icc_self hc))).1 hceq
  · have hPne : vecP q₀.1 q₀.2 ≠ 0 := by
      intro hP0
      rw [hP0, zero_mul, zero_add] at hcof
      exact hnsing ⟨hP0, (mul_eq_zero.mp hcof).resolve_right hfy⟩
    have hcont_fy : Continuous (fun p : ℝ × ℝ ↦ quarticFy p.1 p.2) := by
      unfold quarticFy; fun_prop
    have hcont_P : Continuous (fun p : ℝ × ℝ ↦ vecP p.1 p.2) := by
      unfold vecP; fun_prop
    have hcont_V : Continuous counterexampleV := continuous_counterexampleV
    let cP : ℝ := |vecP q₀.1 q₀.2| / 2
    have hcP : 0 < cP := by positivity
    let MV : ℝ := ‖counterexampleV q₀‖ + 1
    have hMV : 0 < MV := by positivity
    have hopen_B : IsOpen {p : ℝ × ℝ |
        quarticFy p.1 p.2 ≠ 0 ∧ cP < |vecP p.1 p.2| ∧ ‖counterexampleV p‖ < MV} :=
      (isOpen_ne.preimage hcont_fy).inter
        ((isOpen_Ioi.preimage hcont_P.abs).inter (isOpen_Iio.preimage hcont_V.norm))
    have hq₀_B : q₀ ∈ {p : ℝ × ℝ |
        quarticFy p.1 p.2 ≠ 0 ∧ cP < |vecP p.1 p.2| ∧ ‖counterexampleV p‖ < MV} := by
      refine ⟨hfy, ?_, ?_⟩
      · simp only [cP]; linarith [abs_pos.mpr hPne]
      · simp only [MV]; linarith
    obtain ⟨r, hr, hball_B⟩ := Metric.isOpen_iff.mp hopen_B q₀ hq₀_B
    let τ : ℝ := min (1 / 8) (r / (4 * MV))
    have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
    have hτ_lt : τ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let η : ℝ := min (r / 4) (cP * τ / 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    let W : Set (ℝ × ℝ) := ball q₀ η
    refine ⟨W, τ, isOpen_ball, mem_ball_self hη, hτ, hτ_lt, ?_⟩
    intro γ hγ hγS t₁ ht₁ q₂ ⟨hq₂W, hq₂S⟩
    have hstay : ∀ s ∈ Icc (-τ) τ, γ (t₁ + s) ∈ ball q₀ r := by
      intro s hs
      by_contra hnot
      have hdist_cont : Continuous (fun u : ℝ ↦ dist (γ (t₁ + u)) q₀) :=
        ((continuous_iff_continuousAt.mpr fun x ↦ (hγ x).continuousAt).comp
          (continuous_const.add continuous_id)).dist continuous_const
      have h0_lt : dist (γ (t₁ + 0)) q₀ < r / 2 := by
        rw [add_zero]
        exact lt_of_lt_of_le ht₁ (le_trans (min_le_left _ _) (by linarith))
      have hs_ge : r ≤ dist (γ (t₁ + s)) q₀ := not_lt.mp hnot
      let E : Set ℝ := {u ∈ uIcc 0 s | r / 2 ≤ dist (γ (t₁ + u)) q₀}
      have hE_comp : IsCompact E :=
        isCompact_uIcc.inter_right (isClosed_le continuous_const hdist_cont)
      have hE_ne : E.Nonempty := ⟨s, right_mem_uIcc, by linarith⟩
      obtain ⟨u₀, hu₀E, hu₀min⟩ := hE_comp.exists_isMinOn hE_ne continuous_abs.continuousOn
      have hinside : ∀ v ∈ uIcc 0 u₀, γ (t₁ + v) ∈ ball q₀ r := by
        intro v hv
        by_cases hveq : v = u₀
        · rw [hveq]
          by_contra hge
          rw [mem_ball] at hge
          have hgt : r / 2 < dist (γ (t₁ + u₀)) q₀ := by linarith [not_lt.mp hge]
          have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0] at hgt; linarith
          rcases lt_or_gt_of_ne hu₀_ne with hneg | hpos
          · have hmem : r / 2 ∈ Icc (dist (γ (t₁ + 0)) q₀) (dist (γ (t₁ + u₀)) q₀) :=
              ⟨le_of_lt h0_lt, le_of_lt hgt⟩
            obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc' (le_of_lt hneg)
              hdist_cont.continuousOn (by simpa using hmem)
            have hwE : w ∈ E :=
              ⟨(uIcc_subset_uIcc left_mem_uIcc hu₀E.1)
                (by rw [uIcc_of_ge (le_of_lt hneg)]; exact hw), le_of_eq hweq.symm⟩
            have hmin : |u₀| ≤ |w| := hu₀min hwE
            have hw_ne : w ≠ u₀ := fun h ↦ by rw [h] at hweq; linarith
            have : |w| < |u₀| := by
              rw [abs_of_nonpos hw.2, abs_of_neg hneg]
              linarith [lt_of_le_of_ne hw.1 hw_ne.symm]
            linarith
          · have hmem : r / 2 ∈ Icc (dist (γ (t₁ + 0)) q₀) (dist (γ (t₁ + u₀)) q₀) :=
              ⟨le_of_lt h0_lt, le_of_lt hgt⟩
            obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc (le_of_lt hpos)
              hdist_cont.continuousOn hmem
            have hwE : w ∈ E :=
              ⟨(uIcc_subset_uIcc left_mem_uIcc hu₀E.1)
                (by rw [uIcc_of_le (le_of_lt hpos)]; exact hw), le_of_eq hweq.symm⟩
            have hmin : |u₀| ≤ |w| := hu₀min hwE
            have hw_ne : w ≠ u₀ := fun h ↦ by rw [h] at hweq; linarith
            have : |w| < |u₀| := by
              rw [abs_of_nonneg hw.1, abs_of_pos hpos]; linarith [lt_of_le_of_ne hw.2 hw_ne]
            linarith
        · have hv_lt : |v| < |u₀| := by
            rcases le_total 0 u₀ with h0u | hu0
            · rw [uIcc_of_le h0u] at hv
              rw [abs_of_nonneg hv.1, abs_of_nonneg h0u]
              exact lt_of_le_of_ne hv.2 hveq
            · rw [uIcc_of_ge hu0] at hv
              rw [abs_of_nonpos hv.2, abs_of_nonpos hu0]
              linarith [lt_of_le_of_ne hv.1 (Ne.symm hveq)]
          have hv_notE : v ∉ E := fun hvE ↦ not_le_of_gt hv_lt (hu₀min hvE)
          have hv_uIcc : v ∈ uIcc 0 s := uIcc_subset_uIcc left_mem_uIcc hu₀E.1 hv
          have hv_lt_half : dist (γ (t₁ + v)) q₀ < r / 2 := by
            by_contra hge; exact hv_notE ⟨hv_uIcc, not_lt.mp hge⟩
          exact lt_trans hv_lt_half (by linarith)
      have hmvt : ‖γ (t₁ + u₀) - γ (t₁ + 0)‖ ≤ MV * ‖u₀ - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 u₀)
          (f := fun u ↦ γ (t₁ + u)) (f' := fun u ↦ counterexampleV (γ (t₁ + u)))
          (fun u _ ↦ (hasDerivAt_shift_right t₁ u (hγ (t₁ + u))).hasDerivWithinAt)
          (fun u hu ↦ le_of_lt (hball_B (hinside u hu)).2.2)
          (convex_uIcc 0 u₀) left_mem_uIcc right_mem_uIcc
      have hu₀_le : |u₀| ≤ τ := by
        have h1 : u₀ ∈ uIcc 0 s := hu₀E.1
        rcases le_total 0 s with h0s | hs0
        · rw [uIcc_of_le h0s] at h1
          rw [abs_of_nonneg h1.1]; exact le_trans h1.2 hs.2
        · rw [uIcc_of_ge hs0] at h1
          rw [abs_of_nonpos h1.2]; linarith [h1.1, hs.1]
      have hMVτ : MV * τ ≤ r / 4 := by
        calc MV * τ ≤ MV * (r / (4 * MV)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hMV)
          _ = r / 4 := by field_simp [ne_of_gt hMV]
      have hdist_u₀ : dist (γ (t₁ + u₀)) q₀ < r / 2 := by
        calc dist (γ (t₁ + u₀)) q₀
            ≤ dist (γ (t₁ + u₀)) (γ t₁) + dist (γ t₁) q₀ := dist_triangle _ _ _
          _ = ‖γ (t₁ + u₀) - γ (t₁ + 0)‖ + dist (γ t₁) q₀ := by rw [add_zero, dist_eq_norm]
          _ ≤ MV * |u₀| + dist (γ t₁) q₀ := by
              have hnorm : ‖u₀ - 0‖ = |u₀| := by simp
              rw [hnorm] at hmvt
              linarith
          _ ≤ MV * τ + dist (γ t₁) q₀ := by nlinarith
          _ < r / 4 + r / 4 := add_lt_add_of_le_of_lt hMVτ
              (lt_of_lt_of_le ht₁ (min_le_left _ _))
          _ = r / 2 := by ring
      linarith [hu₀E.2]
    have hP_pos_or_neg :
        (∀ s ∈ Icc (-τ) τ, cP < vecP (γ (t₁ + s)).1 (γ (t₁ + s)).2) ∨
        (∀ s ∈ Icc (-τ) τ, vecP (γ (t₁ + s)).1 (γ (t₁ + s)).2 < -cP) := by
      have hconn : IsPreconnected ((fun s ↦ vecP (γ (t₁ + s)).1 (γ (t₁ + s)).2) '' Icc (-τ) τ) :=
        isPreconnected_Icc.image _ (hcont_P.comp
          ((continuous_iff_continuousAt.mpr fun x ↦ (hγ x).continuousAt).comp
            (continuous_const.add continuous_id))).continuousOn
      have hne0 : ∀ s ∈ Icc (-τ) τ, vecP (γ (t₁ + s)).1 (γ (t₁ + s)).2 ≠ 0 := fun s hs h0 ↦ by
        have := (hball_B (hstay s hs)).2.1; rw [h0, abs_zero] at this; linarith
      rcases lt_or_gt_of_ne (hne0 0 ⟨neg_nonpos.mpr (le_of_lt hτ), le_of_lt hτ⟩) with hneg | hpos
      · right
        intro s hs
        have habs := (hball_B (hstay s hs)).2.1
        have hlt0 : vecP (γ (t₁ + s)).1 (γ (t₁ + s)).2 < 0 := by
          by_contra hge
          have hpos' : 0 < vecP (γ (t₁ + s)).1 (γ (t₁ + s)).2 :=
            lt_of_le_of_ne (not_lt.mp hge) (hne0 s hs).symm
          have h0mem : (0 : ℝ) ∈ (fun u ↦ vecP (γ (t₁ + u)).1 (γ (t₁ + u)).2) '' Icc (-τ) τ :=
            hconn.Icc_subset ⟨0, ⟨neg_nonpos.mpr (le_of_lt hτ), le_of_lt hτ⟩, rfl⟩
              ⟨s, hs, rfl⟩ ⟨le_of_lt hneg, le_of_lt hpos'⟩
          rcases h0mem with ⟨u, hu, hu0⟩
          exact hne0 u hu hu0
        rw [abs_of_neg hlt0] at habs; linarith
      · left
        intro s hs
        have habs := (hball_B (hstay s hs)).2.1
        have hgt0 : 0 < vecP (γ (t₁ + s)).1 (γ (t₁ + s)).2 := by
          by_contra hle
          have hneg' : vecP (γ (t₁ + s)).1 (γ (t₁ + s)).2 < 0 :=
            lt_of_le_of_ne (not_lt.mp hle) (hne0 s hs)
          have h0mem : (0 : ℝ) ∈ (fun u ↦ vecP (γ (t₁ + u)).1 (γ (t₁ + u)).2) '' Icc (-τ) τ :=
            hconn.Icc_subset ⟨s, hs, rfl⟩
              ⟨0, ⟨neg_nonpos.mpr (le_of_lt hτ), le_of_lt hτ⟩, rfl⟩ ⟨le_of_lt hneg', le_of_lt hpos⟩
          rcases h0mem with ⟨u, hu, hu0⟩
          exact hne0 u hu hu0
        rw [abs_of_pos hgt0] at habs; linarith
    have hdiff_x : |q₂.1 - (γ t₁).1| < cP * τ := by
      have h1 : |q₂.1 - q₀.1| < η := lt_of_le_of_lt (le_max_left _ _) hq₂W
      have h2 : |(γ t₁).1 - q₀.1| < η := lt_of_le_of_lt (le_max_left _ _) ht₁
      have h3 : |q₂.1 - (γ t₁).1| ≤ |q₂.1 - q₀.1| + |(γ t₁).1 - q₀.1| := by
        simpa [abs_sub_comm] using abs_sub_le q₂.1 q₀.1 (γ t₁).1
      have h4 : η ≤ cP * τ / 2 := min_le_right _ _
      linarith
    have hx_cont : ContinuousOn (fun s ↦ (γ (t₁ + s)).1) (Icc (-τ) τ) :=
      ((continuous_iff_continuousAt.mpr fun x ↦ (hγ x).continuousAt).comp
        (continuous_const.add continuous_id)).fst.continuousOn
    have hx_deriv : ∀ u : ℝ,
        HasDerivAt (fun s ↦ (γ (t₁ + s)).1) (vecP (γ (t₁ + u)).1 (γ (t₁ + u)).2) u := fun u ↦
      (hasDerivAt_shift_right t₁ u (hγ (t₁ + u))).fst
    have hex_s : ∃ s ∈ Icc (-τ) τ, (γ (t₁ + s)).1 = q₂.1 := by
      rcases hP_pos_or_neg with hpos | hneg
      · have hhi : (γ t₁).1 + cP * τ ≤ (γ (t₁ + τ)).1 := by
          obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (γ (t₁ + u)).1)
            (fun u ↦ vecP (γ (t₁ + u)).1 (γ (t₁ + u)).2) hτ
            (hx_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
            (fun u _ ↦ hx_deriv u)
          have hcP' := hpos c ⟨by linarith [hc.1], le_of_lt hc.2⟩
          rw [sub_zero, eq_div_iff (ne_of_gt hτ), add_zero] at hceq
          nlinarith
        have hlo : (γ (t₁ + (-τ))).1 ≤ (γ t₁).1 - cP * τ := by
          obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (γ (t₁ + u)).1)
            (fun u ↦ vecP (γ (t₁ + u)).1 (γ (t₁ + u)).2) (neg_lt_zero.mpr hτ)
            (hx_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
            (fun u _ ↦ hx_deriv u)
          have hcP' := hpos c ⟨le_of_lt hc.1, by linarith [hc.2]⟩
          rw [zero_sub, neg_neg, eq_div_iff (ne_of_gt hτ), add_zero] at hceq
          nlinarith
        have hmem : q₂.1 ∈ Icc ((γ (t₁ + (-τ))).1) ((γ (t₁ + τ)).1) := by
          rw [abs_lt] at hdiff_x; constructor <;> linarith
        exact intermediate_value_Icc (by linarith) hx_cont hmem
      · have hlo : (γ (t₁ + τ)).1 ≤ (γ t₁).1 - cP * τ := by
          obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (γ (t₁ + u)).1)
            (fun u ↦ vecP (γ (t₁ + u)).1 (γ (t₁ + u)).2) hτ
            (hx_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
            (fun u _ ↦ hx_deriv u)
          have hcP' := hneg c ⟨by linarith [hc.1], le_of_lt hc.2⟩
          rw [sub_zero, eq_div_iff (ne_of_gt hτ), add_zero] at hceq
          nlinarith
        have hhi : (γ t₁).1 + cP * τ ≤ (γ (t₁ + (-τ))).1 := by
          obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (γ (t₁ + u)).1)
            (fun u ↦ vecP (γ (t₁ + u)).1 (γ (t₁ + u)).2) (neg_lt_zero.mpr hτ)
            (hx_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
            (fun u _ ↦ hx_deriv u)
          have hcP' := hneg c ⟨le_of_lt hc.1, by linarith [hc.2]⟩
          rw [zero_sub, neg_neg, eq_div_iff (ne_of_gt hτ), add_zero] at hceq
          nlinarith
        have hmem : q₂.1 ∈ Icc ((γ (t₁ + τ)).1) ((γ (t₁ + (-τ))).1) := by
          rw [abs_lt] at hdiff_x; constructor <;> linarith
        exact intermediate_value_Icc' (by linarith) hx_cont hmem
    obtain ⟨s, hs, hsx⟩ := hex_s
    refine ⟨s, hs, ?_⟩
    apply Prod.ext hsx
    by_contra hyne
    have hball1 : γ (t₁ + s) ∈ ball q₀ r := hstay s hs
    have hball2 : q₂ ∈ ball q₀ r :=
      ball_subset_ball (le_trans (min_le_left _ _) (by linarith)) hq₂W
    have hseg : ∀ y ∈ uIcc (γ (t₁ + s)).2 q₂.2, (q₂.1, y) ∈ ball q₀ r := by
      intro y hy
      have hconv := convex_ball q₀ r
      have h1' : (q₂.1, (γ (t₁ + s)).2) ∈ ball q₀ r := by rw [← hsx]; exact hball1
      rcases le_total (γ (t₁ + s)).2 q₂.2 with hle | hge
      · rw [uIcc_of_le hle] at hy
        rcases eq_or_lt_of_le hle with hEq | hlt
        · have : y = q₂.2 := le_antisymm hy.2 (by linarith [hy.1]); subst this; exact hball2
        · let α := (y - (γ (t₁ + s)).2) / (q₂.2 - (γ (t₁ + s)).2)
          have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hle)
          have hα1 : 0 ≤ 1 - α := by
            rw [sub_nonneg, div_le_one (sub_pos.mpr hlt)]; linarith [hy.2]
          have hcomb := hconv h1' hball2 hα1 hα0 (by ring)
          convert hcomb using 1
          ext
          · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_add]; ring
          · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add, α]
            field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
      · rw [uIcc_of_ge hge] at hy
        rcases eq_or_lt_of_le hge with hEq | hlt
        · have : y = q₂.2 := le_antisymm (by linarith [hy.2]) hy.1; subst this; exact hball2
        · let α := (y - q₂.2) / ((γ (t₁ + s)).2 - q₂.2)
          have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hge)
          have hα1 : 0 ≤ 1 - α := by
            rw [sub_nonneg, div_le_one (sub_pos.mpr hlt)]; linarith [hy.2]
          have hcomb := hconv hball2 h1' hα1 hα0 (by ring)
          convert hcomb using 1
          ext
          · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_add]; ring
          · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add, α]
            field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
    rcases lt_or_gt_of_ne hyne with hlt | hgt
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun y ↦ quarticF q₂.1 y)
        (fun y ↦ quarticFy q₂.1 y) hlt
        (by unfold quarticF; fun_prop)
        (fun y _ ↦ hasDerivAt_quarticF_y q₂.1 y)
      have hf1 : quarticF q₂.1 (γ (t₁ + s)).2 = 0 := by rw [← hsx]; exact hγS (t₁ + s)
      have hf2 : quarticF q₂.1 q₂.2 = 0 := hq₂S
      rw [hf1, hf2, sub_self, zero_div] at hceq
      exact (hball_B (hseg c (by
        rw [uIcc_of_le (le_of_lt hlt)]
        exact Ioo_subset_Icc_self hc))).1 hceq
    · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun y ↦ quarticF q₂.1 y)
        (fun y ↦ quarticFy q₂.1 y) hgt
        (by unfold quarticF; fun_prop)
        (fun y _ ↦ hasDerivAt_quarticF_y q₂.1 y)
      have hf1 : quarticF q₂.1 (γ (t₁ + s)).2 = 0 := by rw [← hsx]; exact hγS (t₁ + s)
      have hf2 : quarticF q₂.1 q₂.2 = 0 := hq₂S
      rw [hf1, hf2, sub_self, zero_div] at hceq
      exact (hball_B (hseg c (by
        rw [uIcc_of_ge (le_of_lt hgt)]
        exact Ioo_subset_Icc_self hc))).1 hceq

/-- Every global orbit `γ` on `quarticRealSet` is a genuine `C¹` periodic orbit of minimal
period `T > 0`, AND `Set.range γ` is open in `quarticRealSet` (i.e. `∃ V, IsOpen V ∧
V ∩ quarticRealSet = Set.range γ`). -/
lemma periodicOrbit_and_open_nbhd_on_quartic (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ quarticRealSet) :
    ∃ (T : ℝ) (γ : ℝ → ℝ × ℝ) (V : Set (ℝ × ℝ)),
      γ 0 = p₀ ∧
      (∀ t, γ t ∈ quarticRealSet) ∧
      counterexampleVF.IsPeriodicOrbit T γ ∧
      IsOpen V ∧ Set.range γ ⊆ V ∧ V ∩ quarticRealSet = Set.range γ := by
  classical
  obtain ⟨γ, hγ0, hγD, hγS⟩ := exists_global_orbit_on_quartic p₀ hp₀
  obtain ⟨q₀, hq₀S, φ, hφ_mono, hφ_lim⟩ :=
    quartic_real_compact.tendsto_subseq (x := fun n : ℕ ↦ γ (n : ℝ)) (fun n ↦ hγS n)
  obtain ⟨W, τ, hW_open, hq₀W, hτ_pos, hτ_lt, hcross⟩ := local_box_orbit_crossing q₀ hq₀S
  have hevW : ∀ᶠ k in Filter.atTop, γ (φ k : ℝ) ∈ W := hφ_lim.eventually (hW_open.mem_nhds hq₀W)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hevW
  have hk1 : γ (φ k₀ : ℝ) ∈ W := hk₀ k₀ le_rfl
  have hk2 : γ (φ (k₀ + 1) : ℝ) ∈ W := hk₀ (k₀ + 1) (Nat.le_succ k₀)
  obtain ⟨s, hs, hseq⟩ := hcross γ hγD hγS (φ k₀ : ℝ) hk1 (γ (φ (k₀ + 1) : ℝ))
    ⟨hk2, hγS (φ (k₀ + 1) : ℝ)⟩
  have hstep_ge : (1 : ℝ) ≤ (φ (k₀ + 1) : ℝ) - (φ k₀ : ℝ) := by
    have hlt : φ k₀ < φ (k₀ + 1) := hφ_mono (Nat.lt_succ_self k₀)
    have h1 : 1 ≤ φ (k₀ + 1) - φ k₀ := Nat.sub_pos_of_lt hlt
    have h2 : ((φ (k₀ + 1) - φ k₀ : ℕ) : ℝ) = (φ (k₀ + 1) : ℝ) - (φ k₀ : ℝ) :=
      Nat.cast_sub (le_of_lt hlt)
    rw [← h2]
    exact_mod_cast h1
  let T₀ : ℝ := (φ (k₀ + 1) : ℝ) - ((φ k₀ : ℝ) + s)
  have hT₀_pos : 0 < T₀ := by linarith [hs.2]
  have hper₀ : ∀ t, γ (t + T₀) = γ t := by
    have h1 : ∀ t, HasDerivAt (fun u ↦ γ (u + T₀)) (counterexampleV (γ (t + T₀))) t := fun t ↦
      hasDerivAt_shift_left T₀ t (hγD (t + T₀))
    have heq : γ ((φ k₀ + s) + T₀) = γ (φ k₀ + s) := by
      have : (φ k₀ : ℝ) + s + T₀ = (φ (k₀ + 1) : ℝ) := by simp [T₀]
      rw [this, hseq]
    exact global_ode_unique h1 hγD heq
  have hnsing0 : counterexampleV (γ 0) ≠ 0 := by
    intro h0
    have hP0 : vecP (γ 0).1 (γ 0).2 = 0 := congr_arg Prod.fst h0
    have hQ0 : vecQ (γ 0).1 (γ 0).2 = 0 := congr_arg Prod.snd h0
    exact prop_6_2_no_real_singularity_on_quartic (γ 0).1 (γ 0).2 (hγS 0) ⟨hP0, hQ0⟩
  have hloc_inj : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t ∈ Ioo 0 ε₀, γ t ≠ γ 0 := by
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ • (γ t - γ 0)) (nhdsWithin 0 {0}ᶜ)
        (nhds (counterexampleV (γ 0))) := (hasDerivAt_iff_tendsto_slope.mp (hγD 0))
    have hne_ev := hlim.eventually (isOpen_ne.mem_nhds hnsing0)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hne_ev
    obtain ⟨ε₀, hε₀, hmem⟩ := hne_ev
    refine ⟨ε₀, hε₀, fun t ht hEq ↦ ?_⟩
    have ht_ball : t ∈ ball (0 : ℝ) ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    have h0 : (t - 0)⁻¹ • (γ t - γ 0) ≠ 0 := hmem ⟨ht_ball, ne_of_gt ht.1⟩
    rw [hEq, sub_self, smul_zero] at h0
    exact h0 rfl
  obtain ⟨ε₀, hε₀, hne_small⟩ := hloc_inj
  let Pset : Set ℝ := {t : ℝ | 0 < t ∧ γ t = γ 0}
  have hP_ne : Pset.Nonempty := ⟨T₀, hT₀_pos, by simpa using hper₀ 0⟩
  have hP_bdd : BddBelow Pset := ⟨ε₀, fun t ht ↦ by
    by_contra hlt; exact hne_small t ⟨ht.1, not_le.mp hlt⟩ ht.2⟩
  let T : ℝ := sInf Pset
  have hT_ge : ε₀ ≤ T := le_csInf hP_ne fun t ht ↦ by
    by_contra hlt; exact hne_small t ⟨ht.1, not_le.mp hlt⟩ ht.2
  have hT_pos : 0 < T := lt_of_lt_of_le hε₀ hT_ge
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγD t).continuousAt
  have hγT : γ T = γ 0 := by
    have hcl : IsClosed {t : ℝ | γ t = γ 0} := isClosed_eq hγ_cont continuous_const
    have hmem_cl : T ∈ closure Pset := csInf_mem_closure hP_ne hP_bdd
    exact hcl.closure_subset (closure_mono (fun _ ht ↦ ht.2) hmem_cl)
  have hperT : ∀ t, γ (t + T) = γ t := by
    have h1 : ∀ t, HasDerivAt (fun u ↦ γ (u + T)) (counterexampleV (γ (t + T))) t := fun t ↦
      hasDerivAt_shift_left T t (hγD (t + T))
    exact global_ode_unique (t₀ := 0) h1 hγD (by simpa using hγT)
  have hminT : ∀ s ∈ Ioo 0 T, γ s ≠ γ 0 := fun s hs hEq ↦
    not_le_of_gt hs.2 (csInf_le hP_bdd ⟨hs.1, hEq⟩)
  let W_of (q : ℝ × ℝ) : Set (ℝ × ℝ) :=
    if hq : q ∈ quarticRealSet then Classical.choose (local_box_orbit_crossing q hq) else ∅
  have hW_open' : ∀ q ∈ Set.range γ, IsOpen (W_of q) := by
    rintro q ⟨t, rfl⟩
    simp only [W_of, hγS t, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec
      (local_box_orbit_crossing (γ t) (hγS t)))).1
  have hW_mem' : ∀ q ∈ Set.range γ, q ∈ W_of q := by
    rintro q ⟨t, rfl⟩
    simp only [W_of, hγS t, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec
      (local_box_orbit_crossing (γ t) (hγS t)))).2.1
  have hW_sub' : ∀ q ∈ Set.range γ, W_of q ∩ quarticRealSet ⊆ Set.range γ := by
    rintro q ⟨t₁, rfl⟩ q₂ hq₂
    simp only [W_of, hγS t₁, ↓reduceDIte] at hq₂
    have hspec := Classical.choose_spec (Classical.choose_spec
      (local_box_orbit_crossing (γ t₁) (hγS t₁)))
    obtain ⟨s, _, hseq⟩ := hspec.2.2.2.2 γ hγD hγS t₁ hspec.2.1 q₂ hq₂
    exact ⟨t₁ + s, hseq⟩
  let V : Set (ℝ × ℝ) := ⋃ q ∈ Set.range γ, W_of q
  refine ⟨T, γ, V, hγ0, hγS, ?_, ?_, ?_, ?_⟩
  · refine ⟨hT_pos, ?_, ?_, hperT, hminT⟩
    · intro t; rw [counterexampleVF_evalAt]; exact (hγD t).fst
    · intro t; rw [counterexampleVF_evalAt]; exact (hγD t).snd
  · exact isOpen_biUnion hW_open'
  · intro q hq; exact mem_biUnion hq (hW_mem' q hq)
  · apply Subset.antisymm
    · intro q ⟨hqV, hqS⟩
      rcases mem_iUnion₂.mp hqV with ⟨q₁, hq₁, hqW⟩
      exact hW_sub' q₁ hq₁ ⟨hqW, hqS⟩
    · intro q hq
      exact ⟨mem_biUnion hq (hW_mem' q hq), by rcases hq with ⟨t, rfl⟩; exact hγS t⟩

/-! ## 4. Isolation (`IsLimitCycle`) via Integrating Factor + `H1Scaled` / `H2Scaled` -/

/-- Any `C¹` periodic orbit `γ'` on which `H1Scaled > 0` has `∫_0^{T'} K(γ') > 0`. -/
private lemma floquet_pos_of_H1_pos {T' : ℝ} {γ' : ℝ → ℝ × ℝ}
    (hper : counterexampleVF.IsPeriodicOrbit T' γ')
    (hH1 : ∀ t, 0 < H1Scaled (γ' t).1 (γ' t).2) :
    0 < ∫ t in (0 : ℝ)..T', cofactorK (γ' t).1 (γ' t).2 := by
  rcases hper with ⟨hT', hx', hy', hperT', _⟩
  have hx : ∀ t ∈ uIcc 0 T', HasDerivAt (fun s ↦ (γ' s).1) (vecP (γ' t).1 (γ' t).2) t :=
    fun t _ ↦ by simpa [counterexampleVF_evalAt, counterexampleV] using hx' t
  have hy : ∀ t ∈ uIcc 0 T', HasDerivAt (fun s ↦ (γ' s).2) (vecQ (γ' t).1 (γ' t).2) t :=
    fun t _ ↦ by simpa [counterexampleVF_evalAt, counterexampleV] using hy' t
  have hcont_x : ContinuousOn (fun s ↦ (γ' s).1) (uIcc 0 T') :=
    fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  have hcont_y : ContinuousOn (fun s ↦ (γ' s).2) (uIcc 0 T') :=
    fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ uIcc 0 T',
      HasDerivAt (fun s ↦ g1Scaled (γ' s).1 (γ' s).2)
        (H1Scaled (γ' t).1 (γ' t).2 - 32000 * cofactorK (γ' t).1 (γ' t).2) t := by
    intro t ht
    have hxt := hx t ht
    have hyt := hy t ht
    unfold g1Scaled H1Scaled
    convert
      ((((((((((hxt.pow 3).const_mul (-2713)).add
        (((hxt.pow 2).const_mul 678).mul hyt)).sub
        ((hxt.pow 2).const_mul 15081)).sub
        ((hxt.const_mul 18).mul (hyt.pow 2))).add
        ((hxt.const_mul 2399).mul hyt)).sub
        (hxt.const_mul 6176)).add
        ((hyt.pow 3).const_mul 111)).add
        ((hyt.pow 2).const_mul 2186)).add
        (hyt.const_mul 1537)) using 1
    simp only [Pi.pow_apply]
    ring
  have hint_diff : IntervalIntegrable
      (fun t ↦ H1Scaled (γ' t).1 (γ' t).2 - 32000 * cofactorK (γ' t).1 (γ' t).2)
      MeasureTheory.volume 0 T' := by
    apply ContinuousOn.intervalIntegrable
    unfold H1Scaled cofactorK vecP vecQ; fun_prop (disch := assumption)
  have hint_H1 : IntervalIntegrable (fun t ↦ H1Scaled (γ' t).1 (γ' t).2)
      MeasureTheory.volume 0 T' := by
    apply ContinuousOn.intervalIntegrable
    unfold H1Scaled cofactorK vecP vecQ; fun_prop (disch := assumption)
  have hint_K : IntervalIntegrable (fun t ↦ 32000 * cofactorK (γ' t).1 (γ' t).2)
      MeasureTheory.volume 0 T' := by
    apply ContinuousOn.intervalIntegrable
    unfold cofactorK; fun_prop (disch := assumption)
  have hper0 : γ' T' = γ' 0 := by have h := hperT' 0; rwa [zero_add] at h
  have hftc : ∫ t in (0 : ℝ)..T',
      (H1Scaled (γ' t).1 (γ' t).2 - 32000 * cofactorK (γ' t).1 (γ' t).2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_diff, hper0, sub_self]
  have heq : 32000 * ∫ t in (0 : ℝ)..T', cofactorK (γ' t).1 (γ' t).2 =
      ∫ t in (0 : ℝ)..T', H1Scaled (γ' t).1 (γ' t).2 := by
    have hsub := intervalIntegral.integral_sub hint_H1 hint_K
    rw [hftc] at hsub
    have hcm := intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := T')
      (μ := MeasureTheory.volume) (32000 : ℝ) (fun t ↦ cofactorK (γ' t).1 (γ' t).2)
    linarith
  have hpos_H1 : 0 < ∫ t in (0 : ℝ)..T', H1Scaled (γ' t).1 (γ' t).2 := by
    apply intervalIntegral.integral_pos hT'
    · unfold H1Scaled cofactorK vecP vecQ
      rw [← uIcc_of_le (le_of_lt hT')]; fun_prop (disch := assumption)
    · intro t _; exact le_of_lt (hH1 t)
    · exact ⟨0, ⟨le_rfl, le_of_lt hT'⟩, hH1 0⟩
  linarith

/-- Any `C¹` periodic orbit `γ'` on which `H2Scaled > 0` has `∫_0^{T'} K(γ') > 0`. -/
private lemma floquet_pos_of_H2_pos {T' : ℝ} {γ' : ℝ → ℝ × ℝ}
    (hper : counterexampleVF.IsPeriodicOrbit T' γ')
    (hH2 : ∀ t, 0 < H2Scaled (γ' t).1 (γ' t).2) :
    0 < ∫ t in (0 : ℝ)..T', cofactorK (γ' t).1 (γ' t).2 := by
  rcases hper with ⟨hT', hx', hy', hperT', _⟩
  have hx : ∀ t ∈ uIcc 0 T', HasDerivAt (fun s ↦ (γ' s).1) (vecP (γ' t).1 (γ' t).2) t :=
    fun t _ ↦ by simpa [counterexampleVF_evalAt, counterexampleV] using hx' t
  have hy : ∀ t ∈ uIcc 0 T', HasDerivAt (fun s ↦ (γ' s).2) (vecQ (γ' t).1 (γ' t).2) t :=
    fun t _ ↦ by simpa [counterexampleVF_evalAt, counterexampleV] using hy' t
  have hcont_x : ContinuousOn (fun s ↦ (γ' s).1) (uIcc 0 T') :=
    fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  have hcont_y : ContinuousOn (fun s ↦ (γ' s).2) (uIcc 0 T') :=
    fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ uIcc 0 T',
      HasDerivAt (fun s ↦ g2Scaled (γ' s).1 (γ' s).2)
        (H2Scaled (γ' t).1 (γ' t).2 - 3200 * cofactorK (γ' t).1 (γ' t).2) t := by
    intro t ht
    have hxt := hx t ht
    have hyt := hy t ht
    unfold g2Scaled H2Scaled
    convert
      ((((((hxt.pow 2).const_mul 762).add
        ((hxt.const_mul 77).mul hyt)).add
        (hxt.const_mul 879)).sub
        ((hyt.pow 2).const_mul 510)).sub
        (hyt.const_mul 142)) using 1
    ring
  have hint_diff : IntervalIntegrable
      (fun t ↦ H2Scaled (γ' t).1 (γ' t).2 - 3200 * cofactorK (γ' t).1 (γ' t).2)
      MeasureTheory.volume 0 T' := by
    apply ContinuousOn.intervalIntegrable
    unfold H2Scaled cofactorK vecP vecQ; fun_prop (disch := assumption)
  have hint_H2 : IntervalIntegrable (fun t ↦ H2Scaled (γ' t).1 (γ' t).2)
      MeasureTheory.volume 0 T' := by
    apply ContinuousOn.intervalIntegrable
    unfold H2Scaled cofactorK vecP vecQ; fun_prop (disch := assumption)
  have hint_K : IntervalIntegrable (fun t ↦ 3200 * cofactorK (γ' t).1 (γ' t).2)
      MeasureTheory.volume 0 T' := by
    apply ContinuousOn.intervalIntegrable
    unfold cofactorK; fun_prop (disch := assumption)
  have hper0 : γ' T' = γ' 0 := by have h := hperT' 0; rwa [zero_add] at h
  have hftc : ∫ t in (0 : ℝ)..T',
      (H2Scaled (γ' t).1 (γ' t).2 - 3200 * cofactorK (γ' t).1 (γ' t).2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_diff, hper0, sub_self]
  have heq : 3200 * ∫ t in (0 : ℝ)..T', cofactorK (γ' t).1 (γ' t).2 =
      ∫ t in (0 : ℝ)..T', H2Scaled (γ' t).1 (γ' t).2 := by
    have hsub := intervalIntegral.integral_sub hint_H2 hint_K
    rw [hftc] at hsub
    have hcm := intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := T')
      (μ := MeasureTheory.volume) (3200 : ℝ) (fun t ↦ cofactorK (γ' t).1 (γ' t).2)
    linarith
  have hpos_H2 : 0 < ∫ t in (0 : ℝ)..T', H2Scaled (γ' t).1 (γ' t).2 := by
    apply intervalIntegral.integral_pos hT'
    · unfold H2Scaled cofactorK vecP vecQ
      rw [← uIcc_of_le (le_of_lt hT')]; fun_prop (disch := assumption)
    · intro t _; exact le_of_lt (hH2 t)
    · exact ⟨0, ⟨le_rfl, le_of_lt hT'⟩, hH2 0⟩
  linarith

/-- Any periodic orbit `γ'` with `∫_0^{T'} K(γ') > 0` must lie on `quarticRealSet`. -/
private lemma mem_quarticRealSet_of_floquet_pos {T' : ℝ} {γ' : ℝ → ℝ × ℝ}
    (hper : counterexampleVF.IsPeriodicOrbit T' γ')
    (hpos : 0 < ∫ t in (0 : ℝ)..T', cofactorK (γ' t).1 (γ' t).2) :
    γ' 0 ∈ quarticRealSet := by
  rcases hper with ⟨hT', hx', hy', hperT', _⟩
  have hγD : ∀ t, HasDerivAt γ' (counterexampleV (γ' t)) t := fun t ↦ by
    have h1 := hx' t; have h2 := hy' t
    rw [counterexampleVF_evalAt] at h1 h2
    exact h1.prodMk h2
  have hinv := quarticF_along_orbit_eq (a := 0) (b := T') (t₀ := 0)
    ⟨le_rfl, le_of_lt hT'⟩ (fun t _ ↦ (hγD t).hasDerivWithinAt) T' ⟨le_of_lt hT', le_rfl⟩
  have hper0 : γ' T' = γ' 0 := by have h := hperT' 0; rwa [zero_add] at h
  rw [hper0] at hinv
  have hexp_ne : Real.exp (∫ t in (0 : ℝ)..T', cofactorK (γ' t).1 (γ' t).2) - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr hpos))
  have hmul : quarticF (γ' 0).1 (γ' 0).2 *
      (Real.exp (∫ t in (0 : ℝ)..T', cofactorK (γ' t).1 (γ' t).2) - 1) = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_right hexp_ne

/-- Polynomial cofactor identity in `MvPolynomial (Fin 2) ℝ`. -/
private lemma quarticFMv_cofactor_mv :
    let K : MvPolynomial (Fin 2) ℝ := cofactorK (MvPolynomial.X 0) (MvPolynomial.X 1)
    quarticFMv ≠ 0 ∧
    counterexampleVF.P * MvPolynomial.pderiv 0 quarticFMv +
      counterexampleVF.Q * MvPolynomial.pderiv 1 quarticFMv = K * quarticFMv := by
  intro K
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 := congr_arg (MvPolynomial.eval ![(0 : ℝ), 0]) h0
    simp [quarticFMv, quarticF] at h1
  · have hpx : MvPolynomial.pderiv 0 quarticFMv =
        quarticFx (MvPolynomial.X 0) (MvPolynomial.X 1) := by
      unfold quarticFMv quarticF quarticFx
      simp only [map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X, Pi.single_apply, ↓reduceIte, one_ne_zero]
      have h2 : MvPolynomial.pderiv (0 : Fin 2) (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 0 (MvPolynomial.C 2) = 0; simp
      have h4 : MvPolynomial.pderiv (0 : Fin 2) (4 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 0 (MvPolynomial.C 4) = 0; simp
      have h8 : MvPolynomial.pderiv (0 : Fin 2) (8 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 0 (MvPolynomial.C 8) = 0; simp
      rw [h2, h4, h8]
      ring
    have hpy : MvPolynomial.pderiv 1 quarticFMv =
        quarticFy (MvPolynomial.X 0) (MvPolynomial.X 1) := by
      unfold quarticFMv quarticF quarticFy
      simp only [map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X, Pi.single_apply, ↓reduceIte, zero_ne_one]
      have h2 : MvPolynomial.pderiv (1 : Fin 2) (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 1 (MvPolynomial.C 2) = 0; simp
      have h4 : MvPolynomial.pderiv (1 : Fin 2) (4 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 1 (MvPolynomial.C 4) = 0; simp
      have h8 : MvPolynomial.pderiv (1 : Fin 2) (8 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 1 (MvPolynomial.C 8) = 0; simp
      rw [h2, h4, h8]
      ring
    rw [hpx, hpy]
    simp only [counterexampleVF, K, quarticFMv, vecP, vecQ, quarticFx, quarticFy,
      cofactorK, quarticF]
    ring

/-- **Theorem 1.4(2) (Full Unconditional Proof)**: For `m = 3`, `counterexampleVF` (6.2)
induces the saturated degree-3 projective foliation `counterexampleForm` with no dicritical
singularities anywhere in `ℂℙ²`, preserves the irreducible 2-nodal quartic `quarticFMv` (6.1),
and admits two distinct hyperbolic repelling algebraic limit cycles `γ₁` (`x < 0`) and `γ₂`
(`x > 0`), strictly exceeding `Hnodal 3 = 1`. -/
theorem theorem_1_4_part2_counterexample_full :
    ∃ (ω : HomogOneForm 3),
      counterexampleVF.IsForm13Nonzero 3 ∧
      counterexampleVF.InducesSaturatedFoliation 3 3 ω ∧
      (∀ p : Fin 3 → ℂ, ω.IsSingularAt p → ω.IsNonDicriticalAt p) ∧
      Irreducible (homogenizeC 4 quarticFMv) ∧
      ∃ (T₁ T₂ : ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
        counterexampleVF.IsHyperbolicRepellingAlgebraicLimitCycle T₁ γ₁ ∧
        counterexampleVF.IsHyperbolicRepellingAlgebraicLimitCycle T₂ γ₂ ∧
        (∀ t, MvPolynomial.eval ![(γ₁ t).1, (γ₁ t).2] quarticFMv = 0) ∧
        (∀ t, MvPolynomial.eval ![(γ₂ t).1, (γ₂ t).2] quarticFMv = 0) ∧
        (∀ t, (γ₁ t).1 < 0) ∧ (∀ t, 0 < (γ₂ t).1) ∧
        Set.range γ₁ ≠ Set.range γ₂ ∧
        Hnodal 3 < 2 := by
  refine ⟨counterexampleForm, counterexampleVF_isForm13Nonzero,
    counterexampleVF_inducesSaturatedFoliation, counterexampleForm_all_nondicritical,
    quarticFMv_homog_irreducible, ?_⟩
  have hp₁ : (-(1 : ℝ) / 2, (0 : ℝ)) ∈ quarticRealSet := lemma_6_1_quartic_geometry.2.2.2.1
  obtain ⟨T₁, γ₁, V₁, hγ₁0, hγ₁S, hper₁, hV₁_open, hV₁_sub, hV₁_inter⟩ :=
    periodicOrbit_and_open_nbhd_on_quartic (-(1 : ℝ) / 2, 0) hp₁
  obtain ⟨ystar, hystar0, _, hp₂⟩ := lemma_6_1_quartic_geometry.2.2.2.2
  obtain ⟨T₂, γ₂, V₂, hγ₂0, hγ₂S, hper₂, hV₂_open, hV₂_sub, hV₂_inter⟩ :=
    periodicOrbit_and_open_nbhd_on_quartic (1, ystar) hp₂
  have hγ₁_neg : ∀ t, (γ₁ t).1 < 0 := by
    have hcont : Continuous (fun t ↦ (γ₁ t).1) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hper₁.2.1 t).continuousAt
    intro t
    by_contra hge
    have hle : 0 ≤ (γ₁ t).1 := not_lt.mp hge
    have h0 : (γ₁ 0).1 < 0 := by rw [hγ₁0]; norm_num
    have h0mem : (0 : ℝ) ∈ (fun s ↦ (γ₁ s).1) '' uIcc 0 t :=
      (isPreconnected_uIcc.image _ hcont.continuousOn).Icc_subset
        ⟨0, left_mem_uIcc, rfl⟩ ⟨t, right_mem_uIcc, rfl⟩ ⟨le_of_lt h0, hle⟩
    rcases h0mem with ⟨s, _, hs0⟩
    dsimp only at hs0
    have hfpos := lemma_6_1_quartic_geometry.2.2.1 (γ₁ s).2
    have hfs : quarticF 0 (γ₁ s).2 = 0 := by
      have h := hγ₁S s
      change quarticF (γ₁ s).1 (γ₁ s).2 = 0 at h
      rwa [hs0] at h
    linarith
  have hγ₂_pos : ∀ t, 0 < (γ₂ t).1 := by
    have hcont : Continuous (fun t ↦ (γ₂ t).1) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hper₂.2.1 t).continuousAt
    intro t
    by_contra hle
    have hle' : (γ₂ t).1 ≤ 0 := not_lt.mp hle
    have h0 : 0 < (γ₂ 0).1 := by rw [hγ₂0]; norm_num
    have h0mem : (0 : ℝ) ∈ (fun s ↦ (γ₂ s).1) '' uIcc 0 t :=
      (isPreconnected_uIcc.image _ hcont.continuousOn).Icc_subset
        ⟨t, right_mem_uIcc, rfl⟩ ⟨0, left_mem_uIcc, rfl⟩ ⟨hle', le_of_lt h0⟩
    rcases h0mem with ⟨s, _, hs0⟩
    dsimp only at hs0
    have hfpos := lemma_6_1_quartic_geometry.2.2.1 (γ₂ s).2
    have hfs : quarticF 0 (γ₂ s).2 = 0 := by
      have h := hγ₂S s
      change quarticF (γ₂ s).1 (γ₂ s).2 = 0 at h
      rwa [hs0] at h
    linarith
  have hsame_range : ∀ {γ γ' : ℝ → ℝ × ℝ},
      (∀ t, HasDerivAt γ (counterexampleV (γ t)) t) →
      (∀ t, HasDerivAt γ' (counterexampleV (γ' t)) t) →
      ∀ t₀, γ' 0 = γ t₀ → Set.range γ' = Set.range γ := by
    intro γ γ' hD hD' t₀ heq
    have hshift : ∀ t, HasDerivAt (fun s ↦ γ (s + t₀)) (counterexampleV (γ (t + t₀))) t :=
      fun t ↦ hasDerivAt_shift_left t₀ t (hD (t + t₀))
    have hall : ∀ t, γ' t = γ (t + t₀) :=
      global_ode_unique (t₀ := 0) hD' hshift (by simpa using heq)
    ext p
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t + t₀, (hall t).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨t - t₀, by rw [hall, sub_add_cancel]⟩
  have hLC₁ : counterexampleVF.IsLimitCycle T₁ γ₁ := by
    refine ⟨hper₁, V₁ ∩ {p : ℝ × ℝ | 0 < H1Scaled p.1 p.2}, ?_, ?_, ?_⟩
    · exact hV₁_open.inter
        (isOpen_lt continuous_const (by unfold H1Scaled cofactorK vecP vecQ; fun_prop))
    · rintro p ⟨t, rfl⟩
      exact ⟨hV₁_sub ⟨t, rfl⟩, prop_6_3_and_theorem_1_4_part2.1 _ _ (hγ₁S t) (hγ₁_neg t)⟩
    · intro T' γ' hper' hsub'
      have hposK : 0 < ∫ t in (0 : ℝ)..T', cofactorK (γ' t).1 (γ' t).2 :=
        floquet_pos_of_H1_pos hper' fun t ↦ (hsub' ⟨t, rfl⟩).2
      have hmemS : γ' 0 ∈ quarticRealSet := mem_quarticRealSet_of_floquet_pos hper' hposK
      have hmemR : γ' 0 ∈ Set.range γ₁ := by
        rw [← hV₁_inter]; exact ⟨(hsub' ⟨0, rfl⟩).1, hmemS⟩
      rcases hmemR with ⟨t₀, ht₀⟩
      exact hsame_range
        (fun t ↦ by
          have h1 := hper₁.2.1 t; have h2 := hper₁.2.2.1 t
          rw [counterexampleVF_evalAt] at h1 h2; exact h1.prodMk h2)
        (fun t ↦ by
          have h1 := hper'.2.1 t; have h2 := hper'.2.2.1 t
          rw [counterexampleVF_evalAt] at h1 h2; exact h1.prodMk h2)
        t₀ ht₀.symm
  have hLC₂ : counterexampleVF.IsLimitCycle T₂ γ₂ := by
    refine ⟨hper₂, V₂ ∩ {p : ℝ × ℝ | 0 < H2Scaled p.1 p.2}, ?_, ?_, ?_⟩
    · exact hV₂_open.inter
        (isOpen_lt continuous_const (by unfold H2Scaled cofactorK vecP vecQ; fun_prop))
    · rintro p ⟨t, rfl⟩
      exact ⟨hV₂_sub ⟨t, rfl⟩, prop_6_3_and_theorem_1_4_part2.2.1 _ _ (hγ₂S t) (hγ₂_pos t)⟩
    · intro T' γ' hper' hsub'
      have hposK : 0 < ∫ t in (0 : ℝ)..T', cofactorK (γ' t).1 (γ' t).2 :=
        floquet_pos_of_H2_pos hper' fun t ↦ (hsub' ⟨t, rfl⟩).2
      have hmemS : γ' 0 ∈ quarticRealSet := mem_quarticRealSet_of_floquet_pos hper' hposK
      have hmemR : γ' 0 ∈ Set.range γ₂ := by
        rw [← hV₂_inter]; exact ⟨(hsub' ⟨0, rfl⟩).1, hmemS⟩
      rcases hmemR with ⟨t₀, ht₀⟩
      exact hsame_range
        (fun t ↦ by
          have h1 := hper₂.2.1 t; have h2 := hper₂.2.2.1 t
          rw [counterexampleVF_evalAt] at h1 h2; exact h1.prodMk h2)
        (fun t ↦ by
          have h1 := hper'.2.1 t; have h2 := hper'.2.2.1 t
          rw [counterexampleVF_evalAt] at h1 h2; exact h1.prodMk h2)
        t₀ ht₀.symm
  let KMv : MvPolynomial (Fin 2) ℝ := cofactorK (MvPolynomial.X 0) (MvPolynomial.X 1)
  have hK_eval : ∀ x y : ℝ, MvPolynomial.eval ![x, y] KMv = cofactorK x y := fun x y ↦ by
    simp [KMv, cofactorK]
  have hf_eval : ∀ x y : ℝ, MvPolynomial.eval ![x, y] quarticFMv = quarticF x y := fun x y ↦ by
    simp [quarticFMv, quarticF]
  have hpx_eval : ∀ x y : ℝ,
      MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 quarticFMv) = quarticFx x y := fun x y ↦ by
    have hpx : MvPolynomial.pderiv 0 quarticFMv =
        quarticFx (MvPolynomial.X 0) (MvPolynomial.X 1) := by
      unfold quarticFMv quarticF quarticFx
      simp only [map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X, Pi.single_apply, ↓reduceIte, one_ne_zero]
      have h2 : MvPolynomial.pderiv (0 : Fin 2) (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 0 (MvPolynomial.C 2) = 0; simp
      have h4 : MvPolynomial.pderiv (0 : Fin 2) (4 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 0 (MvPolynomial.C 4) = 0; simp
      have h8 : MvPolynomial.pderiv (0 : Fin 2) (8 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 0 (MvPolynomial.C 8) = 0; simp
      rw [h2, h4, h8]; ring
    rw [hpx]; simp [quarticFx]
  have hpy_eval : ∀ x y : ℝ,
      MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 quarticFMv) = quarticFy x y := fun x y ↦ by
    have hpy : MvPolynomial.pderiv 1 quarticFMv =
        quarticFy (MvPolynomial.X 0) (MvPolynomial.X 1) := by
      unfold quarticFMv quarticF quarticFy
      simp only [map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X, Pi.single_apply, ↓reduceIte, zero_ne_one]
      have h2 : MvPolynomial.pderiv (1 : Fin 2) (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 1 (MvPolynomial.C 2) = 0; simp
      have h4 : MvPolynomial.pderiv (1 : Fin 2) (4 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 1 (MvPolynomial.C 4) = 0; simp
      have h8 : MvPolynomial.pderiv (1 : Fin 2) (8 : MvPolynomial (Fin 2) ℝ) = 0 := by
        change MvPolynomial.pderiv 1 (MvPolynomial.C 8) = 0; simp
      rw [h2, h4, h8]; ring
    rw [hpy]; simp [quarticFy]
  refine ⟨T₁, T₂, γ₁, γ₂, ?_, ?_,
    fun t ↦ by rw [hf_eval]; exact hγ₁S t,
    fun t ↦ by rw [hf_eval]; exact hγ₂S t,
    hγ₁_neg, hγ₂_pos, ?_, prop_6_3_and_theorem_1_4_part2.2.2.2⟩
  · refine ⟨hLC₁, quarticFMv, KMv, quarticFMv_cofactor_mv.1, quarticFMv_cofactor_mv.2,
      fun t ↦ by rw [hf_eval]; exact hγ₁S t,
      fun t ↦ by rw [hpx_eval, hpy_eval]; exact quartic_real_smooth_and_sign.1 _ _ (hγ₁S t), ?_⟩
    simp_rw [hK_eval]
    exact Real.one_lt_exp_iff.mpr (floquet_pos_of_H1_pos hper₁ fun t ↦
      prop_6_3_and_theorem_1_4_part2.1 _ _ (hγ₁S t) (hγ₁_neg t))
  · refine ⟨hLC₂, quarticFMv, KMv, quarticFMv_cofactor_mv.1, quarticFMv_cofactor_mv.2,
      fun t ↦ by rw [hf_eval]; exact hγ₂S t,
      fun t ↦ by rw [hpx_eval, hpy_eval]; exact quartic_real_smooth_and_sign.1 _ _ (hγ₂S t), ?_⟩
    simp_rw [hK_eval]
    exact Real.one_lt_exp_iff.mpr (floquet_pos_of_H2_pos hper₂ fun t ↦
      prop_6_3_and_theorem_1_4_part2.2.1 _ _ (hγ₂S t) (hγ₂_pos t))
  · intro hEq
    have hmem : γ₁ 0 ∈ Set.range γ₂ := by rw [← hEq]; exact ⟨0, rfl⟩
    rcases hmem with ⟨t, ht⟩
    have h1 := hγ₁_neg 0
    have h2 := hγ₂_pos t
    rw [ht] at h2
    linarith

end LogarithmicRigidity
