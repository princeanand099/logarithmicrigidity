/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib
import ChallengeDefs
import LogarithmicRigidity.Section4ChristopherDynamics
import LogarithmicRigidity.Section4ChristopherForm

/-!
# Section 4: Harnack (1876) Inductive M-Curves and Sharpness for `m ≥ 2`

Constructs smooth real projective M-curves of every degree `m ≥ 2` attaining the maximal Harnack
oval count `H(m) = (m - 1) * (m - 2) / 2 + 1`, together with their explicit Hamiltonian periodic
orbits, isolation neighborhoods, and non-zero signed areas, to feed directly into
`christopherVF_oval_isAlgebraicLimitCycle` and `christopherVF_inducesSaturatedFoliation`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-- Harnack's maximal oval count `H(m) = (m - 1) * (m - 2) / 2 + 1` for `m ≥ 2`. -/
def harnackOvalCount (m : ℕ) : ℕ :=
  (m - 1) * (m - 2) / 2 + 1

lemma harnackOvalCount_two : harnackOvalCount 2 = 1 := rfl

lemma harnackOvalCount_succ {m : ℕ} (hm : 2 ≤ m) :
    harnackOvalCount (m + 1) = harnackOvalCount m + (m - 1) := by
  unfold harnackOvalCount
  have h1 : m * (m - 1) = (m - 1) * (m - 2) + 2 * (m - 1) := by
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega]; ring
  have h2 : (m * (m - 1)) / 2 = ((m - 1) * (m - 2)) / 2 + (m - 1) := by
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  have h3 : (m + 1 - 1) * (m + 1 - 2) = m * (m - 1) := by
    congr 1 <;> omega
  rw [h3, h2]; omega

/-- Base Harnack M-curve of degree `2`: `f₂(x, y) = (x² + y² - 1) / 2`. -/
noncomputable def harnackBasePoly : MvPolynomial (Fin 2) ℝ :=
  C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2 - 1)

lemma harnackBasePoly_ne_zero : harnackBasePoly ≠ 0 := by
  intro h0
  have h := congr_arg (MvPolynomial.eval ![0, 0]) h0
  simp [harnackBasePoly] at h

lemma harnackBasePoly_pderiv0 : pderiv 0 harnackBasePoly = X 0 := by
  unfold harnackBasePoly
  simp only [pderiv_C_mul, map_sub, map_add, pderiv_pow, pderiv_X, Pi.single_apply,
    pderiv_one, Nat.cast_ofNat]
  norm_num
  have h2 : C (1 / 2 : ℝ) * (2 : MvPolynomial (Fin 2) ℝ) = 1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℝ) = C (2 : ℝ) from by simp, ← map_mul]; norm_num
  linear_combination X 0 * h2

lemma harnackBasePoly_pderiv1 : pderiv 1 harnackBasePoly = X 1 := by
  unfold harnackBasePoly
  simp only [pderiv_C_mul, map_sub, map_add, pderiv_pow, pderiv_X, Pi.single_apply,
    pderiv_one, Nat.cast_ofNat]
  norm_num
  have h2 : C (1 / 2 : ℝ) * (2 : MvPolynomial (Fin 2) ℝ) = 1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℝ) = C (2 : ℝ) from by simp, ← map_mul]; norm_num
  linear_combination X 1 * h2

lemma harnackBasePoly_totalDegree_le : harnackBasePoly.totalDegree ≤ 2 := by
  unfold harnackBasePoly
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
  · exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)

/-- Base oval `γ₀(t) = (cos t, sin t)` of `harnackBasePoly = 0` with period `2 π`. -/
noncomputable def harnackBaseOval (t : ℝ) : ℝ × ℝ :=
  (Real.cos t, Real.sin t)

lemma harnackBaseOval_on_curve (t : ℝ) :
    MvPolynomial.eval ![(harnackBaseOval t).1, (harnackBaseOval t).2] harnackBasePoly = 0 := by
  simp only [harnackBasePoly, harnackBaseOval, map_mul, map_sub, map_add, map_pow, map_one,
    eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcs := Real.cos_sq_add_sin_sq t
  linarith

lemma harnackBaseOval_deriv (t : ℝ) :
    HasDerivAt harnackBaseOval
      (-MvPolynomial.eval ![(harnackBaseOval t).1, (harnackBaseOval t).2]
          (pderiv 1 harnackBasePoly),
        MvPolynomial.eval ![(harnackBaseOval t).1, (harnackBaseOval t).2]
          (pderiv 0 harnackBasePoly)) t := by
  rw [harnackBasePoly_pderiv0, harnackBasePoly_pderiv1]
  simp only [harnackBaseOval, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)

lemma harnackBaseOval_signed_area :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (harnackBaseOval t).2 * deriv (fun u ↦ (harnackBaseOval u).1) t = -Real.pi := by
  have hcongr : ∀ t, (harnackBaseOval t).2 * deriv (fun u ↦ (harnackBaseOval u).1) t =
      -(Real.sin t) ^ 2 := fun t ↦ by
    simp only [harnackBaseOval, Real.deriv_cos]
    ring
  simp_rw [hcongr]
  rw [intervalIntegral.integral_neg, integral_sin_sq]
  simp [Real.sin_zero, Real.sin_two_mul]

lemma harnackBaseOval_signed_area_ne_zero :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (harnackBaseOval t).2 * deriv (fun u ↦ (harnackBaseOval u).1) t ≠ 0 := by
  rw [harnackBaseOval_signed_area]
  exact neg_ne_zero.mpr Real.pi_ne_zero


/-! ## 2. 1D Implicit-Function Derivative via Mean Value Theorem -/

/-- **1D Implicit Function Differentiability (Elementary MVT Proof)**:
If `F : ℝ × ℝ → ℝ` has continuous partial derivatives `Ft, Fs : ℝ × ℝ → ℝ` near `(t₀, s₀)` with
`Fs (t₀, s₀) ≠ 0`, and `s : ℝ → ℝ` satisfies `F (t, s t) = 0` near `t₀` and is continuous at `t₀`
with `s t₀ = s₀`, then `HasDerivAt s (-Ft (t₀, s₀) / Fs (t₀, s₀)) t₀`. -/
lemma hasDerivAt_implicit_1d (F Ft Fs : ℝ × ℝ → ℝ) (s : ℝ → ℝ) (t₀ : ℝ)
    (hF_zero : ∀ᶠ t in nhds t₀, F (t, s t) = 0)
    (hFt : HasDerivAt (fun t ↦ F (t, s t₀)) (Ft (t₀, s t₀)) t₀)
    (hFs_deriv : ∀ᶠ p in nhds (t₀, s t₀), HasDerivAt (fun u ↦ F (p.1, u)) (Fs p) p.2)
    (hFs_cont : ContinuousAt Fs (t₀, s t₀))
    (hFs_ne : Fs (t₀, s t₀) ≠ 0)
    (hs_cont : ContinuousAt s t₀) :
    HasDerivAt s (-Ft (t₀, s t₀) / Fs (t₀, s t₀)) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  -- Pick `r > 0` so that on `Metric.ball t₀ r × Metric.ball (s t₀) r`, `hFs_deriv` holds and
  -- `|Fs p| ≥ |Fs (t₀, s t₀)| / 2 > 0`.
  have hFs_pos : 0 < |Fs (t₀, s t₀)| := abs_pos.mpr hFs_ne
  have hFs_ev : ∀ᶠ p in nhds (t₀, s t₀),
      HasDerivAt (fun u ↦ F (p.1, u)) (Fs p) p.2 ∧ |Fs (t₀, s t₀)| / 2 < |Fs p| := by
    refine hFs_deriv.and ?_
    have hlt : |Fs (t₀, s t₀)| / 2 < |Fs (t₀, s t₀)| := by linarith
    exact (continuous_abs.continuousAt.comp hFs_cont).eventually (lt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hFs_ev
  rcases hFs_ev with ⟨r, hr_pos, hr_spec⟩
  -- For `t` sufficiently close to `t₀` (`t ≠ t₀`), both `|t - t₀| < r` and `|s t - s t₀| < r`,
  -- and `F (t, s t) = 0 = F (t₀, s t₀)`.
  have hF0 : F (t₀, s t₀) = 0 := hF_zero.self_of_nhds
  have hclose : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ,
      t ≠ t₀ ∧ |t - t₀| < r ∧ |s t - s t₀| < r ∧ F (t, s t) = 0 := by
    have h1 : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, t ≠ t₀ := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, |t - t₀| < r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hr_pos)
    have h3 : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, |s t - s t₀| < r :=
      nhdsWithin_le_nhds (hs_cont.eventually (Metric.ball_mem_nhds (s t₀) hr_pos))
    have h4 : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, F (t, s t) = 0 := nhdsWithin_le_nhds hF_zero
    exact h1.and (h2.and (h3.and h4))
  -- For each `t` in this neighborhood, construct `ξ t` between `s t₀` and `s t` by 1D MVT.
  have hxi : ∀ t, |t - t₀| < r → |s t - s t₀| < r → F (t, s t) = 0 →
      ∃ ξ : ℝ, |ξ - s t₀| ≤ |s t - s t₀| ∧ Fs (t, ξ) ≠ 0 ∧
        (s t - s t₀) * Fs (t, ξ) = -(F (t, s t₀) - F (t₀, s t₀)) := by
    intro t ht hs hFt0
    by_cases hseq : s t = s t₀
    · refine ⟨s t₀, by simp [hseq], ?_, ?_⟩
      · have hball : dist (t, s t₀) (t₀, s t₀) < r := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact max_lt ht hr_pos
        exact fun h0 ↦ by have := (hr_spec hball).2; rw [h0, abs_zero] at this; linarith
      · rw [hseq, sub_self, zero_mul, ← hseq, hFt0, hseq, hF0, sub_self, neg_zero]
    · rcases lt_or_gt_of_ne hseq with hlt | hgt
      · have hdiff : ∀ u ∈ Set.Icc (s t) (s t₀),
            HasDerivAt (fun v ↦ F (t, v)) (Fs (t, u)) u := fun u hu ↦ by
          have hball : dist (t, u) (t₀, s t₀) < r := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            refine max_lt ht ?_
            rw [abs_lt] at hs ⊢
            constructor <;> linarith [hu.1, hu.2]
          exact (hr_spec hball).1
        have hcont : ContinuousOn (fun v ↦ F (t, v)) (Set.Icc (s t) (s t₀)) :=
          fun u hu ↦ (hdiff u hu).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ F (t, v))
          (fun u ↦ Fs (t, u)) hlt hcont (fun u hu ↦ hdiff u (Set.Ioo_subset_Icc_self hu))
        have hξ_le : |ξ - s t₀| ≤ |s t - s t₀| := by
          rw [abs_of_neg (by linarith [hξ_mem.2]), abs_of_neg (by linarith)]
          linarith [hξ_mem.1]
        have hξ_ball : dist (t, ξ) (t₀, s t₀) < r := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt ht (lt_of_le_of_lt hξ_le hs)
        have hFs_ξ : Fs (t, ξ) ≠ 0 := fun h0 ↦ by
          have := (hr_spec hξ_ball).2; rw [h0, abs_zero] at this; linarith
        refine ⟨ξ, hξ_le, hFs_ξ, ?_⟩
        have hne : s t₀ - s t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        have hmul := (eq_div_iff hne).mp hξ_eq
        rw [hFt0] at hmul; rw [hF0]
        linarith
      · have hdiff : ∀ u ∈ Set.Icc (s t₀) (s t),
            HasDerivAt (fun v ↦ F (t, v)) (Fs (t, u)) u := fun u hu ↦ by
          have hball : dist (t, u) (t₀, s t₀) < r := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            refine max_lt ht ?_
            rw [abs_lt] at hs ⊢
            constructor <;> linarith [hu.1, hu.2]
          exact (hr_spec hball).1
        have hcont : ContinuousOn (fun v ↦ F (t, v)) (Set.Icc (s t₀) (s t)) :=
          fun u hu ↦ (hdiff u hu).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ F (t, v))
          (fun u ↦ Fs (t, u)) hgt hcont (fun u hu ↦ hdiff u (Set.Ioo_subset_Icc_self hu))
        have hξ_le : |ξ - s t₀| ≤ |s t - s t₀| := by
          rw [abs_of_pos (by linarith [hξ_mem.1]), abs_of_pos (by linarith)]
          linarith [hξ_mem.2]
        have hξ_ball : dist (t, ξ) (t₀, s t₀) < r := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt ht (lt_of_le_of_lt hξ_le hs)
        have hFs_ξ : Fs (t, ξ) ≠ 0 := fun h0 ↦ by
          have := (hr_spec hξ_ball).2; rw [h0, abs_zero] at this; linarith
        refine ⟨ξ, hξ_le, hFs_ξ, ?_⟩
        have hne : s t - s t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
        have hmul := (eq_div_iff hne).mp hξ_eq
        rw [hFt0] at hmul; rw [hF0]
        linarith
  -- Define `ξ : ℝ → ℝ` via `Classical.choose` on the good neighborhood, else `s t₀`.
  let ξ : ℝ → ℝ := fun t ↦
    if h : |t - t₀| < r ∧ |s t - s t₀| < r ∧ F (t, s t) = 0 then
      (hxi t h.1 h.2.1 h.2.2).choose
    else s t₀
  have hξ_tendsto : Filter.Tendsto (fun t ↦ (t, ξ t)) (nhdsWithin t₀ {t₀}ᶜ) (nhds (t₀, s t₀)) := by
    rw [nhds_prod_eq]
    refine Filter.Tendsto.prodMk nhdsWithin_le_nhds ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hs_ev : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, |s t - s t₀| < ε :=
      nhdsWithin_le_nhds (hs_cont.eventually (Metric.ball_mem_nhds (s t₀) hε))
    filter_upwards [hclose, hs_ev] with t ht hst
    have hcond : |t - t₀| < r ∧ |s t - s t₀| < r ∧ F (t, s t) = 0 := ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩
    have hξ_eq : ξ t = (hxi t hcond.1 hcond.2.1 hcond.2.2).choose := dif_pos hcond
    rw [Real.dist_eq, hξ_eq]
    exact lt_of_le_of_lt (hxi t hcond.1 hcond.2.1 hcond.2.2).choose_spec.1 hst
  have hFs_tendsto : Filter.Tendsto (fun t ↦ Fs (t, ξ t)) (nhdsWithin t₀ {t₀}ᶜ)
      (nhds (Fs (t₀, s t₀))) :=
    hFs_cont.tendsto.comp hξ_tendsto
  have hFt_slope : Filter.Tendsto (fun t ↦ -(slope (fun u ↦ F (u, s t₀)) t₀ t))
      (nhdsWithin t₀ {t₀}ᶜ) (nhds (-Ft (t₀, s t₀))) :=
    (hasDerivAt_iff_tendsto_slope.mp hFt).neg
  have hdiv_tendsto := hFt_slope.div hFs_tendsto hFs_ne
  refine hdiv_tendsto.congr' ?_
  filter_upwards [hclose] with t ht
  have hcond : |t - t₀| < r ∧ |s t - s t₀| < r ∧ F (t, s t) = 0 := ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩
  have hξ_eq : ξ t = (hxi t hcond.1 hcond.2.1 hcond.2.2).choose := dif_pos hcond
  have hspec := (hxi t hcond.1 hcond.2.1 hcond.2.2).choose_spec
  rw [← hξ_eq] at hspec
  dsimp only [Pi.div_apply]; rw [slope_def_field, slope_def_field]
  have ht_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht.1
  field_simp [ht_ne, hspec.2.1]
  linarith [hspec.2.2]


/-! ## 3. Polynomial Chain Rule, `SmoothOval`, and Tubular Persistence -/

/-- Chain rule for evaluating a bivariate real polynomial along a differentiable curve. -/
lemma hasDerivAt_eval_mv2 (P : MvPolynomial (Fin 2) ℝ)
    {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun u ↦ MvPolynomial.eval ![x u, y u] P)
      (MvPolynomial.eval ![x t, y t] (pderiv 0 P) * x' +
       MvPolynomial.eval ![x t, y t] (pderiv 1 P) * y') t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, pderiv_C, map_zero, zero_mul, add_zero]
    exact hasDerivAt_const t c
  | add p q ihp ihq =>
    simp only [map_add]
    convert ihp.add ihq using 1
    ring
  | mul_X p i ih =>
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, Pi.single_apply]
    fin_cases i
    · convert ih.mul hx using 1
      · ext u; simp [Fin.isValue]
      · simp [Fin.isValue]; ring
    · convert ih.mul hy using 1
      · ext u; simp [Fin.isValue]
      · simp [Fin.isValue]; ring

/-- Continuity of `p ↦ MvPolynomial.eval ![p.1, p.2] P` on `ℝ × ℝ`. -/
lemma continuous_eval_mv2 (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact continuous_const
  | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
  | mul_X p i ih =>
    simp only [map_mul, eval_X]
    fin_cases i
    · simp only [Fin.isValue, Matrix.cons_val_zero]; exact ih.mul continuous_fst
    · simp only [Fin.isValue, Matrix.cons_val_one]; exact ih.mul continuous_snd

/-- A smooth `C¹` embedded oval on `{f = 0}` with nonvanishing gradient, isolating open
neighborhood, and non-zero signed area. -/
structure SmoothOval (f : MvPolynomial (Fin 2) ℝ) where
  T : ℝ
  hT : 0 < T
  γ : ℝ → ℝ × ℝ
  γ' : ℝ → ℝ × ℝ
  hper : ∀ t, γ (t + T) = γ t
  hderiv : ∀ t, HasDerivAt γ (γ' t) t
  hcont' : Continuous γ'
  hγ'_ne : ∀ t, γ' t ≠ 0
  hinj : Set.InjOn γ (Set.Ico 0 T)
  hon : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0
  hgrad : ∀ t,
    MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 0 f) ≠ 0 ∨
    MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 1 f) ≠ 0
  harea : ∫ t in (0 : ℝ)..T, (γ t).2 * (γ' t).1 ≠ 0
  W : Set (ℝ × ℝ)
  hW_open : IsOpen W
  hγW : Set.range γ ⊆ W
  hW_isol : ∀ p ∈ W, MvPolynomial.eval ![p.1, p.2] f = 0 → p ∈ Set.range γ

/-- The base circle `γ₀(t) = (cos t, sin t)` is a `SmoothOval` for `harnackBasePoly`. -/
noncomputable def harnackBaseSmoothOval : SmoothOval harnackBasePoly where
  T := 2 * Real.pi
  hT := Real.two_pi_pos
  γ := harnackBaseOval
  γ' := fun t ↦ (-Real.sin t, Real.cos t)
  hper := fun t ↦ by
    simp only [harnackBaseOval, Real.cos_add_two_pi, Real.sin_add_two_pi]
  hderiv := fun t ↦ (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  hcont' := Real.continuous_sin.neg.prodMk Real.continuous_cos
  hγ'_ne := fun t h0 ↦ by
    have h1 : -Real.sin t = 0 := congr_arg Prod.fst h0
    have h2 : Real.cos t = 0 := congr_arg Prod.snd h0
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith
  hinj := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hc : Real.cos t₁ = Real.cos t₂ := congr_arg Prod.fst heq
    have hs : Real.sin t₁ = Real.sin t₂ := congr_arg Prod.snd heq
    have hsub : Real.cos (t₁ - t₂) = 1 := by
      rw [Real.cos_sub, hc, hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq t₂
    rw [Real.cos_eq_one_iff] at hsub
    rcases hsub with ⟨k, hk⟩
    have hlt1 : -(2 * Real.pi) < t₁ - t₂ := by linarith [ht₁.1, ht₂.2]
    have hlt2 : t₁ - t₂ < 2 * Real.pi := by linarith [ht₁.2, ht₂.1]
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos]
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [Real.pi_pos]
    rw [hk0] at hk; simp at hk; linarith
  hon := harnackBaseOval_on_curve
  hgrad := fun t ↦ by
    rw [harnackBasePoly_pderiv0, harnackBasePoly_pderiv1]
    simp only [harnackBaseOval, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_contra h; push Not at h
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith [h.1, h.2]
  harea := by
    have hcongr : ∀ t, (harnackBaseOval t).2 * (-Real.sin t) =
        (harnackBaseOval t).2 * deriv (fun u ↦ (harnackBaseOval u).1) t := fun t ↦ by
      simp [harnackBaseOval, Real.deriv_cos]
    simp_rw [hcongr]
    exact harnackBaseOval_signed_area_ne_zero
  W := Set.univ
  hW_open := isOpen_univ
  hγW := Set.subset_univ _
  hW_isol := fun p _ hp ↦ by
    simp only [harnackBasePoly, map_mul, map_sub, map_add, map_pow, map_one,
      eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hp
    have hsq : p.1 ^ 2 + p.2 ^ 2 = 1 := by linarith
    have hp_ne : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      have him := congr_arg Complex.im h0
      simp at hre him
      nlinarith
    refine ⟨Complex.arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), ?_⟩
    have hnorm : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [← sq, hsq]
    have hcos := Complex.cos_arg hp_ne
    have hsin := Complex.sin_arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add, hnorm, div_one] at hcos hsin
    exact Prod.ext hcos hsin

/-- In `ℝ²`, if `a` and `b ≠ 0` are both orthogonal to `v ≠ 0`, then `a` is a scalar multiple of `b`. -/
lemma exists_smul_of_ortho_r2 {a₁ a₂ b₁ b₂ v₁ v₂ : ℝ}
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) (hb : b₁ ≠ 0 ∨ b₂ ≠ 0)
    (ha : a₁ * v₁ + a₂ * v₂ = 0) (hbv : b₁ * v₁ + b₂ * v₂ = 0) :
    ∃ s : ℝ, a₁ = s * b₁ ∧ a₂ = s * b₂ := by
  have hbn : 0 < b₁ ^ 2 + b₂ ^ 2 := by
    rcases hb with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg b₁, sq_nonneg b₂]
  have hdet : a₁ * b₂ - a₂ * b₁ = 0 := by
    rcases hv with hv1 | hv2
    · apply mul_right_cancel₀ hv1
      linear_combination b₂ * ha - a₂ * hbv
    · apply mul_right_cancel₀ hv2
      linear_combination -b₁ * ha + a₁ * hbv
  refine ⟨(a₁ * b₁ + a₂ * b₂) / (b₁ ^ 2 + b₂ ^ 2), ?_, ?_⟩
  · field_simp [ne_of_gt hbn]; linear_combination b₂ * hdet
  · field_simp [ne_of_gt hbn]; linear_combination -b₁ * hdet

/-- Any `T`-periodic function `g : ℝ → α` takes every value on `[0, T]`. -/
lemma periodic_exists_Icc {α : Type*} {T : ℝ} (hT : 0 < T) {g : ℝ → α}
    (hper : ∀ t, g (t + T) = g t) (t : ℝ) :
    ∃ t' ∈ Set.Icc (0 : ℝ) T, g t' = g t := by
  have hper_z : ∀ (k : ℤ) (u : ℝ), g (u + (k : ℝ) * T) = g u := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      have h1 : u + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (u + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
      rw [h1, hper, ih]
    | pred n ih =>
      intro u
      have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T) + T = u + ((-(n : ℤ) : ℤ) : ℝ) * T := by push_cast; ring
      have h2 := hper (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)
      rw [h1, ih] at h2
      exact h2.symm
  let k : ℤ := Int.floor (t / T)
  refine ⟨t - (k : ℝ) * T, ⟨?_, ?_⟩, ?_⟩
  · have hle : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
    have hmul := (le_div_iff₀ hT).mp hle
    linarith
  · have hlt : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have hmul := (div_lt_iff₀ hT).mp hlt
    linarith
  · have h1 := hper_z (-k) t
    have h2 : t + ((-k : ℤ) : ℝ) * T = t - (k : ℝ) * T := by push_cast; ring
    rwa [h2] at h1

/-- **Elementary Tubular Surjectivity (Distance-Minimization Proof, No 2D IFT)**:
For any `SmoothOval f` and any `δ > 0`, there is an open neighborhood `W_r` of `Set.range O.γ`
such that every `p ∈ W_r` lies on a normal segment `O.γ t + s • ∇f(O.γ t)` with `|s| < δ`. -/
lemma tubular_surj_ball (f : MvPolynomial (Fin 2) ℝ) (O : SmoothOval f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W_r : Set (ℝ × ℝ), IsOpen W_r ∧ Set.range O.γ ⊆ W_r ∧
      ∀ p ∈ W_r, ∃ t : ℝ, ∃ s : ℝ, |s| < δ ∧
        p = ((O.γ t).1 + s * MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 f),
             (O.γ t).2 + s * MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 f)) := by
  let nx : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 f)
  let ny : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 f)
  have hγ_cont : Continuous O.γ := continuous_iff_continuousAt.mpr fun t ↦ (O.hderiv t).continuousAt
  have hnx_cont : Continuous nx := (continuous_eval_mv2 (pderiv 0 f)).comp hγ_cont
  have hny_cont : Continuous ny := (continuous_eval_mv2 (pderiv 1 f)).comp hγ_cont
  have hnsq_cont : Continuous (fun t ↦ nx t ^ 2 + ny t ^ 2) := (hnx_cont.pow 2).add (hny_cont.pow 2)
  have hnsq_pos : ∀ t, 0 < nx t ^ 2 + ny t ^ 2 := fun t ↦ by
    rcases O.hgrad t with h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (nx t), sq_nonneg (ny t)]
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_of_lt O.hT)) hnsq_cont.continuousOn
  set m_n : ℝ := nx t_min ^ 2 + ny t_min ^ 2
  have hm_n_pos : 0 < m_n := hnsq_pos t_min
  have hnsq_ge : ∀ t : ℝ, m_n ≤ nx t ^ 2 + ny t ^ 2 := fun t ↦ by
    obtain ⟨t', ht', heq⟩ := periodic_exists_Icc O.hT O.hper t
    have h1 : nx t' ^ 2 + ny t' ^ 2 = nx t ^ 2 + ny t ^ 2 := by simp [nx, ny, heq]
    rw [← h1]
    exact ht_min ht'
  let r₀ : ℝ := δ * Real.sqrt m_n / 2
  have hr₀_pos : 0 < r₀ := by positivity
  let W_r : Set (ℝ × ℝ) :=
    ⋃ (q ∈ Set.range O.γ), {p : ℝ × ℝ | (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 < r₀ ^ 2}
  refine ⟨W_r, ?_, ?_, ?_⟩
  · refine isOpen_biUnion fun q _ ↦ ?_
    exact isOpen_lt (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)) continuous_const
  · intro p hp
    exact Set.mem_biUnion hp (by simp [sq_pos_of_pos hr₀_pos])
  · intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨q, ⟨t₁, rfl⟩, hdist₁⟩
    let gp : ℝ → ℝ := fun t ↦ (p.1 - (O.γ t).1) ^ 2 + (p.2 - (O.γ t).2) ^ 2
    have hgp_cont : Continuous gp :=
      ((continuous_const.sub (continuous_fst.comp hγ_cont)).pow 2).add
        ((continuous_const.sub (continuous_snd.comp hγ_cont)).pow 2)
    obtain ⟨t₀, _, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (le_of_lt O.hT)) hgp_cont.continuousOn
    have ht₀_glob : IsMinOn gp Set.univ t₀ := fun t _ ↦ by
      obtain ⟨t', ht', heq⟩ := periodic_exists_Icc O.hT O.hper t
      have h1 : gp t' = gp t := by simp [gp, heq]
      change gp t₀ ≤ gp t
      rw [← h1]
      exact ht₀_min ht'
    have hgp_lt : gp t₀ < r₀ ^ 2 := lt_of_le_of_lt (ht₀_glob (Set.mem_univ t₁)) hdist₁
    have hgp_deriv : HasDerivAt gp
        (-2 * ((p.1 - (O.γ t₀).1) * (O.γ' t₀).1 + (p.2 - (O.γ t₀).2) * (O.γ' t₀).2)) t₀ := by
      have hx : HasDerivAt (fun u ↦ (O.γ u).1) (O.γ' t₀).1 t₀ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ (O.hderiv t₀)
      have hy : HasDerivAt (fun u ↦ (O.γ u).2) (O.γ' t₀).2 t₀ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ (O.hderiv t₀)
      have h1 : HasDerivAt (fun u ↦ (p.1 - (O.γ u).1) ^ 2)
          (2 * (p.1 - (O.γ t₀).1) ^ (2 - 1) * (-(O.γ' t₀).1)) t₀ := by
        convert ((hasDerivAt_const t₀ p.1).sub hx).pow 2 using 1; simp only [Pi.sub_apply]; ring
      have h2 : HasDerivAt (fun u ↦ (p.2 - (O.γ u).2) ^ 2)
          (2 * (p.2 - (O.γ t₀).2) ^ (2 - 1) * (-(O.γ' t₀).2)) t₀ := by
        convert ((hasDerivAt_const t₀ p.2).sub hy).pow 2 using 1; simp only [Pi.sub_apply]; ring
      convert h1.add h2 using 1
      ring
    have hloc_min : IsLocalMin gp t₀ := Filter.Eventually.of_forall fun t ↦ ht₀_glob (Set.mem_univ t)
    have hderiv0 : -2 * ((p.1 - (O.γ t₀).1) * (O.γ' t₀).1 + (p.2 - (O.γ t₀).2) * (O.γ' t₀).2) = 0 :=
      hloc_min.hasDerivAt_eq_zero hgp_deriv
    have hortho_p : (p.1 - (O.γ t₀).1) * (O.γ' t₀).1 + (p.2 - (O.γ t₀).2) * (O.γ' t₀).2 = 0 := by
      linarith
    have hortho_n : nx t₀ * (O.γ' t₀).1 + ny t₀ * (O.γ' t₀).2 = 0 := by
      have hx : HasDerivAt (fun u ↦ (O.γ u).1) (O.γ' t₀).1 t₀ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ (O.hderiv t₀)
      have hy : HasDerivAt (fun u ↦ (O.γ u).2) (O.γ' t₀).2 t₀ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ (O.hderiv t₀)
      have hf_d := hasDerivAt_eval_mv2 f hx hy
      have hf_const : (fun u ↦ MvPolynomial.eval ![(O.γ u).1, (O.γ u).2] f) = fun _ ↦ (0 : ℝ) :=
        funext O.hon
      rw [hf_const] at hf_d
      exact hf_d.unique (hasDerivAt_const t₀ (0 : ℝ))
    have hv_ne : (O.γ' t₀).1 ≠ 0 ∨ (O.γ' t₀).2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact O.hγ'_ne t₀ (Prod.ext h0.1 h0.2)
    obtain ⟨s, hs1, hs2⟩ := exists_smul_of_ortho_r2 hv_ne (O.hgrad t₀) hortho_p hortho_n
    have hs_lt : |s| < δ := by
      have hsq_eq : gp t₀ = s ^ 2 * (nx t₀ ^ 2 + ny t₀ ^ 2) := by
        dsimp only [gp]; rw [hs1, hs2]; ring
      have h1 : s ^ 2 * m_n ≤ gp t₀ := by
        rw [hsq_eq]; exact mul_le_mul_of_nonneg_left (hnsq_ge t₀) (sq_nonneg s)
      have h2 : r₀ ^ 2 = (δ / 2) ^ 2 * m_n := by
        dsimp only [r₀]; rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_n_pos)]; ring
      have h3 : s ^ 2 < (δ / 2) ^ 2 := by nlinarith
      have h4 : |s| < δ / 2 := by
        rw [← sq_abs] at h3
        nlinarith [abs_nonneg s]
      linarith
    refine ⟨t₀, s, hs_lt, Prod.ext (by linarith) (by linarith)⟩

lemma periodic_add_int_mul {α : Type*} {T : ℝ} {g : ℝ → α}
    (hper : ∀ t, g (t + T) = g t) (k : ℤ) (u : ℝ) :
    g (u + (k : ℝ) * T) = g u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : u + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (u + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
    rw [h1, hper, ih]
  | pred n ih =>
    have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T) + T = u + ((-(n : ℤ) : ℤ) : ℝ) * T := by push_cast; ring
    have h2 := hper (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)
    rw [h1, ih] at h2
    exact h2.symm

lemma periodic_shift_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ k : ℤ, t + (k : ℝ) * T ∈ Set.Icc (0 : ℝ) T := by
  refine ⟨-Int.floor (t / T), ?_, ?_⟩
  · have hle : (Int.floor (t / T) : ℝ) ≤ t / T := Int.floor_le (t / T)
    have hmul := (le_div_iff₀ hT).mp hle
    push_cast; linarith
  · have hlt : t / T < (Int.floor (t / T) : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have hmul := (div_lt_iff₀ hT).mp hlt
    push_cast; linarith

/-- **C¹-Stability of Embeddedness on `[0, T)`**:
If `O : SmoothOval f`, then there exists `ρ > 0` such that any `C¹` `T`-periodic curve
`γ₁` with `‖γ₁ t - O.γ t‖_∞ < ρ` and `‖γ₁' t - O.γ' t‖_∞ < ρ` for all `t` is injective on `[0, T)`. -/
lemma smoothOval_injOn_of_C1_close (f : MvPolynomial (Fin 2) ℝ) (O : SmoothOval f) :
    ∃ ρ > 0, ∀ (γ₁ γ₁' : ℝ → ℝ × ℝ),
      (∀ t, γ₁ (t + O.T) = γ₁ t) →
      (∀ t, HasDerivAt γ₁ (γ₁' t) t) →
      (∀ t, |(γ₁ t).1 - (O.γ t).1| < ρ ∧ |(γ₁ t).2 - (O.γ t).2| < ρ) →
      (∀ t, |(γ₁' t).1 - (O.γ' t).1| < ρ ∧ |(γ₁' t).2 - (O.γ' t).2| < ρ) →
      Set.InjOn γ₁ (Set.Ico 0 O.T) := by
  have hγ_cont : Continuous O.γ := continuous_iff_continuousAt.mpr fun t ↦ (O.hderiv t).continuousAt
  have hper' : ∀ t, O.γ' (t + O.T) = O.γ' t := fun t ↦ by
    have h1 : HasDerivAt (fun u ↦ O.γ (u + O.T)) (O.γ' (t + O.T)) t := by
      have hc := (O.hderiv (t + O.T)).comp_add_const t O.T
      simpa using hc
    have h2 : (fun u ↦ O.γ (u + O.T)) = O.γ := funext O.hper
    rw [h2] at h1
    exact h1.unique (O.hderiv t)
  have hnorm_cont : Continuous (fun t ↦ (O.γ' t).1 ^ 2 + (O.γ' t).2 ^ 2) :=
    ((continuous_fst.comp O.hcont').pow 2).add ((continuous_snd.comp O.hcont').pow 2)
  obtain ⟨t_m, _, ht_m⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_of_lt O.hT)) hnorm_cont.continuousOn
  set c₁ : ℝ := (O.γ' t_m).1 ^ 2 + (O.γ' t_m).2 ^ 2
  have hc₁_pos : 0 < c₁ := by
    have hne : (O.γ' t_m).1 ≠ 0 ∨ (O.γ' t_m).2 ≠ 0 := by
      by_contra h0; push Not at h0; exact O.hγ'_ne t_m (Prod.ext h0.1 h0.2)
    rcases hne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (O.γ' t_m).1, sq_nonneg (O.γ' t_m).2]
  have hnorm_ge : ∀ t, c₁ ≤ (O.γ' t).1 ^ 2 + (O.γ' t).2 ^ 2 := fun t ↦ by
    obtain ⟨t', ht', heq⟩ := periodic_exists_Icc O.hT hper' t
    have h1 : (O.γ' t').1 ^ 2 + (O.γ' t').2 ^ 2 = (O.γ' t).1 ^ 2 + (O.γ' t).2 ^ 2 := by rw [heq]
    rw [← h1]; exact ht_m ht'
  have hM_cont : Continuous (fun t ↦ |(O.γ' t).1| + |(O.γ' t).2| + 1) :=
    ((continuous_abs.comp (continuous_fst.comp O.hcont')).add
      (continuous_abs.comp (continuous_snd.comp O.hcont'))).add continuous_const
  obtain ⟨t_M, _, ht_M⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_of_lt O.hT)) hM_cont.continuousOn
  set M' : ℝ := |(O.γ' t_M).1| + |(O.γ' t_M).2| + 1
  have hM'_pos : 0 < M' := by dsimp only [M']; linarith [abs_nonneg (O.γ' t_M).1, abs_nonneg (O.γ' t_M).2]
  have hM'_ge : ∀ t, |(O.γ' t).1| + |(O.γ' t).2| ≤ M' := fun t ↦ by
    obtain ⟨t', ht', heq⟩ := periodic_exists_Icc O.hT hper' t
    have h1 : |(O.γ' t').1| + |(O.γ' t').2| + 1 = |(O.γ' t).1| + |(O.γ' t).2| + 1 := by rw [heq]
    have h2 : |(O.γ' t').1| + |(O.γ' t').2| + 1 ≤ M' := ht_M ht'
    linarith
  have huc : UniformContinuousOn O.γ' (Set.Icc (-O.T) (2 * O.T)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous O.hcont'.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η₀, hη₀_pos, hη₀_spec⟩ := huc (c₁ / (4 * M')) (by positivity)
  set η : ℝ := min (η₀ / 2) (O.T / 3)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith [O.hT])
  have hη_le_T3 : η ≤ O.T / 3 := min_le_right _ _
  have hη_lt_η0 : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdot_ge : ∀ a t : ℝ, |t - a| ≤ η →
      c₁ / 2 ≤ (O.γ' t).1 * (O.γ' a).1 + (O.γ' t).2 * (O.γ' a).2 := by
    intro a t hta
    obtain ⟨k, hk⟩ := periodic_shift_Icc O.hT a
    set a' := a + (k : ℝ) * O.T
    set t' := t + (k : ℝ) * O.T
    have ha'_mem : a' ∈ Set.Icc (-O.T) (2 * O.T) := ⟨by linarith [hk.1, O.hT], by linarith [hk.2, O.hT]⟩
    have ht'_mem : t' ∈ Set.Icc (-O.T) (2 * O.T) := by
      have hsub : t' - a' = t - a := by dsimp only [a', t']; ring
      have habs := abs_le.mp (hsub ▸ hta)
      exact ⟨by linarith [hk.1, hη_le_T3, O.hT], by linarith [hk.2, hη_le_T3, O.hT]⟩
    have hdist_ta : dist t' a' < η₀ := by
      rw [Real.dist_eq, show t' - a' = t - a by dsimp only [a', t']; ring]
      exact lt_of_le_of_lt hta hη_lt_η0
    have hγ'_close := hη₀_spec t' ht'_mem a' ha'_mem hdist_ta
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hγ'_close
    have h1 : |(O.γ' t').1 - (O.γ' a').1| < c₁ / (4 * M') := lt_of_le_of_lt (le_max_left _ _) hγ'_close
    have h2 : |(O.γ' t').2 - (O.γ' a').2| < c₁ / (4 * M') := lt_of_le_of_lt (le_max_right _ _) hγ'_close
    have ha'_eq : O.γ' a' = O.γ' a := periodic_add_int_mul hper' k a
    have ht'_eq : O.γ' t' = O.γ' t := periodic_add_int_mul hper' k t
    rw [ha'_eq, ht'_eq] at h1 h2
    have hdiff : |((O.γ' t).1 * (O.γ' a).1 + (O.γ' t).2 * (O.γ' a).2) -
        ((O.γ' a).1 ^ 2 + (O.γ' a).2 ^ 2)| ≤ c₁ / 2 := by
      have hid : ((O.γ' t).1 * (O.γ' a).1 + (O.γ' t).2 * (O.γ' a).2) -
          ((O.γ' a).1 ^ 2 + (O.γ' a).2 ^ 2) =
          ((O.γ' t).1 - (O.γ' a).1) * (O.γ' a).1 + ((O.γ' t).2 - (O.γ' a).2) * (O.γ' a).2 := by ring
      rw [hid]
      have htri := abs_add_le (((O.γ' t).1 - (O.γ' a).1) * (O.γ' a).1)
        (((O.γ' t).2 - (O.γ' a).2) * (O.γ' a).2)
      rw [abs_mul, abs_mul] at htri
      have hb1 : |(O.γ' t).1 - (O.γ' a).1| * |(O.γ' a).1| ≤ (c₁ / (4 * M')) * |(O.γ' a).1| :=
        mul_le_mul_of_nonneg_right (le_of_lt h1) (abs_nonneg _)
      have hb2 : |(O.γ' t).2 - (O.γ' a).2| * |(O.γ' a).2| ≤ (c₁ / (4 * M')) * |(O.γ' a).2| :=
        mul_le_mul_of_nonneg_right (le_of_lt h2) (abs_nonneg _)
      have hsum : (c₁ / (4 * M')) * |(O.γ' a).1| + (c₁ / (4 * M')) * |(O.γ' a).2| ≤
          (c₁ / (4 * M')) * M' := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hM'_ge a) (by positivity)
      have hsimp : (c₁ / (4 * M')) * M' = c₁ / 4 := by field_simp [ne_of_gt hM'_pos]
      linarith [hc₁_pos]
    have habs_l := (abs_le.mp hdiff).1
    linarith [hnorm_ge a]
  -- Step 3: Compactness lower bound on `K = {(t₁, t₂) ∈ [0, T]² | η ≤ |t₁ - t₂| ≤ T - η}`.
  let K : Set (ℝ × ℝ) :=
    (Set.Icc (0 : ℝ) O.T ×ˢ Set.Icc (0 : ℝ) O.T) ∩
      {p : ℝ × ℝ | η ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ O.T - η}
  have hK_comp : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    exact (isClosed_le continuous_const (continuous_abs.comp (continuous_fst.sub continuous_snd))).inter
      (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const)
  have hK_ne : K.Nonempty := by
    refine ⟨(0, η), ⟨⟨le_refl 0, le_of_lt O.hT⟩, ⟨le_of_lt hη_pos, by linarith⟩⟩, ?_, ?_⟩
    · simp [abs_of_pos hη_pos]
    · simp [abs_of_pos hη_pos]; linarith
  let sep : ℝ × ℝ → ℝ := fun p ↦ |(O.γ p.1).1 - (O.γ p.2).1| + |(O.γ p.1).2 - (O.γ p.2).2|
  have hsep_cont : Continuous sep :=
    (continuous_abs.comp ((continuous_fst.comp (hγ_cont.comp continuous_fst)).sub
      (continuous_fst.comp (hγ_cont.comp continuous_snd)))).add
    (continuous_abs.comp ((continuous_snd.comp (hγ_cont.comp continuous_fst)).sub
      (continuous_snd.comp (hγ_cont.comp continuous_snd))))
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hK_comp.exists_isMinOn hK_ne hsep_cont.continuousOn
  set c₂ : ℝ := sep p_min
  have hc₂_pos : 0 < c₂ := by
    by_contra hle; push Not at hle
    have h0 : sep p_min = 0 := le_antisymm hle (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have h1 : (O.γ p_min.1).1 = (O.γ p_min.2).1 := by
      have : |(O.γ p_min.1).1 - (O.γ p_min.2).1| = 0 := by
        linarith [abs_nonneg ((O.γ p_min.1).1 - (O.γ p_min.2).1),
          abs_nonneg ((O.γ p_min.1).2 - (O.γ p_min.2).2)]
      linarith [abs_eq_zero.mp this]
    have h2 : (O.γ p_min.1).2 = (O.γ p_min.2).2 := by
      have : |(O.γ p_min.1).2 - (O.γ p_min.2).2| = 0 := by
        linarith [abs_nonneg ((O.γ p_min.1).1 - (O.γ p_min.2).1),
          abs_nonneg ((O.γ p_min.1).2 - (O.γ p_min.2).2)]
      linarith [abs_eq_zero.mp this]
    have hγeq : O.γ p_min.1 = O.γ p_min.2 := Prod.ext h1 h2
    have hne : p_min.1 ≠ p_min.2 := fun heq ↦ by
      have := hp_min_mem.2.1; rw [heq, sub_self, abs_zero] at this; linarith
    -- Reduce any endpoint `= O.T` to `0` by periodicity:
    have hlt1 : p_min.1 < O.T ∨ p_min.1 = O.T := lt_or_eq_of_le hp_min_mem.1.1.2
    have hlt2 : p_min.2 < O.T ∨ p_min.2 = O.T := lt_or_eq_of_le hp_min_mem.1.2.2
    rcases hlt1 with h1lt | h1eq
    · rcases hlt2 with h2lt | h2eq
      · exact hne (O.hinj ⟨hp_min_mem.1.1.1, h1lt⟩ ⟨hp_min_mem.1.2.1, h2lt⟩ hγeq)
      · rw [h2eq, show O.γ O.T = O.γ 0 by simpa using O.hper 0] at hγeq
        have hp10 : p_min.1 = 0 := O.hinj ⟨hp_min_mem.1.1.1, h1lt⟩ ⟨le_refl 0, O.hT⟩ hγeq
        have := hp_min_mem.2.2; rw [hp10, h2eq] at this
        simp [abs_of_pos O.hT] at this; linarith
    · rcases hlt2 with h2lt | h2eq
      · rw [h1eq, show O.γ O.T = O.γ 0 by simpa using O.hper 0] at hγeq
        have hp20 : p_min.2 = 0 := (O.hinj ⟨le_refl 0, O.hT⟩ ⟨hp_min_mem.1.2.1, h2lt⟩ hγeq).symm
        have := hp_min_mem.2.2; rw [h1eq, hp20] at this
        simp [abs_of_pos O.hT] at this; linarith
      · exact hne (by rw [h1eq, h2eq])
  -- Step 4: Set `ρ = min (c₁ / (4 * M')) (c₂ / 5) > 0` and conclude injectivity on `[0, T)`.
  refine ⟨min (c₁ / (4 * M')) (c₂ / 5), lt_min (by positivity) (by positivity), ?_⟩
  intro γ₁ γ₁' hper₁ hderiv₁ hclose₀ hclose₁ t₁ ht₁ t₂ ht₂ hγ₁eq
  have hρ1 : min (c₁ / (4 * M')) (c₂ / 5) ≤ c₁ / (4 * M') := min_le_left _ _
  have hρ2 : min (c₁ / (4 * M')) (c₂ / 5) ≤ c₂ / 5 := min_le_right _ _
  -- Helper: `γ₁` is injective on any pair `u, v` with `|u - v| ≤ η`.
  have hloc_inj : ∀ u v : ℝ, |u - v| ≤ η → γ₁ u = γ₁ v → u = v := by
    intro u v huv heq
    by_contra hne
    let h : ℝ → ℝ := fun t ↦ (γ₁ t).1 * (O.γ' u).1 + (γ₁ t).2 * (O.γ' u).2
    have hderiv_h : ∀ t, HasDerivAt h ((γ₁' t).1 * (O.γ' u).1 + (γ₁' t).2 * (O.γ' u).2) t := fun t ↦
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hderiv₁ t)).mul_const _).add
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hderiv₁ t)).mul_const _)
    have hderiv_pos : ∀ t, |t - u| ≤ η → 0 < (γ₁' t).1 * (O.γ' u).1 + (γ₁' t).2 * (O.γ' u).2 := by
      intro t htu
      have hge := hdot_ge u t htu
      have hc := hclose₁ t
      have h1 : |(γ₁' t).1 - (O.γ' t).1| < c₁ / (4 * M') := lt_of_lt_of_le hc.1 hρ1
      have h2 : |(γ₁' t).2 - (O.γ' t).2| < c₁ / (4 * M') := lt_of_lt_of_le hc.2 hρ1
      have hdiff : |((γ₁' t).1 * (O.γ' u).1 + (γ₁' t).2 * (O.γ' u).2) -
          ((O.γ' t).1 * (O.γ' u).1 + (O.γ' t).2 * (O.γ' u).2)| ≤ c₁ / 4 := by
        have hid : ((γ₁' t).1 * (O.γ' u).1 + (γ₁' t).2 * (O.γ' u).2) -
            ((O.γ' t).1 * (O.γ' u).1 + (O.γ' t).2 * (O.γ' u).2) =
            ((γ₁' t).1 - (O.γ' t).1) * (O.γ' u).1 + ((γ₁' t).2 - (O.γ' t).2) * (O.γ' u).2 := by ring
        rw [hid]
        have htri := abs_add_le (((γ₁' t).1 - (O.γ' t).1) * (O.γ' u).1)
          (((γ₁' t).2 - (O.γ' t).2) * (O.γ' u).2)
        rw [abs_mul, abs_mul] at htri
        have hb1 : |(γ₁' t).1 - (O.γ' t).1| * |(O.γ' u).1| ≤ (c₁ / (4 * M')) * |(O.γ' u).1| :=
          mul_le_mul_of_nonneg_right (le_of_lt h1) (abs_nonneg _)
        have hb2 : |(γ₁' t).2 - (O.γ' t).2| * |(O.γ' u).2| ≤ (c₁ / (4 * M')) * |(O.γ' u).2| :=
          mul_le_mul_of_nonneg_right (le_of_lt h2) (abs_nonneg _)
        have hsum : (c₁ / (4 * M')) * |(O.γ' u).1| + (c₁ / (4 * M')) * |(O.γ' u).2| ≤
            (c₁ / (4 * M')) * M' := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hM'_ge u) (by positivity)
        have hsimp : (c₁ / (4 * M')) * M' = c₁ / 4 := by field_simp [ne_of_gt hM'_pos]
        linarith
      linarith [(abs_le.mp hdiff).1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope h _ hlt
        (fun t _ ↦ (hderiv_h t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv_h t)
      have hξ_close : |ξ - u| ≤ η := by
        rw [abs_of_pos (by linarith [hξ.1])]
        have := (abs_le.mp huv).1; linarith [hξ.2]
      have hpos := hderiv_pos ξ hξ_close
      have hh_eq : h v = h u := by dsimp only [h]; rw [heq]
      rw [hh_eq, sub_self, zero_div] at hξ_eq; linarith
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope h _ hgt
        (fun t _ ↦ (hderiv_h t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv_h t)
      have hξ_close : |ξ - u| ≤ η := by
        rw [abs_of_neg (by linarith [hξ.2])]
        have := (abs_le.mp huv).2; linarith [hξ.1]
      have hpos := hderiv_pos ξ hξ_close
      have hh_eq : h u = h v := by dsimp only [h]; rw [heq]
      rw [hh_eq, sub_self, zero_div] at hξ_eq; linarith
  by_cases hsmall : |t₁ - t₂| ≤ η
  · exact hloc_inj t₁ t₂ hsmall hγ₁eq
  · push Not at hsmall
    by_cases hlarge : O.T - η < |t₁ - t₂|
    · exfalso
      rcases lt_or_gt_of_ne (show t₁ ≠ t₂ by intro h; rw [h, sub_self, abs_zero] at hsmall; linarith) with hlt | hgt
      · rw [abs_of_neg (by linarith)] at hlarge
        have hclose : |(t₁ + O.T) - t₂| ≤ η := by
          rw [abs_of_pos (by linarith [ht₁.1, ht₂.2])]; linarith
        have heq' : γ₁ (t₁ + O.T) = γ₁ t₂ := by rw [hper₁, hγ₁eq]
        have := hloc_inj (t₁ + O.T) t₂ hclose heq'
        linarith [ht₁.1, ht₂.2]
      · rw [abs_of_pos (by linarith)] at hlarge
        have hclose : |t₁ - (t₂ + O.T)| ≤ η := by
          rw [abs_of_neg (by linarith [ht₁.2, ht₂.1])]; linarith
        have heq' : γ₁ t₁ = γ₁ (t₂ + O.T) := by rw [hper₁, hγ₁eq]
        have := hloc_inj t₁ (t₂ + O.T) hclose heq'
        linarith [ht₁.2, ht₂.1]
    · push Not at hlarge
      exfalso
      have hmemK : (t₁, t₂) ∈ K :=
        ⟨⟨⟨ht₁.1, le_of_lt ht₁.2⟩, ⟨ht₂.1, le_of_lt ht₂.2⟩⟩, le_of_lt hsmall, hlarge⟩
      have hsep_ge : c₂ ≤ sep (t₁, t₂) := hp_min hmemK
      have hc1 := hclose₀ t₁
      have hc2 := hclose₀ t₂
      have h1 : |(O.γ t₁).1 - (O.γ t₂).1| ≤ |(γ₁ t₁).1 - (O.γ t₁).1| + |(γ₁ t₂).1 - (O.γ t₂).1| := by
        have hid : (O.γ t₁).1 - (O.γ t₂).1 = -((γ₁ t₁).1 - (O.γ t₁).1) + ((γ₁ t₂).1 - (O.γ t₂).1) := by
          have := congr_arg Prod.fst hγ₁eq; linarith
        rw [hid]; calc |-((γ₁ t₁).1 - (O.γ t₁).1) + ((γ₁ t₂).1 - (O.γ t₂).1)|
            ≤ |-((γ₁ t₁).1 - (O.γ t₁).1)| + |(γ₁ t₂).1 - (O.γ t₂).1| := abs_add_le _ _
          _ = |(γ₁ t₁).1 - (O.γ t₁).1| + |(γ₁ t₂).1 - (O.γ t₂).1| := by rw [abs_neg]
      have h2 : |(O.γ t₁).2 - (O.γ t₂).2| ≤ |(γ₁ t₁).2 - (O.γ t₁).2| + |(γ₁ t₂).2 - (O.γ t₂).2| := by
        have hid : (O.γ t₁).2 - (O.γ t₂).2 = -((γ₁ t₁).2 - (O.γ t₁).2) + ((γ₁ t₂).2 - (O.γ t₂).2) := by
          have := congr_arg Prod.snd hγ₁eq; linarith
        rw [hid]; calc |-((γ₁ t₁).2 - (O.γ t₁).2) + ((γ₁ t₂).2 - (O.γ t₂).2)|
            ≤ |-((γ₁ t₁).2 - (O.γ t₁).2)| + |(γ₁ t₂).2 - (O.γ t₂).2| := abs_add_le _ _
          _ = |(γ₁ t₁).2 - (O.γ t₁).2| + |(γ₁ t₂).2 - (O.γ t₂).2| := by rw [abs_neg]
      dsimp only [sep] at hsep_ge
      linarith [lt_of_lt_of_le hc1.1 hρ2, lt_of_lt_of_le hc2.1 hρ2,
        lt_of_lt_of_le hc1.2 hρ2, lt_of_lt_of_le hc2.2 hρ2]

/-- **1D Unique Zero on `(-δ, δ)` with MVT Bounds**:
If `φ : ℝ → ℝ` has derivative `φ'` on `[-δ, δ]` with `∀ s ∈ [-δ, δ], c ≤ |φ' s|` (`c > 0`),
`φ'` continuous on `[-δ, δ]`, and `|φ 0| < c * δ`, then there is a unique `s₀ ∈ (-δ, δ)` with
`φ s₀ = 0`, and it satisfies `|s₀| ≤ |φ 0| / c`. -/
lemma existsUnique_zero_of_abs_deriv_ge {φ φ' : ℝ → ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c)
    (hderiv : ∀ s ∈ Set.Icc (-δ) δ, HasDerivAt φ (φ' s) s)
    (hcont' : ContinuousOn φ' (Set.Icc (-δ) δ))
    (hge : ∀ s ∈ Set.Icc (-δ) δ, c ≤ |φ' s|)
    (h0 : |φ 0| < c * δ) :
    (∃ s₀ ∈ Set.Ioo (-δ) δ, φ s₀ = 0 ∧ |s₀| ≤ |φ 0| / c) ∧
    (∀ s₁ ∈ Set.Icc (-δ) δ, ∀ s₂ ∈ Set.Icc (-δ) δ, φ s₁ = 0 → φ s₂ = 0 → s₁ = s₂) := by
  have hcont : ContinuousOn φ (Set.Icc (-δ) δ) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
  -- Since `φ'` is continuous and nowhere zero on `[-δ, δ]`, `φ'` has constant sign on `[-δ, δ]`.
  have hsign : (∀ s ∈ Set.Icc (-δ) δ, c ≤ φ' s) ∨ (∀ s ∈ Set.Icc (-δ) δ, φ' s ≤ -c) := by
    have h0ge := hge 0 h0_mem
    rcases le_or_gt 0 (φ' 0) with hpos0 | hneg0
    · left
      intro s hs
      have hs_abs := hge s hs
      by_contra hlt; push Not at hlt
      have hs_neg : φ' s ≤ -c := by
        rcases le_or_gt 0 (φ' s) with h | h
        · rw [abs_of_nonneg h] at hs_abs; linarith
        · rw [abs_of_neg h] at hs_abs; linarith
      have h0_pos : c ≤ φ' 0 := by rwa [abs_of_nonneg hpos0] at h0ge
      -- IVT between `0` and `s` gives `φ' ξ = 0`, contradicting `c ≤ |φ' ξ|`.
      rcases le_total 0 s with hle | hle
      · have hsub : Set.Icc 0 s ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨by linarith [hu.1], le_trans hu.2 hs.2⟩
        obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hle (hcont'.mono hsub) (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
        have := hge ξ (hsub hξ); rw [hξ0, abs_zero] at this; linarith
      · have hsub : Set.Icc s 0 ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨le_trans hs.1 hu.1, by linarith [hu.2]⟩
        obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hle (hcont'.mono hsub) (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
        have := hge ξ (hsub hξ); rw [hξ0, abs_zero] at this; linarith
    · right
      intro s hs
      have hs_abs := hge s hs
      by_contra hgt; push Not at hgt
      have hs_pos : c ≤ φ' s := by
        rcases le_or_gt 0 (φ' s) with h | h
        · rw [abs_of_nonneg h] at hs_abs; linarith
        · rw [abs_of_neg h] at hs_abs; linarith
      have h0_neg : φ' 0 ≤ -c := by rw [abs_of_neg hneg0] at h0ge; linarith
      rcases le_total 0 s with hle | hle
      · have hsub : Set.Icc 0 s ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨by linarith [hu.1], le_trans hu.2 hs.2⟩
        obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hle (hcont'.mono hsub) (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
        have := hge ξ (hsub hξ); rw [hξ0, abs_zero] at this; linarith
      · have hsub : Set.Icc s 0 ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨le_trans hs.1 hu.1, by linarith [hu.2]⟩
        obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hle (hcont'.mono hsub) (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
        have := hge ξ (hsub hξ); rw [hξ0, abs_zero] at this; linarith
  -- MVT lower bound: `c * |s₁ - s₂| ≤ |φ s₁ - φ s₂|` for all `s₁, s₂ ∈ [-δ, δ]`.
  have hmvt : ∀ s₁ ∈ Set.Icc (-δ) δ, ∀ s₂ ∈ Set.Icc (-δ) δ,
      c * |s₁ - s₂| ≤ |φ s₁ - φ s₂| := by
    intro s₁ hs₁ s₂ hs₂
    by_cases heq : s₁ = s₂
    · simp [heq]
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨le_trans hs₁.1 hu.1, le_trans hu.2 hs₂.2⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (hcont.mono hsub)
          (fun u hu ↦ hderiv u (hsub (Set.Ioo_subset_Icc_self hu)))
        have hξ_ge := hge ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have hne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        have hmul := (eq_div_iff hne).mp hξ_eq
        have habs : |φ s₁ - φ s₂| = |φ' ξ| * |s₁ - s₂| := by
          rw [abs_sub_comm (φ s₁), abs_sub_comm s₁, ← abs_mul, hmul]
        rw [habs]; exact mul_le_mul_of_nonneg_right hξ_ge (abs_nonneg _)
      · have hsub : Set.Icc s₂ s₁ ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨le_trans hs₂.1 hu.1, le_trans hu.2 hs₁.2⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hgt (hcont.mono hsub)
          (fun u hu ↦ hderiv u (hsub (Set.Ioo_subset_Icc_self hu)))
        have hξ_ge := hge ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have hne : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
        have hmul := (eq_div_iff hne).mp hξ_eq
        have habs : |φ s₁ - φ s₂| = |φ' ξ| * |s₁ - s₂| := by
          rw [← abs_mul, hmul]
        rw [habs]; exact mul_le_mul_of_nonneg_right hξ_ge (abs_nonneg _)
  have huniq : ∀ s₁ ∈ Set.Icc (-δ) δ, ∀ s₂ ∈ Set.Icc (-δ) δ, φ s₁ = 0 → φ s₂ = 0 → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ h1 h2
    have hle := hmvt s₁ hs₁ s₂ hs₂
    rw [h1, h2, sub_self, abs_zero] at hle
    have habs0 : |s₁ - s₂| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
    linarith [abs_eq_zero.mp habs0]
  refine ⟨?_, huniq⟩
  -- Existence by IVT on `[-δ, δ]`, using the constant sign of `φ'`.
  have hex : ∃ s₀ ∈ Set.Icc (-δ) δ, φ s₀ = 0 := by
    rcases hsign with hpos | hneg
    · have hplus : 0 < φ δ := by
        have hsub : Set.Icc 0 δ ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hδ (hcont.mono hsub)
          (fun u hu ↦ hderiv u (hsub (Set.Ioo_subset_Icc_self hu)))
        have h1 : φ δ - φ 0 = φ' ξ * δ := by
          rw [sub_zero] at hξ_eq; have := (eq_div_iff (ne_of_gt hδ)).mp hξ_eq; linarith
        have h2 := hpos ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have h3 := (abs_lt.mp h0).1
        nlinarith
      have hminus : φ (-δ) < 0 := by
        have hsub : Set.Icc (-δ) 0 ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith : -δ < 0) (hcont.mono hsub)
          (fun u hu ↦ hderiv u (hsub (Set.Ioo_subset_Icc_self hu)))
        have h1 : φ 0 - φ (-δ) = φ' ξ * δ := by
          have := (eq_div_iff (show (0 : ℝ) - (-δ) ≠ 0 by linarith)).mp hξ_eq; linarith
        have h2 := hpos ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have h3 := (abs_lt.mp h0).2
        nlinarith
      exact intermediate_value_Icc (by linarith) hcont ⟨le_of_lt hminus, le_of_lt hplus⟩
    · have hplus : φ δ < 0 := by
        have hsub : Set.Icc 0 δ ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hδ (hcont.mono hsub)
          (fun u hu ↦ hderiv u (hsub (Set.Ioo_subset_Icc_self hu)))
        have h1 : φ δ - φ 0 = φ' ξ * δ := by
          rw [sub_zero] at hξ_eq; have := (eq_div_iff (ne_of_gt hδ)).mp hξ_eq; linarith
        have h2 := hneg ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have h3 := (abs_lt.mp h0).2
        nlinarith
      have hminus : 0 < φ (-δ) := by
        have hsub : Set.Icc (-δ) 0 ⊆ Set.Icc (-δ) δ := fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith : -δ < 0) (hcont.mono hsub)
          (fun u hu ↦ hderiv u (hsub (Set.Ioo_subset_Icc_self hu)))
        have h1 : φ 0 - φ (-δ) = φ' ξ * δ := by
          have := (eq_div_iff (show (0 : ℝ) - (-δ) ≠ 0 by linarith)).mp hξ_eq; linarith
        have h2 := hneg ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have h3 := (abs_lt.mp h0).1
        nlinarith
      exact intermediate_value_Icc' (by linarith) hcont ⟨le_of_lt hplus, le_of_lt hminus⟩
  obtain ⟨s₀, hs₀_mem, hs₀_zero⟩ := hex
  have hbound : |s₀| ≤ |φ 0| / c := by
    have h1 := hmvt s₀ hs₀_mem 0 h0_mem
    rw [sub_zero, hs₀_zero, zero_sub, abs_neg] at h1
    exact (le_div_iff₀ hc).mpr (by linarith)
  have hs₀_lt : |s₀| < δ := lt_of_le_of_lt hbound ((div_lt_iff₀ hc).mpr (by linarith))
  exact ⟨s₀, abs_lt.mp hs₀_lt, hs₀_zero, hbound⟩


/-- Uniform bound on `ℝ × [-1, 1]` for a continuous function periodic in the first variable. -/
lemma exists_bound_periodic_prod {T : ℝ} (hT : 0 < T) {G : ℝ × ℝ → ℝ}
    (hG : Continuous G) (hper : ∀ t s, G (t + T, s) = G (t, s)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, ∀ s ∈ Set.Icc (-1 : ℝ) 1, |G (t, s)| ≤ M := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-1 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, le_of_lt hT⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := hK_comp.exists_isMaxOn hK_ne (hG.abs).continuousOn
  refine ⟨max |G p₀| 1, le_max_right _ _, fun t s hs ↦ ?_⟩
  obtain ⟨k, hk0, hk1⟩ := periodic_shift_Icc hT t
  have hshift : ∀ n : ℤ, G (t + (n : ℝ) * T, s) = G (t, s) := fun n ↦
    periodic_add_int_mul (g := fun u ↦ G (u, s)) (fun u ↦ hper u s) n t
  have hmem : (t + (k : ℝ) * T, s) ∈ K := ⟨⟨hk0, hk1⟩, hs⟩
  rw [← hshift k]
  exact le_trans (hp₀ hmem) (le_max_left _ _)

/-- Uniform continuity at `s = 0` on `ℝ × [-δ, δ]` for a continuous function periodic in `t`. -/
lemma exists_delta_uniform_small_at_zero {T : ℝ} (hT : 0 < T) {G : ℝ × ℝ → ℝ}
    (hG : Continuous G) (hper : ∀ t s, G (t + T, s) = G (t, s)) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (-δ) δ, |G (t, s) - G (t, 0)| < η := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (-1 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc := hK_comp.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨δ₁, hδ₁, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  let δ : ℝ := min 1 (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min one_pos (half_pos hδ₁)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ_pos, hδ_le1, fun t s hs ↦ ?_⟩
  obtain ⟨k, hk0, hk1⟩ := periodic_shift_Icc hT t
  have hshift : ∀ u : ℝ, G (t + (k : ℝ) * T, u) = G (t, u) := fun u ↦
    periodic_add_int_mul (g := fun v ↦ G (v, u)) (fun v ↦ hper v u) k t
  rw [← hshift s, ← hshift 0]
  have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h01 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem1 : (t + (k : ℝ) * T, s) ∈ K := ⟨⟨hk0, hk1⟩, hs1⟩
  have hmem2 : (t + (k : ℝ) * T, (0 : ℝ)) ∈ K := ⟨⟨hk0, hk1⟩, h01⟩
  have hdt : dist (t + (k : ℝ) * T, s) (t + (k : ℝ) * T, (0 : ℝ)) < δ₁ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg s)]
    have habs : |s| ≤ δ := abs_le.mpr hs
    exact lt_of_le_of_lt habs (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁))
  simpa [Real.dist_eq] using hdist _ hmem1 _ hmem2 hdt

/-- Margin `r_W > 0` around the compact range of a `SmoothOval` inside an open superset `W`. -/
lemma exists_margin_of_open_superset {f : MvPolynomial (Fin 2) ℝ} (O : SmoothOval f)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hγW : Set.range O.γ ⊆ W) :
    ∃ r_W : ℝ, 0 < r_W ∧
      ∀ t : ℝ, ∀ p : ℝ × ℝ, |p.1 - (O.γ t).1| < r_W → |p.2 - (O.γ t).2| < r_W → p ∈ W := by
  by_cases hWc : Wᶜ.Nonempty
  · have hγ_cont : Continuous O.γ := continuous_iff_continuousAt.mpr fun t ↦ (O.hderiv t).continuousAt
    let d : ℝ → ℝ := fun t ↦ Metric.infDist (O.γ t) Wᶜ
    have hd_cont : Continuous d := (Metric.continuous_infDist_pt Wᶜ).comp hγ_cont
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (le_of_lt O.hT)) hd_cont.continuousOn
    have hd_pos : 0 < d t₀ := by
      have hnot : O.γ t₀ ∉ Wᶜ := fun h ↦ h (hγW ⟨t₀, rfl⟩)
      exact (hW_open.isClosed_compl.notMem_iff_infDist_pos hWc).mp hnot
    refine ⟨d t₀, hd_pos, fun t p h1 h2 ↦ ?_⟩
    by_contra hpW
    have hpWc : p ∈ Wᶜ := hpW
    obtain ⟨t', ht', heq⟩ := periodic_exists_Icc O.hT O.hper t
    have hinf_ge : d t₀ ≤ Metric.infDist (O.γ t) Wᶜ := by
      have : Metric.infDist (O.γ t) Wᶜ = d t' := by simp [d, heq]
      rw [this]; exact ht₀ ht'
    have hinf_le : Metric.infDist (O.γ t) Wᶜ ≤ dist (O.γ t) p :=
      Metric.infDist_le_dist_of_mem hpWc
    have hdist_lt : dist (O.γ t) p < d t₀ := by
      rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt h1 h2
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hWc
    refine ⟨1, one_pos, fun _ p _ _ ↦ ?_⟩
    by_contra h
    exact Set.notMem_empty p (hWc ▸ h)

end LogarithmicRigidity
