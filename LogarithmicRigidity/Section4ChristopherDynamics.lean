/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib
import ChallengeDefs
import LogarithmicRigidity.FormalSeparatrix
import LogarithmicRigidity.Section4UpperBound

/-!
# Section 4: Christopher's Vector Field & Limit-Cycle Sharpness Core

Given any smooth real degree-`m` (`m ≥ 2`) algebraic curve `f(x, y) = 0` whose affine ovals
lie in `{x + M > 0}`, defines Christopher's degree-`m` planar polynomial vector field
`𝒳_{f, M, α, β} = (-(x + M) f_y + α f) ∂_x + ((x + M) f_x + β f) ∂_y`
and proves unconditionally over Mathlib:
1. `christopherVF_invariance`: `P f_x + Q f_y = (α f_x + β f_y) f`.
2. `christopherVF_isStandardDeg`: `max (deg P) (deg Q) = m`.
3. `christopherVF_integral_zero_off_curve`: for ANY periodic orbit `γ₁` of `𝒳_{f, M, α, β}`
   staying in `{x + M > 0}` and disjoint from `{f = 0}` with `α ≠ 0`,
   `∫ t in (0 : ℝ)..T₁, deriv (fun s ↦ (γ₁ s).2) t / ((γ₁ t).1 + M) = 0`.
4. `hamiltonian_reparam_isPeriodicOrbit`: any `T_H`-periodic orbit of `(-f_y, f_x)` on
   `{f = 0} ∩ {x + M > 0}` reparameterizes by `ds/dt = x(s) + M` to a periodic orbit of
   `christopherVF f M α β` with the exact same image.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-- Continuity of evaluating a bivariate polynomial along continuous coordinate curves. -/
private lemma continuous_eval_mvPoly2 {α : Type*} [TopologicalSpace α]
    (p : MvPolynomial (Fin 2) ℝ) {x y : α → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t ↦ MvPolynomial.eval ![x t, y t] p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    fin_cases i
    · exact hp.mul hx
    · exact hp.mul hy

/-- Chain rule for evaluating a bivariate polynomial along differentiable coordinate curves. -/
private lemma hasDerivAt_eval_mvPoly2 (p : MvPolynomial (Fin 2) ℝ) {x y : ℝ → ℝ}
    {x' y' t : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![x s, y s] p)
      (x' * MvPolynomial.eval ![x t, y t] (pderiv 0 p) +
       y' * MvPolynomial.eval ![x t, y t] (pderiv 1 p)) t := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C, pderiv_C, map_zero, mul_zero, add_zero]
    exact hasDerivAt_const t r
  | add p q hp hq =>
    have h := hp.add hq
    convert h using 1
    · ext s; simp [map_add]
    · simp only [map_add]; ring
  | mul_X p i hp =>
    have hX : HasDerivAt (fun s ↦ MvPolynomial.eval ![x s, y s] (MvPolynomial.X i))
        (if i = 0 then x' else y') t := by
      fin_cases i
      · simpa using hx
      · simpa using hy
    have h := hp.mul hX
    convert h using 1
    · ext s; simp [map_mul]
    · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X]
      fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

/-- Christopher's degree-`m` real planar polynomial vector field associated to a curve `f(x, y) = 0`,
horizontal shift `M : ℝ`, and real parameters `α, β : ℝ`:
`P(x, y) = -(x + M) f_y(x, y) + α f(x, y)`, `Q(x, y) = (x + M) f_x(x, y) + β f(x, y)`. -/
noncomputable def christopherVF (f : MvPolynomial (Fin 2) ℝ) (M α β : ℝ) : PlanarPolyVF where
  P := -(X 0 + C M) * pderiv 1 f + C α * f
  Q := (X 0 + C M) * pderiv 0 f + C β * f

/-- Algebraic invariance identity: `P f_x + Q f_y = (α f_x + β f_y) f`. -/
lemma christopherVF_invariance (f : MvPolynomial (Fin 2) ℝ) (M α β : ℝ) :
    (christopherVF f M α β).P * pderiv 0 f + (christopherVF f M α β).Q * pderiv 1 f =
      (C α * pderiv 0 f + C β * pderiv 1 f) * f := by
  dsimp only [christopherVF]
  ring

/-- Auxiliary total-degree bound for partial derivatives: `(pderiv i f).totalDegree ≤ f.totalDegree - 1`. -/
private lemma totalDegree_pderiv_le_pred {f : MvPolynomial (Fin 2) ℝ} (i : Fin 2) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  rw [totalDegree]
  refine Finset.sup_le fun e he ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at he
  have hne : f.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
  have hle := le_totalDegree (mem_support_iff.mpr hne)
  have hsum : (e + Finsupp.single i 1).sum (fun _ k ↦ k) = e.sum (fun _ k ↦ k) + 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> simp <;> omega
  omega

/-- If `f` has total degree `m ≥ 1` and leading `x^m` coefficient `c ≠ 0` with `m * c + β * c ≠ 0`,
then `christopherVF f M α β` has standard affine degree `m`. -/
lemma christopherVF_isStandardDeg {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin 2) ℝ} (hf_deg : f.totalDegree = m) (M α β : ℝ)
    (hlead : (m : ℝ) * f.coeff (Finsupp.single 0 m) + β * f.coeff (Finsupp.single 0 m) ≠ 0) :
    (christopherVF f M α β).IsStandardDeg m := by
  unfold PlanarPolyVF.IsStandardDeg christopherVF
  have hXM_deg : (X 0 + C M : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    le_trans (totalDegree_add _ _) (max_le (by simp) (by simp))
  have hnegXM_deg : (-(X 0 + C M) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [totalDegree_neg]; exact hXM_deg
  have hP_le : (-(X 0 + C M) * pderiv 1 f + C α * f).totalDegree ≤ m := by
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · have h1 := totalDegree_mul (-(X 0 + C M)) (pderiv 1 f)
      have h2 := totalDegree_pderiv_le_pred (f := f) 1
      omega
    · have h1 := totalDegree_mul (C α) f
      rw [totalDegree_C, zero_add] at h1
      omega
  have hQ_le : ((X 0 + C M) * pderiv 0 f + C β * f).totalDegree ≤ m := by
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · have h1 := totalDegree_mul (X 0 + C M) (pderiv 0 f)
      have h2 := totalDegree_pderiv_le_pred (f := f) 0
      omega
    · have h1 := totalDegree_mul (C β) f
      rw [totalDegree_C, zero_add] at h1
      omega
  have hQ_ge : m ≤ ((X 0 + C M) * pderiv 0 f + C β * f).totalDegree := by
    have hcoeff : ((X 0 + C M) * pderiv 0 f + C β * f).coeff (Finsupp.single 0 m) =
        (m : ℝ) * f.coeff (Finsupp.single 0 m) + β * f.coeff (Finsupp.single 0 m) := by
      rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, coeff_C_mul, coeff_C_mul, coeff_X_mul']
      have hmem0 : (0 : Fin 2) ∈ (Finsupp.single (0 : Fin 2) m).support := by
        rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]; omega
      rw [ite_eq_left hmem0, coeff_pderiv, coeff_pderiv]
      have hsub : Finsupp.single (0 : Fin 2) m - Finsupp.single 0 1 + Finsupp.single 0 1 =
          Finsupp.single 0 m := by
        refine Finsupp.ext fun i ↦ ?_
        fin_cases i <;> simp; omega
      have h0_val : ((Finsupp.single (0 : Fin 2) m - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0) + 1 = m := by
        simp; omega
      have hhi : f.coeff (Finsupp.single 0 m + Finsupp.single 0 1) = 0 := by
        by_contra hne
        have hle := le_totalDegree (mem_support_iff.mpr hne)
        have hsum : (Finsupp.single (0 : Fin 2) m + Finsupp.single 0 1).sum (fun _ k ↦ k) = m + 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp
        omega
      have h0_cast : (((Finsupp.single (0 : Fin 2) m - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast h0_val
      rw [hsub, h0_cast, hhi]
      ring
    have hmem : Finsupp.single (0 : Fin 2) m ∈ ((X 0 + C M) * pderiv 0 f + C β * f).support := by
      rw [mem_support_iff, hcoeff]; exact hlead
    have hle := le_totalDegree hmem
    rw [Finsupp.sum_single_index (by simp)] at hle
    exact hle
  exact le_antisymm (max_le hP_le hQ_le) (le_max_of_le_right hQ_ge)

/-- Exact 1D logarithmic-derivative identity for Christopher's vector field:
for ANY periodic orbit `γ₁` of `christopherVF f M α β` (with `α ≠ 0`) that stays in
`{x + M > 0}` and disjoint from `{f = 0}`, the weighted line integral
`∫ t in (0 : ℝ)..T₁, deriv (fun s ↦ (γ₁ s).2) t / ((γ₁ t).1 + M)` vanishes identically! -/
theorem christopherVF_integral_zero_off_curve
    (f : MvPolynomial (Fin 2) ℝ) (M α β : ℝ) (hα : α ≠ 0)
    {T₁ : ℝ} {γ₁ : ℝ → ℝ × ℝ} (hper : (christopherVF f M α β).IsPeriodicOrbit T₁ γ₁)
    (hposM : ∀ t, 0 < (γ₁ t).1 + M)
    (hnef : ∀ t, eval ![(γ₁ t).1, (γ₁ t).2] f ≠ 0) :
    ∫ t in (0 : ℝ)..T₁, deriv (fun s ↦ (γ₁ s).2) t / ((γ₁ t).1 + M) = 0 := by
  rcases hper with ⟨hT₁, hx_d, hy_d, hshift, _⟩
  let x : ℝ → ℝ := fun t ↦ (γ₁ t).1
  let y : ℝ → ℝ := fun t ↦ (γ₁ t).2
  have hx_d' : ∀ t, HasDerivAt x (eval ![x t, y t] (christopherVF f M α β).P) t := hx_d
  have hy_d' : ∀ t, HasDerivAt y (eval ![x t, y t] (christopherVF f M α β).Q) t := hy_d
  let g : ℝ → ℝ := fun t ↦ eval ![x t, y t] f
  let gx : ℝ → ℝ := fun t ↦ eval ![x t, y t] (pderiv 0 f)
  let gy : ℝ → ℝ := fun t ↦ eval ![x t, y t] (pderiv 1 f)
  -- Derivative of `g(t) = f(x(t), y(t))` along the orbit: `g'(t) = (α gx(t) + β gy(t)) * g(t)`.
  have hg_deriv : ∀ t, HasDerivAt g ((α * gx t + β * gy t) * g t) t := by
    intro t
    have hchain := hasDerivAt_eval_mvPoly2 f (hx_d' t) (hy_d' t)
    have hinv : eval ![x t, y t] (christopherVF f M α β).P * gx t +
        eval ![x t, y t] (christopherVF f M α β).Q * gy t =
        (α * gx t + β * gy t) * g t := by
      have h := congr_arg (eval ![x t, y t]) (christopherVF_invariance f M α β)
      simp only [map_add, map_mul, eval_C] at h
      exact h
    rwa [hinv] at hchain
  -- Exact algebraic cancellation: `(α gx + β gy) = (α y' - β x') / (x + M)`.
  have hcancel : ∀ t, α * gx t + β * gy t =
      (α * eval ![x t, y t] (christopherVF f M α β).Q -
       β * eval ![x t, y t] (christopherVF f M α β).P) / (x t + M) := by
    intro t
    have hxm : x t + M ≠ 0 := ne_of_gt (hposM t)
    rw [eq_div_iff hxm]
    dsimp only [christopherVF, gx, gy, g, x, y]
    simp only [map_add, map_mul, map_neg, eval_X, eval_C, Matrix.cons_val_zero]
    ring
  -- Define `Φ(t) = log (g(t)) + β * log (x(t) + M)`; then `Φ'(t) = α * (y'(t) / (x(t) + M))`.
  let Φ : ℝ → ℝ := fun t ↦ Real.log (g t) + β * Real.log (x t + M)
  have hΦ_deriv : ∀ t, HasDerivAt Φ (α * (deriv y t / (x t + M))) t := by
    intro t
    have hg_ne : g t ≠ 0 := hnef t
    have hxm_pos : 0 < x t + M := hposM t
    have hxm_ne : x t + M ≠ 0 := ne_of_gt hxm_pos
    have hlogg : HasDerivAt (fun s ↦ Real.log (g s)) (((α * gx t + β * gy t) * g t) / g t) t :=
      (hg_deriv t).log hg_ne
    have hlogg' : HasDerivAt (fun s ↦ Real.log (g s)) (α * gx t + β * gy t) t := by
      rwa [mul_div_cancel_right₀ _ hg_ne] at hlogg
    have hxm_d : HasDerivAt (fun s ↦ x s + M) (eval ![x t, y t] (christopherVF f M α β).P) t :=
      (hx_d' t).add_const M
    have hlogxm : HasDerivAt (fun s ↦ β * Real.log (x s + M))
        (β * (eval ![x t, y t] (christopherVF f M α β).P / (x t + M))) t :=
      (hxm_d.log hxm_ne).const_mul β
    have hsum := hlogg'.add hlogxm
    have hy'_eq : deriv y t = eval ![x t, y t] (christopherVF f M α β).Q := (hy_d' t).deriv
    convert hsum using 1
    rw [hcancel t, hy'_eq]
    field_simp [hxm_ne]
    ring
  -- Continuous integrand `t ↦ α * (deriv y t / (x t + M))`.
  have hcont_x : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_d' t).continuousAt
  have hcont_y : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_d' t).continuousAt
  have hcont_int : Continuous (fun t ↦ α * (deriv y t / (x t + M))) := by
    have hdy_eq : ∀ t, deriv y t = eval ![x t, y t] (christopherVF f M α β).Q :=
      fun t ↦ (hy_d' t).deriv
    simp_rw [hdy_eq]
    refine continuous_const.mul (Continuous.div ?_ (hcont_x.add continuous_const)
      (fun t ↦ ne_of_gt (hposM t)))
    exact continuous_eval_mvPoly2 (christopherVF f M α β).Q hcont_x hcont_y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hΦ_deriv t) (hcont_int.intervalIntegrable 0 T₁)
  have hΦ_per : Φ T₁ = Φ 0 := by
    have h0 := hshift 0
    rw [zero_add] at h0
    simp only [Φ, g, x, y, h0]
  rw [hΦ_per, sub_self, intervalIntegral.integral_const_mul] at hftc
  exact (mul_eq_zero.mp hftc).resolve_left hα

/-! ### Invariance dichotomy, Hamiltonian reparameterization, and large-`M` integral non-vanishing -/

/-- Along any differentiable orbit `γ₁` of `christopherVF f M α β`, the polynomial `f` either
vanishes identically on `γ₁` or never vanishes on `γ₁`. -/
lemma christopherVF_zero_or_ne_zero_on_orbit
    (f : MvPolynomial (Fin 2) ℝ) (M α β : ℝ) {γ₁ : ℝ → ℝ × ℝ}
    (hx_d : ∀ t, HasDerivAt (fun s ↦ (γ₁ s).1) (eval ![(γ₁ t).1, (γ₁ t).2] (christopherVF f M α β).P) t)
    (hy_d : ∀ t, HasDerivAt (fun s ↦ (γ₁ s).2) (eval ![(γ₁ t).1, (γ₁ t).2] (christopherVF f M α β).Q) t) :
    (∀ t, eval ![(γ₁ t).1, (γ₁ t).2] f = 0) ∨ (∀ t, eval ![(γ₁ t).1, (γ₁ t).2] f ≠ 0) := by
  let x : ℝ → ℝ := fun t ↦ (γ₁ t).1
  let y : ℝ → ℝ := fun t ↦ (γ₁ t).2
  let g : ℝ → ℝ := fun t ↦ eval ![x t, y t] f
  let a : ℝ → ℝ := fun t ↦ α * eval ![x t, y t] (pderiv 0 f) + β * eval ![x t, y t] (pderiv 1 f)
  have hcont_x : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_d t).continuousAt
  have hcont_y : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
  have hcont_a : Continuous a :=
    (continuous_const.mul (continuous_eval_mvPoly2 (pderiv 0 f) hcont_x hcont_y)).add
      (continuous_const.mul (continuous_eval_mvPoly2 (pderiv 1 f) hcont_x hcont_y))
  have hg_deriv : ∀ t, HasDerivAt g (a t * g t) t := by
    intro t
    have hchain := hasDerivAt_eval_mvPoly2 f (hx_d t) (hy_d t)
    have hinv : eval ![x t, y t] (christopherVF f M α β).P * eval ![x t, y t] (pderiv 0 f) +
        eval ![x t, y t] (christopherVF f M α β).Q * eval ![x t, y t] (pderiv 1 f) =
        a t * g t := by
      have h := congr_arg (eval ![x t, y t]) (christopherVF_invariance f M α β)
      simp only [map_add, map_mul, eval_C] at h
      exact h
    rwa [hinv] at hchain
  let I : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, a u
  have hI_deriv : ∀ t, HasDerivAt I (a t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_a.intervalIntegrable 0 t)
      (hcont_a.stronglyMeasurableAtFilter _ _) hcont_a.continuousAt
  let E : ℝ → ℝ := fun t ↦ Real.exp (-(I t))
  have hE_deriv : ∀ t, HasDerivAt E (-(a t) * E t) t := by
    intro t
    have h1 := ((hI_deriv t).neg).exp
    convert h1 using 1; dsimp only [E, Pi.neg_apply]; ring
  have hEg_deriv : ∀ t, HasDerivAt (fun s ↦ E s * g s) 0 t := by
    intro t
    have h1 := (hE_deriv t).mul (hg_deriv t)
    convert h1 using 1; ring
  have hEg_const : ∀ t, E t * g t = g 0 := by
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hEg_deriv s).differentiableAt)
      (fun s ↦ (hEg_deriv s).deriv) t 0
    have hE0 : E 0 = 1 := by simp [E, I]
    rwa [hE0, one_mul] at hconst
  by_cases hg0 : g 0 = 0
  · left
    intro t
    have hmul : E t * g t = 0 := by rw [hEg_const t, hg0]
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (Real.exp_pos _))
  · right
    intro t ht
    have hmul : g 0 = 0 := by rw [← hEg_const t]; dsimp only [g]; rw [ht, mul_zero]
    exact hg0 hmul

/-- Integration by parts on any `T`-periodic `C¹` curve `γ` in `{x + M > 0}`:
`∫_0^T y'(t) / (x(t) + M) dt = ∫_0^T y(t) x'(t) / (x(t) + M)^2 dt`. -/
lemma periodic_weighted_integral_eq_ibp {T M : ℝ} {γ : ℝ → ℝ × ℝ} {dx dy : ℝ → ℝ}
    (hdx : ∀ t, HasDerivAt (fun s ↦ (γ s).1) (dx t) t)
    (hdy : ∀ t, HasDerivAt (fun s ↦ (γ s).2) (dy t) t)
    (hdx_cont : Continuous dx) (hdy_cont : Continuous dy)
    (hper : γ T = γ 0) (hposM : ∀ t, 0 < (γ t).1 + M) :
    ∫ t in (0 : ℝ)..T, dy t / ((γ t).1 + M) =
      ∫ t in (0 : ℝ)..T, (γ t).2 * dx t / ((γ t).1 + M) ^ 2 := by
  have hcont_x : Continuous (fun t ↦ (γ t).1) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hdx t).continuousAt
  have hcont_y : Continuous (fun t ↦ (γ t).2) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hdy t).continuousAt
  let F : ℝ → ℝ := fun t ↦ (γ t).2 / ((γ t).1 + M)
  let G : ℝ → ℝ := fun t ↦ dy t / ((γ t).1 + M) - (γ t).2 * dx t / ((γ t).1 + M) ^ 2
  have hF_deriv : ∀ t, HasDerivAt F (G t) t := by
    intro t
    have hxm : (γ t).1 + M ≠ 0 := ne_of_gt (hposM t)
    have h1 := (hdy t).div ((hdx t).add_const M) hxm
    convert h1 using 1
    dsimp only [G]
    field_simp [hxm]
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun t ↦ dy t / ((γ t).1 + M)) :=
      hdy_cont.div (hcont_x.add continuous_const) (fun t ↦ ne_of_gt (hposM t))
    have h2 : Continuous (fun t ↦ (γ t).2 * dx t / ((γ t).1 + M) ^ 2) :=
      (hcont_y.mul hdx_cont).div ((hcont_x.add continuous_const).pow 2)
        (fun t ↦ pow_ne_zero 2 (ne_of_gt (hposM t)))
    exact h1.sub h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hF_deriv t) (hG_cont.intervalIntegrable 0 T)
  have hFT : F T = F 0 := by simp [F, hper]
  rw [hFT, sub_self] at hftc
  have h1_int : IntervalIntegrable (fun t ↦ dy t / ((γ t).1 + M)) MeasureTheory.volume 0 T :=
    (hdy_cont.div (hcont_x.add continuous_const) (fun t ↦ ne_of_gt (hposM t))).intervalIntegrable 0 T
  have h2_int : IntervalIntegrable (fun t ↦ (γ t).2 * dx t / ((γ t).1 + M) ^ 2)
      MeasureTheory.volume 0 T :=
    ((hcont_y.mul hdx_cont).div ((hcont_x.add continuous_const).pow 2)
      (fun t ↦ pow_ne_zero 2 (ne_of_gt (hposM t)))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_sub h1_int h2_int] at hftc
  linarith

/-- For any finite family of `C¹` periodic curves `γ_j` (`j : Fin N`) with non-zero signed areas
`∫_0^{T_j} y_j(t) x_j'(t) dt ≠ 0`, there exists `M₀ > 0` such that for all `M ≥ M₀` and all `j`,
`x_j(t) + M > 0` everywhere AND `∫_0^{T_j} y_j'(t) / (x_j(t) + M) dt ≠ 0`. -/
theorem exists_large_M_all_integrals_ne_zero {N : ℕ}
    (T : Fin N → ℝ) (γ : Fin N → ℝ → ℝ × ℝ) (dx dy : Fin N → ℝ → ℝ)
    (hT_pos : ∀ j, 0 < T j)
    (hdx : ∀ j t, HasDerivAt (fun s ↦ (γ j s).1) (dx j t) t)
    (hdy : ∀ j t, HasDerivAt (fun s ↦ (γ j s).2) (dy j t) t)
    (hdx_cont : ∀ j, Continuous (dx j)) (hdy_cont : ∀ j, Continuous (dy j))
    (hshift : ∀ j t, γ j (t + T j) = γ j t)
    (harea : ∀ j, ∫ t in (0 : ℝ)..(T j), (γ j t).2 * dx j t ≠ 0) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M ≥ M₀, ∀ j : Fin N,
      (∀ t, 0 < (γ j t).1 + M) ∧
      ∫ t in (0 : ℝ)..(T j), dy j t / ((γ j t).1 + M) ≠ 0 := by
  -- For each `j`, obtain uniform bounds on `|x_j|` and `|y_j * dx_j|` over `[0, T j]` (hence `ℝ`).
  have hsingle : ∀ j : Fin N, ∃ Mj : ℝ, 0 < Mj ∧ ∀ M ≥ Mj,
      (∀ t, 0 < (γ j t).1 + M) ∧
      ∫ t in (0 : ℝ)..(T j), dy j t / ((γ j t).1 + M) ≠ 0 := by
    intro j
    have hcont_x : Continuous (fun t ↦ (γ j t).1) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hdx j t).continuousAt
    have hcont_y : Continuous (fun t ↦ (γ j t).2) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hdy j t).continuousAt
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (T j)) := isCompact_Icc
    have hne : (Set.Icc (0 : ℝ) (T j)).Nonempty := ⟨0, le_rfl, le_of_lt (hT_pos j)⟩
    obtain ⟨t₁, _, ht₁⟩ := hcomp.exists_isMaxOn hne (hcont_x.abs.continuousOn)
    obtain ⟨t₂, _, ht₂⟩ := hcomp.exists_isMaxOn hne
      ((hcont_y.mul (hdx_cont j)).abs.continuousOn)
    set Bx : ℝ := |(γ j t₁).1| + 1
    set Ba : ℝ := |(γ j t₂).2 * dx j t₂| + 1
    have hBx_pos : 0 < Bx := by positivity
    have hBa_pos : 0 < Ba := by positivity
    have hx_bdd : ∀ t : ℝ, |(γ j t).1| ≤ Bx := by
      intro t
      have hper_fn : Function.Periodic (γ j) (T j) := hshift j
      -- Reduce `t` modulo `T j` into `[0, T j]`.
      set k : ℤ := ⌊t / T j⌋
      have hrem : t - k * T j ∈ Set.Icc (0 : ℝ) (T j) := by
        have h1 : (k : ℝ) ≤ t / T j := Int.floor_le _
        have h2 : t / T j < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hT0 : 0 < T j := hT_pos j
        constructor
        · have := (le_div_iff₀ hT0).mp h1; linarith
        · have := (div_lt_iff₀ hT0).mp h2; linarith
      have hγ_eq : γ j t = γ j (t - k * T j) := by
        have h := hper_fn.zsmul k (t - k * T j)
        simp only [zsmul_eq_mul] at h
        have hsum : t - (k : ℝ) * T j + (k : ℝ) * T j = t := by ring
        rw [hsum] at h
        exact h
      rw [hγ_eq]
      exact le_trans (ht₁ hrem) (by linarith)
    have ha_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T j), |(γ j t).2 * dx j t| ≤ Ba :=
      fun t ht ↦ le_trans (ht₂ ht) (by dsimp only [Ba]; simp only [Pi.mul_apply]; linarith)
    set A : ℝ := ∫ t in (0 : ℝ)..(T j), (γ j t).2 * dx j t
    have hA_pos : 0 < |A| := abs_pos.mpr (harea j)
    -- Choose `Mj = max (2 * Bx) (24 * Bx * Ba * T j / |A| + 1)`.
    refine ⟨max (2 * Bx) (24 * Bx * Ba * T j / |A| + 1),
      lt_of_lt_of_le (by positivity) (le_max_left _ _), fun M hM ↦ ?_⟩
    have hM_2Bx : 2 * Bx ≤ M := le_trans (le_max_left _ _) hM
    have hM_big : 24 * Bx * Ba * T j / |A| + 1 ≤ M := le_trans (le_max_right _ _) hM
    have hM_pos : 0 < M := by linarith
    have hposM : ∀ t, 0 < (γ j t).1 + M := by
      intro t
      have := (abs_le.mp (hx_bdd t)).1
      linarith
    refine ⟨hposM, ?_⟩
    have hper0 : γ j (T j) = γ j 0 := by simpa using hshift j 0
    rw [periodic_weighted_integral_eq_ibp (hdx j) (hdy j) (hdx_cont j) (hdy_cont j) hper0 hposM]
    intro hzero
    have hdiff_eq :
        ∫ t in (0 : ℝ)..(T j), (γ j t).2 * dx j t * (1 - M ^ 2 / ((γ j t).1 + M) ^ 2) = A := by
      have h1_int : IntervalIntegrable (fun t ↦ (γ j t).2 * dx j t) MeasureTheory.volume 0 (T j) :=
        (hcont_y.mul (hdx_cont j)).intervalIntegrable 0 (T j)
      have h2_int : IntervalIntegrable
          (fun t ↦ M ^ 2 * ((γ j t).2 * dx j t / ((γ j t).1 + M) ^ 2))
          MeasureTheory.volume 0 (T j) :=
        (continuous_const.mul ((hcont_y.mul (hdx_cont j)).div
          ((hcont_x.add continuous_const).pow 2)
          (fun t ↦ pow_ne_zero 2 (ne_of_gt (hposM t))))).intervalIntegrable 0 (T j)
      have hsub := intervalIntegral.integral_sub h1_int h2_int
      have hfn : (fun t ↦ (γ j t).2 * dx j t -
          M ^ 2 * ((γ j t).2 * dx j t / ((γ j t).1 + M) ^ 2)) =
          fun t ↦ (γ j t).2 * dx j t * (1 - M ^ 2 / ((γ j t).1 + M) ^ 2) := by
        ext t; ring
      rw [hfn, intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero] at hsub
      exact hsub
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) (T j),
        ‖(γ j t).2 * dx j t * (1 - M ^ 2 / ((γ j t).1 + M) ^ 2)‖ ≤ 12 * Bx * Ba / M := by
      intro t ht
      rw [Set.uIoc_of_le (le_of_lt (hT_pos j))] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) (T j) := ⟨le_of_lt ht.1, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      have hxm_ne : (γ j t).1 + M ≠ 0 := ne_of_gt (hposM t)
      have hxm_lo : M / 2 ≤ (γ j t).1 + M := by
        have := (abs_le.mp (hx_bdd t)).1
        linarith
      have hxm_sq_lo : (M / 2) ^ 2 ≤ ((γ j t).1 + M) ^ 2 := by nlinarith
      have hnum_le : |(γ j t).1 * ((γ j t).1 + 2 * M)| ≤ Bx * (3 * M) := by
        rw [abs_mul]
        have hx1 : |(γ j t).1| ≤ Bx := hx_bdd t
        have hx2 : |(γ j t).1 + 2 * M| ≤ 3 * M := by
          have h1 := (abs_le.mp hx1).1
          have h2 := (abs_le.mp hx1).2
          rw [abs_le]
          constructor <;> linarith
        exact mul_le_mul hx1 hx2 (abs_nonneg _) (le_of_lt hBx_pos)
      have hfrac_le : |1 - M ^ 2 / ((γ j t).1 + M) ^ 2| ≤ 12 * Bx / M := by
        have hid : 1 - M ^ 2 / ((γ j t).1 + M) ^ 2 =
            (γ j t).1 * ((γ j t).1 + 2 * M) / ((γ j t).1 + M) ^ 2 := by
          field_simp [hxm_ne]; ring
        rw [hid, abs_div, abs_of_pos (sq_pos_of_pos (hposM t))]
        rw [div_le_div_iff₀ (sq_pos_of_pos (hposM t)) hM_pos]
        have h3 : |(γ j t).1 * ((γ j t).1 + 2 * M)| * M ≤ Bx * (3 * M) * M :=
          mul_le_mul_of_nonneg_right hnum_le (le_of_lt hM_pos)
        nlinarith [hxm_sq_lo, hBx_pos, hM_pos]
      have hprod := mul_le_mul (ha_bdd t ht_icc) hfrac_le (abs_nonneg _) (le_of_lt hBa_pos)
      calc |(γ j t).2 * dx j t| * |1 - M ^ 2 / ((γ j t).1 + M) ^ 2|
          ≤ Ba * (12 * Bx / M) := hprod
        _ = 12 * Bx * Ba / M := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [hdiff_eq, Real.norm_eq_abs, sub_zero, abs_of_pos (hT_pos j)] at hnorm
    have h1 : |A| * M ≤ 12 * Bx * Ba * T j := by
      have hdiv : |A| ≤ 12 * Bx * Ba * T j / M := by
        calc |A| ≤ 12 * Bx * Ba / M * T j := hnorm
          _ = 12 * Bx * Ba * T j / M := by ring
      exact (le_div_iff₀ hM_pos).mp hdiv
    have h2 : 24 * Bx * Ba * T j < |A| * M := by
      have hdiv : 24 * Bx * Ba * T j / |A| < M := by linarith
      have := (div_lt_iff₀ hA_pos).mp hdiv
      linarith
    have hpos_rhs : 0 < Bx * Ba * T j := mul_pos (mul_pos hBx_pos hBa_pos) (hT_pos j)
    linarith
  choose Mf hMf_pos hMf using hsingle
  refine ⟨(∑ j : Fin N, Mf j) + 1, ?_, fun M hM j ↦ hMf j M ?_⟩
  · have hsum : (0 : ℝ) ≤ ∑ j : Fin N, Mf j :=
      Finset.sum_nonneg fun j _ ↦ le_of_lt (hMf_pos j)
    linarith
  · have hle : Mf j ≤ ∑ k : Fin N, Mf k :=
      Finset.single_le_sum (fun k _ ↦ le_of_lt (hMf_pos k)) (Finset.mem_univ j)
    linarith


/-- Any `T_H`-periodic orbit `γ_H` of the Hamiltonian vector field `(-f_y, f_x)` on
`{f = 0} ∩ {x + M > 0}` reparameterizes by `ds/dt = x_H(s) + M` to a periodic orbit `(T, γ)`
of `christopherVF f M α β` with the exact same trace `Set.range γ = Set.range γ_H` and the
exact same weighted line integral `∫ dy / (x + M)`. -/
theorem hamiltonian_reparam_isPeriodicOrbit
    (f : MvPolynomial (Fin 2) ℝ) (M α β : ℝ)
    {T_H : ℝ} {γ_H : ℝ → ℝ × ℝ}
    (hTH : 0 < T_H)
    (hdxH : ∀ s, HasDerivAt (fun u ↦ (γ_H u).1) (-eval ![(γ_H s).1, (γ_H s).2] (pderiv 1 f)) s)
    (hdyH : ∀ s, HasDerivAt (fun u ↦ (γ_H u).2) (eval ![(γ_H s).1, (γ_H s).2] (pderiv 0 f)) s)
    (hshiftH : ∀ s, γ_H (s + T_H) = γ_H s)
    (hminH : ∀ s ∈ Set.Ioo (0 : ℝ) T_H, γ_H s ≠ γ_H 0)
    (honf : ∀ s, eval ![(γ_H s).1, (γ_H s).2] f = 0)
    (hposM : ∀ s, 0 < (γ_H s).1 + M) :
    ∃ (T : ℝ) (γ : ℝ → ℝ × ℝ),
      (christopherVF f M α β).IsPeriodicOrbit T γ ∧
      Set.range γ = Set.range γ_H ∧
      ∫ t in (0 : ℝ)..T, deriv (fun u ↦ (γ u).2) t / ((γ t).1 + M) =
        ∫ s in (0 : ℝ)..T_H, eval ![(γ_H s).1, (γ_H s).2] (pderiv 0 f) / ((γ_H s).1 + M) := by
  have hcont_xH : Continuous (fun s ↦ (γ_H s).1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hdxH s).continuousAt
  have hcont_yH : Continuous (fun s ↦ (γ_H s).2) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hdyH s).continuousAt
  let w : ℝ → ℝ := fun u ↦ 1 / ((γ_H u).1 + M)
  have hw_cont : Continuous w :=
    continuous_const.div (hcont_xH.add continuous_const) (fun u ↦ ne_of_gt (hposM u))
  have hw_pos : ∀ u, 0 < w u := fun u ↦ one_div_pos.mpr (hposM u)
  let τ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, w u
  have hτ_deriv : ∀ s, HasDerivAt τ (w s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 s)
      (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt
  have hτ_cont : Continuous τ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hτ_deriv s).continuousAt
  have hτ_strict : StrictMono τ :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hτ_deriv s).deriv]; exact hw_pos s
  have hτ0 : τ 0 = 0 := by simp [τ]
  set T : ℝ := τ T_H
  have hT_pos : 0 < T := by
    rw [← hτ0]; exact hτ_strict hTH
  have hτ_shift : ∀ s, τ (s + T_H) = τ s + T := by
    intro s
    have hdiff_d : ∀ u, HasDerivAt (fun v ↦ τ (v + T_H) - τ v) 0 u := by
      intro u
      have hd1 : HasDerivAt (fun v ↦ τ (v + T_H)) (w (u + T_H)) u :=
        (hτ_deriv (u + T_H)).comp_add_const u T_H
      have hd := hd1.sub (hτ_deriv u)
      convert hd using 1
      simp [w, hshiftH u]
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hdiff_d u).differentiableAt)
      (fun u ↦ (hdiff_d u).deriv) s 0
    simp only [zero_add, hτ0, sub_zero] at hconst
    linarith
  have hτ_zsmul : ∀ n : ℤ, τ ((n : ℝ) * T_H) = (n : ℝ) * T := by
    intro n
    induction n with
    | zero => simp [hτ0]
    | succ k ih =>
      push_cast at ih ⊢
      rw [add_mul, one_mul, hτ_shift, ih]; ring
    | pred k ih =>
      push_cast
      have h := hτ_shift (((-(k : ℤ) - 1 : ℤ) : ℝ) * T_H)
      push_cast at h
      have harg : ((-(k : ℝ) - 1) * T_H + T_H) = -(k : ℝ) * T_H := by ring
      rw [harg] at h
      have ih' : τ (-(k : ℝ) * T_H) = -(k : ℝ) * T := by simpa using ih
      linarith
  have hτ_surj : Function.Surjective τ := by
    intro y
    set n₁ : ℤ := ⌊y / T⌋ - 1
    set n₂ : ℤ := ⌈y / T⌉ + 1
    have hy1 : τ ((n₁ : ℝ) * T_H) ≤ y := by
      rw [hτ_zsmul]
      have hfl : (⌊y / T⌋ : ℝ) ≤ y / T := Int.floor_le _
      have hmul := (le_div_iff₀ hT_pos).mp hfl
      push_cast [n₁]; nlinarith
    have hy2 : y ≤ τ ((n₂ : ℝ) * T_H) := by
      rw [hτ_zsmul]
      have hcl : y / T ≤ (⌈y / T⌉ : ℝ) := Int.le_ceil _
      have hmul := (div_le_iff₀ hT_pos).mp hcl
      push_cast [n₂]; nlinarith
    have hle_dom : (n₁ : ℝ) * T_H ≤ (n₂ : ℝ) * T_H := by
      have : (n₁ : ℝ) ≤ (n₂ : ℝ) := by
        have h1 : (⌊y / T⌋ : ℝ) ≤ y / T := Int.floor_le _
        have h2 : y / T ≤ (⌈y / T⌉ : ℝ) := Int.le_ceil _
        push_cast [n₁, n₂]; linarith
      exact mul_le_mul_of_nonneg_right this (le_of_lt hTH)
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hle_dom hτ_cont.continuousOn ⟨hy1, hy2⟩
    exact ⟨s, hs⟩
  let e : ℝ ≃o ℝ := hτ_strict.orderIsoOfSurjective τ hτ_surj
  let σ : ℝ → ℝ := e.symm
  have hτσ : ∀ t, τ (σ t) = t := fun t ↦ e.apply_symm_apply t
  have hστ : ∀ s, σ (τ s) = s := fun s ↦ e.symm_apply_apply s
  have hσ_cont : Continuous σ := e.symm.continuous
  have hσ_strict : StrictMono σ := e.symm.strictMono
  have hσ0 : σ 0 = 0 := by calc σ 0 = σ (τ 0) := by rw [hτ0]
    _ = 0 := hστ 0
  have hσT : σ T = T_H := by exact hστ T_H
  have hσ_shift : ∀ t, σ (t + T) = σ t + T_H := by
    intro t
    apply e.injective
    change τ (σ (t + T)) = τ (σ t + T_H)
    rw [hτσ, hτ_shift, hτσ]
  have hσ_deriv : ∀ t, HasDerivAt σ ((γ_H (σ t)).1 + M) t := by
    intro t
    have hne : w (σ t) ≠ 0 := ne_of_gt (hw_pos (σ t))
    have hinv := (hτ_deriv (σ t)).of_local_left_inverse hσ_cont.continuousAt
      hne (Filter.Eventually.of_forall hτσ)
    have hval : (w (σ t))⁻¹ = (γ_H (σ t)).1 + M := by simp [w]
    rwa [hval] at hinv
  let γ : ℝ → ℝ × ℝ := fun t ↦ γ_H (σ t)
  refine ⟨T, γ, ⟨hT_pos, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    have h1 := (hdxH (σ t)).comp t (hσ_deriv t)
    have hval : ((christopherVF f M α β).evalAt (γ t)).1 =
        -eval ![(γ_H (σ t)).1, (γ_H (σ t)).2] (pderiv 1 f) * ((γ_H (σ t)).1 + M) := by
      simp only [PlanarPolyVF.evalAt, christopherVF, γ, map_add, map_mul, map_neg, eval_X, eval_C,
        Matrix.cons_val_zero, honf (σ t)]
      ring
    rw [hval]; exact h1
  · intro t
    have h1 := (hdyH (σ t)).comp t (hσ_deriv t)
    have hval : ((christopherVF f M α β).evalAt (γ t)).2 =
        eval ![(γ_H (σ t)).1, (γ_H (σ t)).2] (pderiv 0 f) * ((γ_H (σ t)).1 + M) := by
      simp only [PlanarPolyVF.evalAt, christopherVF, γ, map_add, map_mul, eval_X, eval_C,
        Matrix.cons_val_zero, honf (σ t)]
      ring
    rw [hval]; exact h1
  · intro t
    dsimp only [γ]
    rw [hσ_shift t, hshiftH]
  · intro t ht
    have hσ_ioo : σ t ∈ Set.Ioo (0 : ℝ) T_H := by
      rw [← hσ0, ← hσT]
      exact ⟨hσ_strict ht.1, hσ_strict ht.2⟩
    simpa [γ, hσ0] using hminH (σ t) hσ_ioo
  · ext p
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨σ t, rfl⟩
    · rintro ⟨s, rfl⟩; exact ⟨τ s, by simp [γ, hστ]⟩
  · -- Change of variables `t = τ s` (`dt = w s ds`):
    have hdy_eq : ∀ t, deriv (fun u ↦ (γ u).2) t / ((γ t).1 + M) =
        eval ![(γ_H (σ t)).1, (γ_H (σ t)).2] (pderiv 0 f) := by
      intro t
      have hdy_t : HasDerivAt (fun u ↦ (γ u).2)
          (eval ![(γ_H (σ t)).1, (γ_H (σ t)).2] (pderiv 0 f) * ((γ_H (σ t)).1 + M)) t :=
        (hdyH (σ t)).comp t (hσ_deriv t)
      rw [hdy_t.deriv]
      exact mul_div_cancel_right₀ _ (ne_of_gt (hposM (σ t)))
    simp_rw [hdy_eq]
    let g_int : ℝ → ℝ := fun t ↦ eval ![(γ_H (σ t)).1, (γ_H (σ t)).2] (pderiv 0 f)
    have hg_cont : Continuous g_int :=
      continuous_eval_mvPoly2 (pderiv 0 f) (hcont_xH.comp hσ_cont) (hcont_yH.comp hσ_cont)
    have hcv := intervalIntegral.integral_comp_mul_deriv
      (f := τ) (f' := w) (g := g_int) (a := 0) (b := T_H)
      (fun s _ ↦ hτ_deriv s) hw_cont.continuousOn hg_cont
    rw [hτ0] at hcv
    rw [← hcv]
    congr 1; ext s
    simp only [Function.comp_apply, g_int, hστ, w, mul_one_div]


/-! ### Gronwall-Integral Isolation of Every Oval as an Algebraic Limit Cycle -/

/-- Elementary 1D Gronwall bound for two solutions of `X` staying inside `Metric.closedBall p₀ R`:
if `‖γ₁ t₀ - γ₂ s₀‖ ≤ δ`, then for all `u ≥ 0`,
`dist (γ₁ (t₀ + u)) (γ₂ (s₀ + u)) ≤ 2 * δ * Real.exp (3 * (L : ℝ) * u)`. -/
private lemma ode_dist_le_gronwall (X : PlanarPolyVF) {p₀ : ℝ × ℝ} {R : ℝ} {L : NNReal}
    (hLip : LipschitzOnWith L X.evalAt (Metric.closedBall p₀ R))
    {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h₁ : ∀ t, HasDerivAt (fun s ↦ (γ₁ s).1) (X.evalAt (γ₁ t)).1 t ∧
               HasDerivAt (fun s ↦ (γ₁ s).2) (X.evalAt (γ₁ t)).2 t)
    (h₂ : ∀ t, HasDerivAt (fun s ↦ (γ₂ s).1) (X.evalAt (γ₂ t)).1 t ∧
               HasDerivAt (fun s ↦ (γ₂ s).2) (X.evalAt (γ₂ t)).2 t)
    (hball₁ : ∀ t, γ₁ t ∈ Metric.closedBall p₀ R)
    (hball₂ : ∀ t, γ₂ t ∈ Metric.closedBall p₀ R)
    (t₀ s₀ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    dist (γ₁ (t₀ + u)) (γ₂ (s₀ + u)) ≤
      2 * dist (γ₁ t₀) (γ₂ s₀) * Real.exp (3 * (L : ℝ) * u) := by
  let dx : ℝ → ℝ := fun v ↦ (γ₁ (t₀ + v)).1 - (γ₂ (s₀ + v)).1
  let dy : ℝ → ℝ := fun v ↦ (γ₁ (t₀ + v)).2 - (γ₂ (s₀ + v)).2
  let d : ℝ → ℝ := fun v ↦ dx v ^ 2 + dy v ^ 2
  set C : ℝ := 3 * (L : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hdx_d : ∀ v, HasDerivAt dx ((X.evalAt (γ₁ (t₀ + v))).1 - (X.evalAt (γ₂ (s₀ + v))).1) v := by
    intro v
    have h1 : HasDerivAt (fun w ↦ (γ₁ (t₀ + w)).1) (X.evalAt (γ₁ (t₀ + v))).1 v := by
      simpa [Function.comp_def, mul_one] using (h₁ (t₀ + v)).1.comp v ((hasDerivAt_id v).const_add t₀)
    have h2 : HasDerivAt (fun w ↦ (γ₂ (s₀ + w)).1) (X.evalAt (γ₂ (s₀ + v))).1 v := by
      simpa [Function.comp_def, mul_one] using (h₂ (s₀ + v)).1.comp v ((hasDerivAt_id v).const_add s₀)
    exact h1.sub h2
  have hdy_d : ∀ v, HasDerivAt dy ((X.evalAt (γ₁ (t₀ + v))).2 - (X.evalAt (γ₂ (s₀ + v))).2) v := by
    intro v
    have h1 : HasDerivAt (fun w ↦ (γ₁ (t₀ + w)).2) (X.evalAt (γ₁ (t₀ + v))).2 v := by
      simpa [Function.comp_def, mul_one] using (h₁ (t₀ + v)).2.comp v ((hasDerivAt_id v).const_add t₀)
    have h2 : HasDerivAt (fun w ↦ (γ₂ (s₀ + w)).2) (X.evalAt (γ₂ (s₀ + v))).2 v := by
      simpa [Function.comp_def, mul_one] using (h₂ (s₀ + v)).2.comp v ((hasDerivAt_id v).const_add s₀)
    exact h1.sub h2
  let d' : ℝ → ℝ := fun v ↦
    2 * dx v * ((X.evalAt (γ₁ (t₀ + v))).1 - (X.evalAt (γ₂ (s₀ + v))).1) +
    2 * dy v * ((X.evalAt (γ₁ (t₀ + v))).2 - (X.evalAt (γ₂ (s₀ + v))).2)
  have hd_d : ∀ v, HasDerivAt d (d' v) v := by
    intro v
    have h1 := (hdx_d v).pow 2
    have h2 := (hdy_d v).pow 2
    convert h1.add h2 using 1
    dsimp only [d']; ring
  have hd'_le : ∀ v, d' v ≤ 2 * C * d v := by
    intro v
    have hlip := hLip.dist_le_mul (γ₁ (t₀ + v)) (hball₁ (t₀ + v)) (γ₂ (s₀ + v)) (hball₂ (s₀ + v))
    have hpx : |(X.evalAt (γ₁ (t₀ + v))).1 - (X.evalAt (γ₂ (s₀ + v))).1| ≤
        (L : ℝ) * dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) := by
      calc |(X.evalAt (γ₁ (t₀ + v))).1 - (X.evalAt (γ₂ (s₀ + v))).1|
          = dist (X.evalAt (γ₁ (t₀ + v))).1 (X.evalAt (γ₂ (s₀ + v))).1 := (Real.dist_eq _ _).symm
        _ ≤ dist (X.evalAt (γ₁ (t₀ + v))) (X.evalAt (γ₂ (s₀ + v))) := le_max_left _ _
        _ ≤ (L : ℝ) * dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) := hlip
    have hpy : |(X.evalAt (γ₁ (t₀ + v))).2 - (X.evalAt (γ₂ (s₀ + v))).2| ≤
        (L : ℝ) * dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) := by
      calc |(X.evalAt (γ₁ (t₀ + v))).2 - (X.evalAt (γ₂ (s₀ + v))).2|
          = dist (X.evalAt (γ₁ (t₀ + v))).2 (X.evalAt (γ₂ (s₀ + v))).2 := (Real.dist_eq _ _).symm
        _ ≤ dist (X.evalAt (γ₁ (t₀ + v))) (X.evalAt (γ₂ (s₀ + v))) := le_max_right _ _
        _ ≤ (L : ℝ) * dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) := hlip
    have hdist_sq : dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) ^ 2 ≤ d v := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only [d, dx, dy]
      rcases le_total |dx v| |dy v| with h | h
      · rw [max_eq_right h]; nlinarith [sq_abs (dy v), sq_nonneg (dx v)]
      · rw [max_eq_left h]; nlinarith [sq_abs (dx v), sq_nonneg (dy v)]
    have hax : |dx v| ≤ dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hay : |dy v| ≤ dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have ht1 : dx v * ((X.evalAt (γ₁ (t₀ + v))).1 - (X.evalAt (γ₂ (s₀ + v))).1) ≤
        (L : ℝ) * d v := by
      calc dx v * ((X.evalAt (γ₁ (t₀ + v))).1 - (X.evalAt (γ₂ (s₀ + v))).1)
          ≤ |dx v| * |(X.evalAt (γ₁ (t₀ + v))).1 - (X.evalAt (γ₂ (s₀ + v))).1| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) * ((L : ℝ) * dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v))) :=
            mul_le_mul hax hpx (abs_nonneg _) dist_nonneg
        _ = (L : ℝ) * dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) ^ 2 := by ring
        _ ≤ (L : ℝ) * d v := mul_le_mul_of_nonneg_left hdist_sq (NNReal.coe_nonneg L)
    have ht2 : dy v * ((X.evalAt (γ₁ (t₀ + v))).2 - (X.evalAt (γ₂ (s₀ + v))).2) ≤
        (L : ℝ) * d v := by
      calc dy v * ((X.evalAt (γ₁ (t₀ + v))).2 - (X.evalAt (γ₂ (s₀ + v))).2)
          ≤ |dy v| * |(X.evalAt (γ₁ (t₀ + v))).2 - (X.evalAt (γ₂ (s₀ + v))).2| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) * ((L : ℝ) * dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v))) :=
            mul_le_mul hay hpy (abs_nonneg _) dist_nonneg
        _ = (L : ℝ) * dist (γ₁ (t₀ + v)) (γ₂ (s₀ + v)) ^ 2 := by ring
        _ ≤ (L : ℝ) * d v := mul_le_mul_of_nonneg_left hdist_sq (NNReal.coe_nonneg L)
    have hd_nn : 0 ≤ d v := by positivity
    dsimp only [d', C]
    nlinarith [NNReal.coe_nonneg L]
  let g : ℝ → ℝ := fun v ↦ Real.exp (-(2 * C * v)) * d v
  have hg_d : ∀ v, HasDerivAt g (Real.exp (-(2 * C * v)) * (d' v - 2 * C * d v)) v := by
    intro v
    have he : HasDerivAt (fun w ↦ Real.exp (-(2 * C * w)))
        (Real.exp (-(2 * C * v)) * -(2 * C)) v := by
      have hlin : HasDerivAt (fun w ↦ -(2 * C * w)) (-(2 * C)) v := by
        have h := (hasDerivAt_id v).const_mul (-(2 * C))
        convert h using 1
        · ext w; simp only [id_eq]; ring
        · ring
      exact hlin.exp
    convert he.mul (hd_d v) using 1
    ring
  have hg_anti : Antitone g := antitone_of_deriv_nonpos (fun v ↦ (hg_d v).differentiableAt)
    fun v ↦ by
      rw [(hg_d v).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr (hd'_le v))
  have hgu : g u ≤ g 0 := hg_anti hu
  have hd_u : d u ≤ d 0 * Real.exp (2 * C * u) := by
    dsimp only [g] at hgu
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hgu
    have hpos : 0 < Real.exp (2 * C * u) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hgu (le_of_lt hpos)
    have hcancel : Real.exp (-(2 * C * u)) * d u * Real.exp (2 * C * u) = d u := by
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rwa [hcancel] at hmul
  have hd0_le : d 0 ≤ 2 * dist (γ₁ t₀) (γ₂ s₀) ^ 2 := by
    dsimp only [d, dx, dy]
    simp only [add_zero]
    have hx : |((γ₁ t₀).1 - (γ₂ s₀).1)| ≤ dist (γ₁ t₀) (γ₂ s₀) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hy : |((γ₁ t₀).2 - (γ₂ s₀).2)| ≤ dist (γ₁ t₀) (γ₂ s₀) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hx2 : ((γ₁ t₀).1 - (γ₂ s₀).1) ^ 2 ≤ dist (γ₁ t₀) (γ₂ s₀) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy2 : ((γ₁ t₀).2 - (γ₂ s₀).2) ^ 2 ≤ dist (γ₁ t₀) (γ₂ s₀) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith
  have hdist_u_sq : dist (γ₁ (t₀ + u)) (γ₂ (s₀ + u)) ^ 2 ≤
      (2 * dist (γ₁ t₀) (γ₂ s₀) * Real.exp (C * u)) ^ 2 := by
    have h1 : dist (γ₁ (t₀ + u)) (γ₂ (s₀ + u)) ^ 2 ≤ d u := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only [d, dx, dy]
      rcases le_total |dx u| |dy u| with h | h
      · rw [max_eq_right h]; nlinarith [sq_abs (dy u), sq_nonneg (dx u)]
      · rw [max_eq_left h]; nlinarith [sq_abs (dx u), sq_nonneg (dy u)]
    have hexp2 : Real.exp (2 * C * u) = Real.exp (C * u) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : d u ≤ 2 * dist (γ₁ t₀) (γ₂ s₀) ^ 2 * Real.exp (C * u) ^ 2 := by
      rw [← hexp2]; exact le_trans hd_u (mul_le_mul_of_nonneg_right hd0_le (le_of_lt (Real.exp_pos _)))
    nlinarith [sq_nonneg (dist (γ₁ t₀) (γ₂ s₀)), sq_nonneg (Real.exp (C * u))]
  have hrhs_nn : 0 ≤ 2 * dist (γ₁ t₀) (γ₂ s₀) * Real.exp (C * u) := by positivity
  nlinarith [sq_nonneg (dist (γ₁ (t₀ + u)) (γ₂ (s₀ + u)) -
    2 * dist (γ₁ t₀) (γ₂ s₀) * Real.exp (C * u)), dist_nonneg (x := γ₁ (t₀ + u)) (y := γ₂ (s₀ + u))]

set_option maxHeartbeats 800000 in
-- algebraic/analytic elaboration budget
/-- **Oval Isolation Theorem (Christopher 2001, Zero Custom Axioms)**:
If `(T, γ)` is a periodic orbit of `christopherVF f M α β` (`α ≠ 0`) lying on an isolated
component of `{f = 0}` inside `{x + M > 0}` with non-zero weighted line integral
`∫_0^T y'(t) / (x(t) + M) dt ≠ 0`, then `(T, γ)` is an **isolated limit cycle** of
`christopherVF f M α β`. -/
theorem christopherVF_oval_isLimitCycle
    (f : MvPolynomial (Fin 2) ℝ) (M α β : ℝ) (hα : α ≠ 0)
    {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : (christopherVF f M α β).IsPeriodicOrbit T γ)
    (_honf : ∀ t, eval ![(γ t).1, (γ t).2] f = 0)
    (hposM : ∀ t, 0 < (γ t).1 + M)
    (hint_ne : ∫ t in (0 : ℝ)..T, deriv (fun u ↦ (γ u).2) t / ((γ t).1 + M) ≠ 0)
    (W₀ : Set (ℝ × ℝ)) (hW₀_open : IsOpen W₀) (hγW₀ : Set.range γ ⊆ W₀)
    (hW₀_isol : ∀ p ∈ W₀, eval ![p.1, p.2] f = 0 → p ∈ Set.range γ) :
    (christopherVF f M α β).IsLimitCycle T γ := by
  set X := christopherVF f M α β
  rcases hper with ⟨hT, hdx, hdy, hshift, hmin⟩
  have hper' : X.IsPeriodicOrbit T γ := ⟨hT, hdx, hdy, hshift, hmin⟩
  have hcont_γ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((hdx t).prodMk (hdy t)).continuousAt
  -- Express `deriv (y) / (x + M)` as the continuous function `F(p) = f_x(p) + β f(p) / (p.1 + M)`.
  let F : ℝ × ℝ → ℝ := fun p ↦
    eval ![p.1, p.2] (pderiv 0 f) + β * eval ![p.1, p.2] f / (p.1 + M)
  have hF_on_orbit : ∀ (γ₁ : ℝ → ℝ × ℝ),
      (∀ t, HasDerivAt (fun s ↦ (γ₁ s).2) (eval ![(γ₁ t).1, (γ₁ t).2] X.Q) t) →
      (∀ t, 0 < (γ₁ t).1 + M) →
      ∀ t, deriv (fun s ↦ (γ₁ s).2) t / ((γ₁ t).1 + M) = F (γ₁ t) := by
    intro γ₁ hdy₁ hpos₁ t
    rw [(hdy₁ t).deriv]
    have hxm : (γ₁ t).1 + M ≠ 0 := ne_of_gt (hpos₁ t)
    dsimp only [X, christopherVF, F]
    simp only [map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero]
    field_simp [hxm]
  set I_γ : ℝ := ∫ t in (0 : ℝ)..T, F (γ t)
  have hIγ_ne : I_γ ≠ 0 := by
    have heq : (fun t ↦ deriv (fun u ↦ (γ u).2) t / ((γ t).1 + M)) = fun t ↦ F (γ t) :=
      funext (hF_on_orbit γ hdy hposM)
    rwa [heq] at hint_ne
  set sgn : ℝ := if 0 < I_γ then 1 else -1
  have hsgn_abs : |sgn| = 1 := by
    dsimp only [sgn]; split_ifs <;> simp
  have hsgn_I : sgn * I_γ = |I_γ| := by
    dsimp only [sgn]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hIγ_ne)]
  have hIγ_pos : 0 < |I_γ| := abs_pos.mpr hIγ_ne
  -- Compactness of `Set.range γ = γ '' [0, T]`.
  have hrange_eq : Set.range γ = γ '' Set.Icc 0 T := by
    ext p; constructor
    · rintro ⟨t, rfl⟩
      have hper_fn : Function.Periodic γ T := hshift
      set k : ℤ := ⌊t / T⌋
      have hrem : t - k * T ∈ Set.Icc (0 : ℝ) T := by
        have h1 : (k : ℝ) ≤ t / T := Int.floor_le _
        have h2 : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by have := (le_div_iff₀ hT).mp h1; linarith,
               by have := (div_lt_iff₀ hT).mp h2; linarith⟩
      refine ⟨t - k * T, hrem, ?_⟩
      have h := hper_fn.zsmul k (t - k * T)
      simp only [zsmul_eq_mul] at h
      have hsum : t - (k : ℝ) * T + (k : ℝ) * T = t := by ring
      rw [hsum] at h
      exact h.symm
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  have hcomp_γ : IsCompact (Set.range γ) := by
    rw [hrange_eq]; exact isCompact_Icc.image hcont_γ
  -- Thickening inside `W₀ ∩ {p | 0 < p.1 + M}`.
  let U_open : Set (ℝ × ℝ) := W₀ ∩ {p : ℝ × ℝ | 0 < p.1 + M}
  have hU_open : IsOpen U_open :=
    hW₀_open.inter (isOpen_lt continuous_const (continuous_fst.add continuous_const))
  have hγU : Set.range γ ⊆ U_open := fun p hp ↦
    ⟨hγW₀ hp, by rcases hp with ⟨t, rfl⟩; exact hposM t⟩
  -- Find `ρ₀ > 0` such that `∀ p ∈ Set.range γ, Metric.closedBall p ρ₀ ⊆ U_open`.
  have hρ₀ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ s : ℝ, Metric.closedBall (γ s) ρ₀ ⊆ U_open := by
    have hcov : ∀ p ∈ Set.range γ, ∃ r > 0, Metric.ball p (2 * r) ⊆ U_open := by
      intro p hp
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU_open p (hγU hp)
      exact ⟨r / 2, by linarith, by simpa [mul_div_cancel₀] using hsub⟩
    choose rf hrf_pos hrf_sub using hcov
    have hopen_cov : Set.range γ ⊆ ⋃ p : Set.range γ, Metric.ball p.1 (rf p.1 p.2) := by
      intro p hp; exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrf_pos p hp)⟩
    obtain ⟨S, hS⟩ := hcomp_γ.elim_finite_subcover
      (fun p : Set.range γ ↦ Metric.ball p.1 (rf p.1 p.2))
      (fun _ ↦ Metric.isOpen_ball) hopen_cov
    have hS_ne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : γ 0 ∈ Set.range γ := ⟨0, rfl⟩
      have := hS h0
      simp [h] at this
    obtain ⟨p_min, hp_min_mem, hp_min⟩ := S.exists_min_image (fun p ↦ rf p.1 p.2) hS_ne
    refine ⟨rf p_min.1 p_min.2 / 2, by linarith [hrf_pos p_min.1 p_min.2], fun s q hq ↦ ?_⟩
    have hs_mem : γ s ∈ ⋃ p ∈ S, Metric.ball p.1 (rf p.1 p.2) := hS ⟨s, rfl⟩
    simp only [Set.mem_iUnion] at hs_mem
    obtain ⟨p, hpS, hdist_sp⟩ := hs_mem
    have hle : rf p_min.1 p_min.2 ≤ rf p.1 p.2 := hp_min p hpS
    apply hrf_sub p.1 p.2
    rw [Metric.mem_ball] at hdist_sp ⊢
    rw [Metric.mem_closedBall] at hq
    calc dist q p.1 ≤ dist q (γ s) + dist (γ s) p.1 := dist_triangle _ _ _
      _ < rf p_min.1 p_min.2 / 2 + rf p.1 p.2 := by linarith
      _ ≤ 2 * rf p.1 p.2 := by linarith [hrf_pos p.1 p.2]
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := hρ₀
  -- Compact ball `K_ball` containing the `ρ₀`-thickening of `Set.range γ`, with `K_thick` compact.
  obtain ⟨R₀, hR₀⟩ := hcomp_γ.isBounded.subset_closedBall (γ 0)
  set R : ℝ := max R₀ 0 + ρ₀ + 1
  obtain ⟨L, hLip⟩ := lipschitzOnWith_evalAt_closedBall X (γ 0) R
  -- Compactness of the `ρ₀ / 2`-thickening `K_thick` inside `U_open` for uniform continuity of `F`.
  let K_thick : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ q ∈ Set.range γ, dist p q ≤ ρ₀ / 2}
  have hK_thick_sub_U : K_thick ⊆ U_open := by
    rintro p ⟨q, ⟨s, rfl⟩, hdist⟩
    exact hρ₀_sub s (by rw [Metric.mem_closedBall]; linarith)
  have hK_thick_sub_ball : K_thick ⊆ Metric.closedBall (γ 0) R := by
    rintro p ⟨q, hq, hdist⟩
    rw [Metric.mem_closedBall]
    have hqR : dist q (γ 0) ≤ R₀ := hR₀ hq
    calc dist p (γ 0) ≤ dist p q + dist q (γ 0) := dist_triangle _ _ _
      _ ≤ ρ₀ / 2 + R₀ := by linarith
      _ ≤ R := by dsimp only [R]; linarith [le_max_left R₀ 0]
  have hK_thick_comp : IsCompact K_thick := by
    -- `K_thick` is the image of the compact set `Set.range γ ×ˢ Metric.closedBall 0 (ρ₀ / 2)` under `+`.
    have heq : K_thick = (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ pq.1 + pq.2) ''
        (Set.range γ ×ˢ Metric.closedBall (0 : ℝ × ℝ) (ρ₀ / 2)) := by
      ext p; constructor
      · rintro ⟨q, hq, hdist⟩
        refine ⟨(q, p - q), ⟨hq, ?_⟩, add_sub_cancel q p⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        simpa [dist_eq_norm] using hdist
      · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
        refine ⟨q, hq, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        simpa [dist_eq_norm] using hv
    rw [heq]
    exact (hcomp_γ.prod (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)
  have hF_contOn : ContinuousOn F K_thick := by
    intro p hp
    have hpos_p : 0 < p.1 + M := (hK_thick_sub_U hp).2
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ eval ![q.1, q.2] (pderiv 0 f)) p :=
      (continuous_eval_mvPoly2 (pderiv 0 f) continuous_fst continuous_snd).continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ eval ![q.1, q.2] f) p :=
      (continuous_eval_mvPoly2 f continuous_fst continuous_snd).continuousAt
    have h3 : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 + M) p :=
      (continuous_fst.add continuous_const).continuousAt
    exact (h1.add ((continuousAt_const.mul h2).div h3 (ne_of_gt hpos_p))).continuousWithinAt
  -- Uniform continuity and boundedness of `F` on `K_thick`.
  have hF_unif := hK_thick_comp.uniformContinuousOn_of_continuous hF_contOn
  rw [Metric.uniformContinuousOn_iff] at hF_unif
  obtain ⟨η, hη_pos, hη⟩ := hF_unif (|I_γ| / (2 * T)) (by positivity)
  have hK_ne : K_thick.Nonempty := ⟨γ 0, γ 0, ⟨0, rfl⟩, by simp; linarith⟩
  obtain ⟨p_max, _, hp_max⟩ := hK_thick_comp.exists_isMaxOn hK_ne hF_contOn.abs
  set M_F : ℝ := |F p_max| + 1
  have hMF_pos : 0 < M_F := by positivity
  have hF_bdd : ∀ p ∈ K_thick, |F p| ≤ M_F := fun p hp ↦ le_trans (hp_max hp) (by linarith)
  -- Choose `δ > 0` small enough that `2 * δ * exp (3 * L * T) < min (ρ₀ / 2) η`.
  set δ : ℝ := min (ρ₀ / 4) (min (ρ₀ / 4) (η / 4) / Real.exp (3 * (L : ℝ) * T))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < ρ₀ / 4 := by linarith
    have h2 : 0 < min (ρ₀ / 4) (η / 4) := lt_min h1 (by linarith)
    exact lt_min h1 (div_pos h2 (Real.exp_pos _))
  -- Open neighborhood `W = ⋃ s, Metric.ball (γ s) δ`.
  let W : Set (ℝ × ℝ) := ⋃ s : ℝ, Metric.ball (γ s) δ
  have hW_open : IsOpen W := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hγW : Set.range γ ⊆ W := by
    rintro _ ⟨s, rfl⟩
    exact Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self hδ_pos⟩
  have hW_sub_K : W ⊆ K_thick := by
    intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨s, hs⟩
    rw [Metric.mem_ball] at hs
    have hδ_le : δ ≤ ρ₀ / 4 := min_le_left _ _
    exact ⟨γ s, ⟨s, rfl⟩, by linarith⟩
  refine ⟨hper', W, hW_open, hγW, fun T₁ γ₁ hper₁ hγ₁W ↦ ?_⟩
  rcases hper₁ with ⟨hT₁, hdx₁, hdy₁, hshift₁, hmin₁⟩
  have hper₁' : X.IsPeriodicOrbit T₁ γ₁ := ⟨hT₁, hdx₁, hdy₁, hshift₁, hmin₁⟩
  have hγ₁K : ∀ t, γ₁ t ∈ K_thick := fun t ↦ hW_sub_K (hγ₁W ⟨t, rfl⟩)
  have hposM₁ : ∀ t, 0 < (γ₁ t).1 + M := fun t ↦ (hK_thick_sub_U (hγ₁K t)).2
  -- Dichotomy: either `f ≡ 0` on `γ₁` (hence `Set.range γ₁ = Set.range γ`), or `f ≠ 0` everywhere on `γ₁`.
  rcases christopherVF_zero_or_ne_zero_on_orbit f M α β hdx₁ hdy₁ with hf0 | hfne
  · -- Case 1: `γ₁ 0 ∈ W₀ ∩ {f = 0} ⊆ Set.range γ`, so by ODE uniqueness `Set.range γ₁ = Set.range γ`.
    have hmem_γ : γ₁ 0 ∈ Set.range γ :=
      hW₀_isol (γ₁ 0) (hK_thick_sub_U (hγ₁K 0)).1 (hf0 0)
    by_contra hne_range
    exact Set.disjoint_left.mp (periodicOrbit_disjoint_of_range_ne X hper₁' hper' hne_range)
      ⟨0, rfl⟩ hmem_γ
  · -- Case 2: `f ≠ 0` everywhere on `γ₁`, so `∫_0^{T₁} F (γ₁ t) dt = 0`.
    exfalso
    have hzero₁ : ∫ t in (0 : ℝ)..T₁, F (γ₁ t) = 0 := by
      have h0 := christopherVF_integral_zero_off_curve f M α β hα hper₁' hposM₁ hfne
      have heq : (fun t ↦ deriv (fun s ↦ (γ₁ s).2) t / ((γ₁ t).1 + M)) = fun t ↦ F (γ₁ t) :=
        funext (hF_on_orbit γ₁ hdy₁ hposM₁)
      rwa [heq] at h0
    have hcont_γ₁ : Continuous γ₁ :=
      continuous_iff_continuousAt.mpr fun t ↦ ((hdx₁ t).prodMk (hdy₁ t)).continuousAt
    have hcont_Fγ₁ : Continuous (fun t ↦ F (γ₁ t)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hpos_t : 0 < (γ₁ t).1 + M := hposM₁ t
        have h1 : ContinuousAt (fun s ↦ eval ![(γ₁ s).1, (γ₁ s).2] (pderiv 0 f)) t :=
          (continuous_eval_mvPoly2 (pderiv 0 f) (continuous_fst.comp hcont_γ₁)
            (continuous_snd.comp hcont_γ₁)).continuousAt
        have h2 : ContinuousAt (fun s ↦ eval ![(γ₁ s).1, (γ₁ s).2] f) t :=
          (continuous_eval_mvPoly2 f (continuous_fst.comp hcont_γ₁)
            (continuous_snd.comp hcont_γ₁)).continuousAt
        have h3 : ContinuousAt (fun s ↦ (γ₁ s).1 + M) t :=
          ((continuous_fst.comp hcont_γ₁).add continuous_const).continuousAt
        exact h1.add ((continuousAt_const.mul h2).div h3 (ne_of_gt hpos_t))
    have hcont_Fγ : Continuous (fun t ↦ F (γ t)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hpos_t : 0 < (γ t).1 + M := hposM t
        have h1 : ContinuousAt (fun s ↦ eval ![(γ s).1, (γ s).2] (pderiv 0 f)) t :=
          (continuous_eval_mvPoly2 (pderiv 0 f) (continuous_fst.comp hcont_γ)
            (continuous_snd.comp hcont_γ)).continuousAt
        have h2 : ContinuousAt (fun s ↦ eval ![(γ s).1, (γ s).2] f) t :=
          (continuous_eval_mvPoly2 f (continuous_fst.comp hcont_γ)
            (continuous_snd.comp hcont_γ)).continuousAt
        have h3 : ContinuousAt (fun s ↦ (γ s).1 + M) t :=
          ((continuous_fst.comp hcont_γ).add continuous_const).continuousAt
        exact h1.add ((continuousAt_const.mul h2).div h3 (ne_of_gt hpos_t))
    -- For every `q : ℕ`, `∫_0^{q * T₁} F (γ₁ t) dt = 0`.
    have hzero_q : ∀ q : ℕ, ∫ t in (0 : ℝ)..((q : ℝ) * T₁), F (γ₁ t) = 0 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        push_cast
        rw [add_mul, one_mul, ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_Fγ₁.intervalIntegrable 0 ((q : ℝ) * T₁))
          (hcont_Fγ₁.intervalIntegrable ((q : ℝ) * T₁) ((q : ℝ) * T₁ + T₁)), ih, zero_add]
        have hper_F₁ : Function.Periodic (fun t ↦ F (γ₁ t)) T₁ := fun t ↦ by simp [hshift₁ t]
        have hcomp := intervalIntegral.integral_comp_add_right (fun t ↦ F (γ₁ t)) ((q : ℝ) * T₁)
          (a := 0) (b := T₁)
        simp only [zero_add, add_comm T₁ ((q : ℝ) * T₁)] at hcomp
        rw [← hcomp]
        have hfn : (fun t ↦ F (γ₁ (t + (q : ℝ) * T₁))) = fun t ↦ F (γ₁ t) := by
          ext t
          have := (hper_F₁.nsmul q t)
          simpa [nsmul_eq_mul] using this
        rw [hfn, hzero₁]
    -- On every length-`T` block `[t₀, t₀ + T]`, `sgn * ∫_{t₀}^{t₀ + T} F (γ₁ t) dt ≥ |I_γ| / 2`.
    have hblock : ∀ t₀ : ℝ, |I_γ| / 2 ≤ sgn * ∫ t in t₀..(t₀ + T), F (γ₁ t) := by
      intro t₀
      rcases Set.mem_iUnion.mp (hγ₁W ⟨t₀, rfl⟩) with ⟨s₀, hs₀⟩
      rw [Metric.mem_ball] at hs₀
      have hdist_u : ∀ u ∈ Set.Icc (0 : ℝ) T, dist (γ₁ (t₀ + u)) (γ (s₀ + u)) < η := by
        intro u hu
        have hgr := ode_dist_le_gronwall X hLip
          (fun t ↦ ⟨hdx₁ t, hdy₁ t⟩) (fun t ↦ ⟨hdx t, hdy t⟩)
          (fun t ↦ hK_thick_sub_ball (hγ₁K t))
          (fun t ↦ hK_thick_sub_ball ⟨γ t, ⟨t, rfl⟩, by simp; linarith⟩)
          t₀ s₀ hu.1
        have hexp_le : Real.exp (3 * (L : ℝ) * u) ≤ Real.exp (3 * (L : ℝ) * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by positivity))
        have hδ_le : δ ≤ min (ρ₀ / 4) (η / 4) / Real.exp (3 * (L : ℝ) * T) := min_le_right _ _
        have h1 : 2 * dist (γ₁ t₀) (γ s₀) * Real.exp (3 * (L : ℝ) * u) ≤
            2 * δ * Real.exp (3 * (L : ℝ) * T) := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hs₀) (le_of_lt (Real.exp_pos (3 * (L : ℝ) * T)))
          nlinarith [Real.exp_pos (3 * (L : ℝ) * u), dist_nonneg (x := γ₁ t₀) (y := γ s₀)]
        have h2 : 2 * δ * Real.exp (3 * (L : ℝ) * T) ≤ 2 * min (ρ₀ / 4) (η / 4) := by
          have := (le_div_iff₀ (Real.exp_pos (3 * (L : ℝ) * T))).mp hδ_le
          linarith
        have h3 : 2 * min (ρ₀ / 4) (η / 4) ≤ η / 2 := by
          linarith [min_le_right (ρ₀ / 4) (η / 4)]
        linarith
      -- Periodicity of `∫ F (γ (s₀ + u)) = I_γ`.
      have hshift_I : ∫ u in (0 : ℝ)..T, F (γ (s₀ + u)) = I_γ := by
        have hper_F : Function.Periodic (fun t ↦ F (γ t)) T := fun t ↦ by simp [hshift t]
        have h1 := hper_F.intervalIntegral_add_eq s₀ 0
        simp only [zero_add] at h1
        have hcomp := intervalIntegral.integral_comp_add_left (fun t ↦ F (γ t)) s₀ (a := 0) (b := T)
        simp only [add_zero] at hcomp
        rw [hcomp, h1]
      have hcomp₁ := intervalIntegral.integral_comp_add_left (fun t ↦ F (γ₁ t)) t₀ (a := 0) (b := T)
      simp only [add_zero] at hcomp₁
      rw [← hcomp₁]
      have hdiff_le : |∫ u in (0 : ℝ)..T, (F (γ₁ (t₀ + u)) - F (γ (s₀ + u)))| ≤ |I_γ| / 2 := by
        have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) T, ‖F (γ₁ (t₀ + u)) - F (γ (s₀ + u))‖ ≤ |I_γ| / (2 * T) := by
          intro u hu
          rw [Set.uIoc_of_le (le_of_lt hT)] at hu
          have hlt := hη (γ₁ (t₀ + u)) (hγ₁K (t₀ + u)) (γ (s₀ + u))
            ⟨γ (s₀ + u), ⟨s₀ + u, rfl⟩, by simp; linarith⟩
            (hdist_u u ⟨le_of_lt hu.1, hu.2⟩)
          simpa [Real.dist_eq, Real.norm_eq_abs] using le_of_lt hlt
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hn
        calc |∫ u in (0 : ℝ)..T, (F (γ₁ (t₀ + u)) - F (γ (s₀ + u)))|
            ≤ |I_γ| / (2 * T) * T := hn
          _ = |I_γ| / 2 := by field_simp [ne_of_gt hT]
      have hsub_eq : (∫ u in (0 : ℝ)..T, F (γ₁ (t₀ + u))) - I_γ =
          ∫ u in (0 : ℝ)..T, (F (γ₁ (t₀ + u)) - F (γ (s₀ + u))) := by
        have hi1 : IntervalIntegrable (fun u ↦ F (γ₁ (t₀ + u))) MeasureTheory.volume 0 T :=
          (hcont_Fγ₁.comp (continuous_const.add continuous_id)).intervalIntegrable 0 T
        have hi2 : IntervalIntegrable (fun u ↦ F (γ (s₀ + u))) MeasureTheory.volume 0 T :=
          (hcont_Fγ.comp (continuous_const.add continuous_id)).intervalIntegrable 0 T
        rw [← hshift_I, intervalIntegral.integral_sub hi1 hi2]
      have hdiff_sgn : abs (sgn * (∫ u in (0 : ℝ)..T, F (γ₁ (t₀ + u))) - |I_γ|) ≤ |I_γ| / 2 := by
        have h1 : abs (sgn * (∫ u in (0 : ℝ)..T, F (γ₁ (t₀ + u))) - |I_γ|) =
            abs (∫ u in (0 : ℝ)..T, (F (γ₁ (t₀ + u)) - F (γ (s₀ + u)))) := by
          rw [← hsgn_I, ← mul_sub, abs_mul, hsgn_abs, one_mul, hsub_eq]
        rw [h1]
        exact hdiff_le
      linarith [(abs_le.mp hdiff_sgn).1]
    -- Choose `q : ℕ` large enough that `m := ⌊(q : ℝ) * T₁ / T⌋₊` satisfies `m * (|I_γ| / 2) > T * M_F`.
    set m_need : ℕ := Nat.ceil (2 * T * M_F / |I_γ|) + 1
    set q : ℕ := Nat.ceil ((m_need : ℝ) * T / T₁) + 1
    have hq_ge : (m_need : ℝ) * T ≤ (q : ℝ) * T₁ := by
      have h1 : (m_need : ℝ) * T / T₁ ≤ (Nat.ceil ((m_need : ℝ) * T / T₁) : ℝ) := Nat.le_ceil _
      have h2 := (div_le_iff₀ hT₁).mp h1
      have hq_cast : (q : ℝ) = (Nat.ceil ((m_need : ℝ) * T / T₁) : ℝ) + 1 := by
        dsimp only [q]; push_cast; rfl
      nlinarith
    set m : ℕ := Nat.floor ((q : ℝ) * T₁ / T)
    have hm_ge : m_need ≤ m := by
      rw [Nat.le_floor_iff (by positivity)]
      exact (le_div_iff₀ hT).mpr hq_ge
    have hm_le : (m : ℝ) * T ≤ (q : ℝ) * T₁ := by
      have h1 : (m : ℝ) ≤ (q : ℝ) * T₁ / T := Nat.floor_le (by positivity)
      exact (le_div_iff₀ hT).mp h1
    have hm_lt : (q : ℝ) * T₁ < ((m : ℝ) + 1) * T := by
      have h1 : (q : ℝ) * T₁ / T < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hT).mp h1
    -- Split `0 = ∫_0^{q T₁} = (∑_{j < m} ∫_{j T}^{(j+1) T}) + ∫_{m T}^{q T₁}`.
    have hsum_blocks : ∀ n : ℕ,
        (n : ℝ) * (|I_γ| / 2) ≤ sgn * ∫ t in (0 : ℝ)..((n : ℝ) * T), F (γ₁ t) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        have hmul : ((n : ℝ) + 1) * T = (n : ℝ) * T + T := by ring
        rw [add_mul, one_mul, hmul, ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_Fγ₁.intervalIntegrable 0 ((n : ℝ) * T))
          (hcont_Fγ₁.intervalIntegrable ((n : ℝ) * T) ((n : ℝ) * T + T)), mul_add]
        have hb := hblock ((n : ℝ) * T)
        linarith
    have hrem_bound : |sgn * ∫ t in ((m : ℝ) * T)..((q : ℝ) * T₁), F (γ₁ t)| ≤ T * M_F := by
      rw [abs_mul, hsgn_abs, one_mul]
      have hpt : ∀ t ∈ Set.uIoc ((m : ℝ) * T) ((q : ℝ) * T₁), ‖F (γ₁ t)‖ ≤ M_F := fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact hF_bdd (γ₁ t) (hγ₁K t)
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_le)] at hn
      have hlen : (q : ℝ) * T₁ - (m : ℝ) * T ≤ T := by linarith
      calc |∫ t in ((m : ℝ) * T)..((q : ℝ) * T₁), F (γ₁ t)|
          ≤ M_F * ((q : ℝ) * T₁ - (m : ℝ) * T) := hn
        _ ≤ M_F * T := mul_le_mul_of_nonneg_left hlen (le_of_lt hMF_pos)
        _ = T * M_F := mul_comm _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_Fγ₁.intervalIntegrable (μ := MeasureTheory.volume) 0 ((m : ℝ) * T))
      (hcont_Fγ₁.intervalIntegrable (μ := MeasureTheory.volume) ((m : ℝ) * T) ((q : ℝ) * T₁))
    rw [hzero_q q] at hsplit
    have htotal : (m : ℝ) * (|I_γ| / 2) - T * M_F ≤ 0 := by
      have h1 := hsum_blocks m
      have h2 := (abs_le.mp hrem_bound).1
      have h3 : sgn * (∫ t in (0 : ℝ)..((m : ℝ) * T), F (γ₁ t)) +
          sgn * (∫ t in ((m : ℝ) * T)..((q : ℝ) * T₁), F (γ₁ t)) = 0 := by
        rw [← mul_add, hsplit, mul_zero]
      linarith
    have hm_strict : T * M_F < (m : ℝ) * (|I_γ| / 2) := by
      have h1 : 2 * T * M_F / |I_γ| ≤ (Nat.ceil (2 * T * M_F / |I_γ|) : ℝ) := Nat.le_ceil _
      have hm_cast : (Nat.ceil (2 * T * M_F / |I_γ|) : ℝ) + 1 ≤ (m : ℝ) := by
        have : (m_need : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
        dsimp only [m_need] at this; push_cast at this; exact this
      have hlt : 2 * T * M_F / |I_γ| < (m : ℝ) := by linarith
      have hmul := (div_lt_iff₀ hIγ_pos).mp hlt
      linarith
    linarith

/-- Every isolated oval periodic orbit of `christopherVF f M α β` on `{f = 0}` with non-zero
weighted line integral is an **algebraic limit cycle** of `christopherVF f M α β`. -/
theorem christopherVF_oval_isAlgebraicLimitCycle
    (f : MvPolynomial (Fin 2) ℝ) (hf_ne : f ≠ 0) (M α β : ℝ) (hα : α ≠ 0)
    {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : (christopherVF f M α β).IsPeriodicOrbit T γ)
    (honf : ∀ t, eval ![(γ t).1, (γ t).2] f = 0)
    (hposM : ∀ t, 0 < (γ t).1 + M)
    (hint_ne : ∫ t in (0 : ℝ)..T, deriv (fun u ↦ (γ u).2) t / ((γ t).1 + M) ≠ 0)
    (W₀ : Set (ℝ × ℝ)) (hW₀_open : IsOpen W₀) (hγW₀ : Set.range γ ⊆ W₀)
    (hW₀_isol : ∀ p ∈ W₀, eval ![p.1, p.2] f = 0 → p ∈ Set.range γ) :
    (christopherVF f M α β).IsAlgebraicLimitCycle T γ :=
  ⟨christopherVF_oval_isLimitCycle f M α β hα hper honf hposM hint_ne W₀ hW₀_open hγW₀ hW₀_isol,
    f, C α * pderiv 0 f + C β * pderiv 1 f, hf_ne, christopherVF_invariance f M α β, honf⟩

end LogarithmicRigidity
