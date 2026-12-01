/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4RealDescent

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 2. ODE Regularity, Flow Stepping, and Period-Annulus Obstruction -/

/-- Evaluation of a polynomial `f ∈ ℝ[x, y]` at `p : ℝ × ℝ` is differentiable with gradient
`(∂_x f(p), ∂_y f(p))`. -/
lemma hasFDerivAt_mvPoly_eval (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] f)
      (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 f) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 f) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul, add_zero]
    exact hasFDerivAt_const c p
  | add a b ha hb =>
    have h := ha.add hb
    have hfun : (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] (a + b)) =
        (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] a) +
        (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] b) := by
      funext q; exact map_add _ a b
    rw [hfun]
    convert h using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    simp only [map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.fst_apply, ContinuousLinearMap.snd_apply, smul_eq_mul]
    ring
  | mul_X a j ha =>
    have hXj : HasFDerivAt (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j))
        (if j = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      fin_cases j
      · simpa using hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
      · simpa using hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
    have hmul := ha.mul hXj
    have hfun : (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] (a * MvPolynomial.X j)) =
        (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] a) *
        (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)) := by
      funext q; exact map_mul _ a (MvPolynomial.X j)
    rw [hfun]
    convert hmul using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    fin_cases j <;>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.fst_apply, ContinuousLinearMap.snd_apply, smul_eq_mul,
        ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), map_one, map_zero, zero_ne_one, one_ne_zero] <;>
      ring

lemma continuous_mvPoly_eval (f : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] f) :=
  continuous_iff_continuousAt.mpr fun p ↦ (hasFDerivAt_mvPoly_eval f p).continuousAt

lemma continuous_evalAt (X : PlanarPolyVF) : Continuous X.evalAt :=
  (continuous_mvPoly_eval X.P).prodMk (continuous_mvPoly_eval X.Q)

/-- Along a `C¹` curve `α`, `t ↦ eval (α t) f` has derivative `α₁' ∂_x f + α₂' ∂_y f`. -/
lemma hasDerivAt_mvPoly_comp (f : MvPolynomial (Fin 2) ℝ) {α : ℝ → ℝ × ℝ} {t : ℝ}
    {vx vy : ℝ}
    (h1 : HasDerivAt (fun s ↦ (α s).1) vx t)
    (h2 : HasDerivAt (fun s ↦ (α s).2) vy t) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![(α s).1, (α s).2] f)
      (vx * MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 0 f) +
       vy * MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 1 f)) t := by
  have hα : HasDerivAt α (vx, vy) t := h1.prodMk h2
  have hcomp := (hasFDerivAt_mvPoly_eval f (α t)).comp_hasDerivAt t hα
  have hval : ((MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 0 f) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 1 f) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (vx, vy)) =
      vx * MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 0 f) +
      vy * MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 1 f) := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.fst_apply, ContinuousLinearMap.snd_apply, smul_eq_mul]
    ring
  rw [← hval]
  exact hcomp

/-- A polynomial vector field `X.evalAt` is Lipschitz on any closed ball `Metric.closedBall c R`. -/
lemma lipschitzOnWith_evalAt_closedBall (X : PlanarPolyVF) (c : ℝ × ℝ) (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L X.evalAt (Metric.closedBall c R) := by
  have hpoly : ∀ f : MvPolynomial (Fin 2) ℝ,
      ∃ L : NNReal, LipschitzOnWith L (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] f)
        (Metric.closedBall c R) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      exact ⟨0, by simpa using (LipschitzWith.const a).lipschitzOnWith (s := Metric.closedBall c R)⟩
    | add a b ha hb =>
      obtain ⟨La, hLa⟩ := ha
      obtain ⟨Lb, hLb⟩ := hb
      refine ⟨La + Lb, ?_⟩
      have hsum : (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] (a + b)) =
          (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] a) +
          (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] b) := by
        funext q; exact map_add _ a b
      rw [hsum]
      exact hLa.add hLb
    | mul_X a j ha =>
      obtain ⟨La, hLa⟩ := ha
      obtain ⟨Ma, hMa⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn
        (continuous_mvPoly_eval a).continuousOn
      obtain ⟨Mj, hMj⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn
        (continuous_mvPoly_eval (MvPolynomial.X j)).continuousOn
      set Ma' : NNReal := Real.toNNReal (max Ma 0)
      set Mj' : NNReal := Real.toNNReal (max Mj 0)
      refine ⟨Ma' * 1 + La * Mj', ?_⟩
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro p hp q hq
      rw [map_mul, map_mul, Real.dist_eq]
      have hXj_lip : |MvPolynomial.eval ![p.1, p.2] (MvPolynomial.X j) -
          MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)| ≤ dist p q := by
        fin_cases j
        · simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, Prod.dist_eq]
          exact le_trans (le_of_eq (Real.dist_eq p.1 q.1).symm) (le_max_left _ _)
        · simp only [MvPolynomial.eval_X, Matrix.cons_val_one, Prod.dist_eq]
          exact le_trans (le_of_eq (Real.dist_eq p.2 q.2).symm) (le_max_right _ _)
      have ha_lip : |MvPolynomial.eval ![p.1, p.2] a - MvPolynomial.eval ![q.1, q.2] a| ≤
          (La : ℝ) * dist p q := by
        simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hLa) p hp q hq
      have hMa_p : |MvPolynomial.eval ![p.1, p.2] a| ≤ (Ma' : ℝ) := by
        have h1 : ‖MvPolynomial.eval ![p.1, p.2] a‖ ≤ max Ma 0 := le_trans (hMa p hp) (le_max_left _ _)
        rw [Real.norm_eq_abs] at h1
        exact le_trans h1 (Real.le_coe_toNNReal (max Ma 0))
      have hMj_q : |MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)| ≤ (Mj' : ℝ) := by
        have h1 : ‖MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)‖ ≤ max Mj 0 :=
          le_trans (hMj q hq) (le_max_left _ _)
        rw [Real.norm_eq_abs] at h1
        exact le_trans h1 (Real.le_coe_toNNReal (max Mj 0))
      have hsplit : MvPolynomial.eval ![p.1, p.2] a * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.X j) -
          MvPolynomial.eval ![q.1, q.2] a * MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j) =
          MvPolynomial.eval ![p.1, p.2] a * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.X j) -
            MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)) +
          (MvPolynomial.eval ![p.1, p.2] a - MvPolynomial.eval ![q.1, q.2] a) *
            MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j) := by ring
      rw [hsplit]
      calc |MvPolynomial.eval ![p.1, p.2] a * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.X j) -
              MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)) +
            (MvPolynomial.eval ![p.1, p.2] a - MvPolynomial.eval ![q.1, q.2] a) *
              MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)|
          ≤ |MvPolynomial.eval ![p.1, p.2] a| * |MvPolynomial.eval ![p.1, p.2] (MvPolynomial.X j) -
              MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)| +
            |MvPolynomial.eval ![p.1, p.2] a - MvPolynomial.eval ![q.1, q.2] a| *
              |MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)| := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_mul]
        _ ≤ (Ma' : ℝ) * dist p q + ((La : ℝ) * dist p q) * (Mj' : ℝ) := by
            gcongr
        _ = ((Ma' * 1 + La * Mj' : NNReal) : ℝ) * dist p q := by push_cast; ring
  obtain ⟨LP, hLP⟩ := hpoly X.P
  obtain ⟨LQ, hLQ⟩ := hpoly X.Q
  exact ⟨max LP LQ, hLP.prodMk hLQ⟩

/-- No periodic orbit of `X` can pass through a singularity `X.evalAt p = (0, 0)`. -/
lemma periodicOrbit_evalAt_ne_zero (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) (t₀ : ℝ) : X.evalAt (γ t₀) ≠ (0, 0) := by
  intro h0
  rcases hper with ⟨hT, hdx, hdy, hshift, hmin⟩
  -- Compare `γ` with the constant trajectory `t ↦ γ t₀` on `[t₀, t₀ + T]` via Gronwall uniqueness.
  have hcont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((hdx t).prodMk (hdy t)).continuousAt
  have hcomp : IsCompact (γ '' Set.Icc (t₀ - 1) (t₀ + T + 1)) := isCompact_Icc.image hcont
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (γ t₀)
  obtain ⟨L, hLip⟩ := lipschitzOnWith_evalAt_closedBall X (γ t₀) R
  have hR_nn : 0 ≤ R := by
    have := hR ⟨t₀, ⟨by linarith, by linarith⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_self] at this; exact this
  have huniq : ∀ t ∈ Set.Icc t₀ (t₀ + T), γ t = γ t₀ := fun t ht ↦
    ODE_solution_unique_of_mem_Icc
      (v := fun _ p ↦ X.evalAt p) (s := fun _ ↦ Metric.closedBall (γ t₀) R)
      (K := L) (a := t₀ - 1) (b := t₀ + T + 1)
      (fun _ _ ↦ hLip)
      ⟨by linarith, by linarith⟩
      (hcont.continuousOn)
      (fun t _ ↦ (hdx t).prodMk (hdy t))
      (fun t ht' ↦ hR ⟨t, Set.Ioo_subset_Icc_self ht', rfl⟩)
      (continuous_const.continuousOn)
      (fun t _ ↦ by
        have hc : HasDerivAt (fun _ : ℝ ↦ γ t₀) (0, 0) t := hasDerivAt_const t (γ t₀)
        rwa [← h0] at hc)
      (fun _ _ ↦ Metric.mem_closedBall_self hR_nn)
      rfl ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Now `γ (t₀ + T/2) = γ t₀`. Wait: by periodicity, `γ` is constant on `[t₀, t₀ + T]`, so
  -- `γ (T/2) = γ 0`!
  have hconst_on : ∀ t ∈ Set.Icc t₀ (t₀ + T), γ t = γ t₀ := huniq
  -- Find an integer `n` such that `t₀ ≤ n * T`? Even simpler: `γ (t + k * T) = γ t` for all `k : ℤ`.
  have hper_int : ∀ (k : ℤ) (t : ℝ), γ (t + k * T) = γ t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      push_cast
      rw [show t + ((n : ℝ) + 1) * T = (t + (n : ℝ) * T) + T by ring, hshift]
      exact ih t
    | pred n ih =>
      intro t
      push_cast
      have h1 := hshift (t + (-(n : ℝ) - 1) * T)
      rw [show t + (-(n : ℝ) - 1) * T + T = t + (-(n : ℝ)) * T by ring] at h1
      rw [← h1]
      simpa using ih t
  -- Pick `n : ℤ` so that `0 + n * T ∈ [t₀, t₀ + T]` and `T/2 + m * T ∈ [t₀, t₀ + T]`.
  set n0 : ℤ := ⌈t₀ / T⌉
  have hn0_lo : t₀ ≤ (n0 : ℝ) * T := by
    have := Int.le_ceil (t₀ / T)
    rwa [div_le_iff₀ hT] at this
  have hn0_hi : (n0 : ℝ) * T ≤ t₀ + T := by
    have := Int.ceil_lt_add_one (t₀ / T)
    have h1 : (n0 : ℝ) < t₀ / T + 1 := this
    have h2 : (n0 : ℝ) * T < (t₀ / T + 1) * T := mul_lt_mul_of_pos_right h1 hT
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hT), one_mul] at h2
    linarith
  have hγ0 : γ 0 = γ t₀ := by
    have := hconst_on ((n0 : ℝ) * T) ⟨hn0_lo, hn0_hi⟩
    rwa [← zero_add ((n0 : ℝ) * T), hper_int n0 0] at this
  set n1 : ℤ := ⌈(t₀ - T / 2) / T⌉
  have hn1_lo : t₀ ≤ T / 2 + (n1 : ℝ) * T := by
    have := Int.le_ceil ((t₀ - T / 2) / T)
    rw [div_le_iff₀ hT] at this
    linarith
  have hn1_hi : T / 2 + (n1 : ℝ) * T ≤ t₀ + T := by
    have := Int.ceil_lt_add_one ((t₀ - T / 2) / T)
    have h2 : (n1 : ℝ) * T < ((t₀ - T / 2) / T + 1) * T := mul_lt_mul_of_pos_right this hT
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hT), one_mul] at h2
    linarith
  have hγhalf : γ (T / 2) = γ t₀ := by
    have := hconst_on (T / 2 + (n1 : ℝ) * T) ⟨hn1_lo, hn1_hi⟩
    rwa [hper_int n1 (T / 2)] at this
  exact hmin (T / 2) ⟨by linarith, by linarith⟩ (hγhalf.trans hγ0.symm)

/-- **Local Flow Stepping + Gronwall Continuous Dependence**: Given a `C¹` solution `γ` of `X`
on `[0, B]` (`B > 0`) and a tube radius `r > 0`, there exist `ε > 0` and `L ≥ 0` such that for
every initial point `q` with `‖q - γ 0‖ < ε`, there is a `C¹` solution `α : ℝ → ℝ × ℝ` of `X`
on `[0, B]` with `α 0 = q` and `‖α t - γ t‖ ≤ ‖q - γ 0‖ * exp (L * t) ≤ r / 2` for all
`t ∈ [0, B]`. -/
lemma exists_nearby_ode_solution (X : PlanarPolyVF) {γ : ℝ → ℝ × ℝ} {B r : ℝ}
    (hB : 0 < B) (hr : 0 < r)
    (hdx : ∀ t, HasDerivAt (fun s ↦ (γ s).1) (X.evalAt (γ t)).1 t)
    (hdy : ∀ t, HasDerivAt (fun s ↦ (γ s).2) (X.evalAt (γ t)).2 t) :
    ∃ (ε : ℝ) (L : NNReal), 0 < ε ∧
      ∀ q : ℝ × ℝ, dist q (γ 0) < ε →
        ∃ α : ℝ → ℝ × ℝ,
          α 0 = q ∧
          (∀ t ∈ Set.Icc (0 : ℝ) B, HasDerivWithinAt α (X.evalAt (α t)) (Set.Icc 0 B) t) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) B, dist (α t) (γ t) ≤ dist q (γ 0) * Real.exp ((L : ℝ) * t)) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) B, dist (α t) (γ t) ≤ r / 2) := by
  have hcont_γ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((hdx t).prodMk (hdy t)).continuousAt
  have hcomp_γ : IsCompact (γ '' Set.Icc (0 : ℝ) B) := isCompact_Icc.image hcont_γ
  obtain ⟨R₀, hR₀⟩ := hcomp_γ.isBounded.subset_closedBall (γ 0)
  have hR₀_nn : 0 ≤ R₀ := by
    have := hR₀ ⟨0, Set.left_mem_Icc.mpr (le_of_lt hB), rfl⟩
    rw [Metric.mem_closedBall, dist_self] at this; exact this
  set R := R₀ + 2 * r
  obtain ⟨L, hLip⟩ := lipschitzOnWith_evalAt_closedBall X (γ 0) R
  have hball_comp : IsCompact (Metric.closedBall (γ 0) R) := isCompact_closedBall _ _
  obtain ⟨M₀, hM₀⟩ := hball_comp.exists_bound_of_continuousOn (continuous_evalAt X).continuousOn
  set M : NNReal := Real.toNNReal (max M₀ 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : (1 : ℝ) ≤ max M₀ 1 := le_max_right M₀ 1
    have h2 : (1 : ℝ) ≤ (M : ℝ) := le_trans this (Real.le_coe_toNNReal _)
    linarith
  have hM_bound : ∀ p ∈ Metric.closedBall (γ 0) R, ‖X.evalAt p‖ ≤ (M : ℝ) := fun p hp ↦
    le_trans (hM₀ p hp) (le_trans (le_max_left M₀ 1) (Real.le_coe_toNNReal _))
  -- Choose integer `N ≥ 1` so step size `h = B / N` satisfies `M * h ≤ r / 2`.
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M : ℝ) * B / r)
  set N' : ℕ := max N 1
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  set h : ℝ := B / (N' : ℝ)
  have hh_pos : 0 < h := div_pos hB hN'_pos
  have hMh : (M : ℝ) * h ≤ r / 2 := by
    have hN_le : (N : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr (le_max_left N 1)
    have hgt : 2 * (M : ℝ) * B / r < (N' : ℝ) := lt_of_lt_of_le hN hN_le
    rw [div_lt_iff₀ hr] at hgt
    dsimp [h]
    rw [mul_div_assoc', div_le_div_iff₀ hN'_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  set ε : ℝ := (r / 2) / Real.exp ((L : ℝ) * B)
  have hε_pos : 0 < ε := div_pos (by linarith) (Real.exp_pos _)
  refine ⟨ε, L, hε_pos, fun q hq ↦ ?_⟩
  have hq_exp : ∀ t ∈ Set.Icc (0 : ℝ) B, dist q (γ 0) * Real.exp ((L : ℝ) * t) ≤ r / 2 := by
    intro t ht
    have hexp_le : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * B) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg L))
    have h1 : dist q (γ 0) * Real.exp ((L : ℝ) * t) ≤
        ε * Real.exp ((L : ℝ) * B) :=
      mul_le_mul (le_of_lt hq) hexp_le (Real.exp_nonneg _) (le_of_lt hε_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos _))] at h1
  -- Build the solution inductively on `[0, k * h]` for `k = 0, 1, ..., N'`.
  have hstep : ∀ k : ℕ, k ≤ N' →
      ∃ α : ℝ → ℝ × ℝ,
        α 0 = q ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (k * h),
          HasDerivWithinAt α (X.evalAt (α t)) (Set.Icc 0 (k * h)) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (k * h),
          dist (α t) (γ t) ≤ dist q (γ 0) * Real.exp ((L : ℝ) * t)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ q, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have ht0 : t = 0 := by simp at ht; linarith
        subst ht0
        have hsub : Set.Icc (0 : ℝ) ((0 : ℕ) * h) = {0} := by simp
        rw [hsub]
        rw [hasDerivWithinAt_iff_tendsto_slope]; simp [Set.diff_self]
      · have ht0 : t = 0 := by simp at ht; linarith
        subst ht0; simp
    | succ k ih =>
      intro hk_le
      obtain ⟨α₀, hα₀0, hα₀_deriv, hα₀_dist⟩ := ih (Nat.le_of_succ_le hk_le)
      set t₁ : ℝ := (k : ℝ) * h
      set t₂ : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have ht₁_nn : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh_pos)
      have ht₁_le_t₂ : t₁ ≤ t₂ := by
        dsimp [t₁, t₂]; push_cast; linarith
      have ht₂_le_B : t₂ ≤ B := by
        dsimp [t₂, h]
        rw [mul_div_assoc', div_le_iff₀ hN'_pos]
        have : ((k + 1 : ℕ) : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr hk_le
        nlinarith
      have ht₁_le_B : t₁ ≤ B := le_trans ht₁_le_t₂ ht₂_le_B
      -- `α₀ t₁` is within `r / 2` of `γ t₁`, hence the closed ball of radius `r / 2` around `α₀ t₁`
      -- lies inside `Metric.closedBall (γ 0) R`.
      have hdist_t₁ : dist (α₀ t₁) (γ t₁) ≤ r / 2 :=
        le_trans (hα₀_dist t₁ ⟨ht₁_nn, le_rfl⟩) (hq_exp t₁ ⟨ht₁_nn, ht₁_le_B⟩)
      have hball_sub : Metric.closedBall (α₀ t₁) (r / 2) ⊆ Metric.closedBall (γ 0) R := by
        intro p hp
        rw [Metric.mem_closedBall] at hp ⊢
        have hγ_in : dist (γ t₁) (γ 0) ≤ R₀ :=
          hR₀ ⟨t₁, ⟨ht₁_nn, ht₁_le_B⟩, rfl⟩
        calc dist p (γ 0) ≤ dist p (α₀ t₁) + dist (α₀ t₁) (γ 0) := dist_triangle _ _ _
          _ ≤ dist p (α₀ t₁) + (dist (α₀ t₁) (γ t₁) + dist (γ t₁) (γ 0)) := by
            linarith [dist_triangle (α₀ t₁) (γ t₁) (γ 0)]
          _ ≤ r / 2 + (r / 2 + R₀) := by linarith
          _ ≤ R := by dsimp [R]; linarith
      -- Apply Picard–Lindelöf on `[t₁, t₂]` starting at `α₀ t₁`!
      have hPL : IsPicardLindelof (fun (_ : ℝ) p ↦ X.evalAt p)
          ⟨t₁, Set.left_mem_Icc.mpr ht₁_le_t₂⟩ (α₀ t₁) ⟨r / 2, by linarith⟩ 0 M L :=
        { lipschitzOnWith := fun _ _ ↦ hLip.mono hball_sub
          continuousOn := fun _ _ ↦ continuousOn_const
          norm_le := fun _ _ p hp ↦ hM_bound p (hball_sub hp)
          mul_max_le := by
            have h1 : t₂ - t₁ = h := by dsimp [t₁, t₂]; push_cast; ring
            have h2 : max (t₂ - t₁) (t₁ - t₁) = h := by
              rw [h1, sub_self, max_eq_left (le_of_lt hh_pos)]
            dsimp only [Subtype.coe_mk, NNReal.coe_zero, sub_zero]
            rw [h2]
            exact hMh }
      obtain ⟨β, hβ_init, hβ_deriv⟩ :=
        hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self (le_refl (0 : ℝ)))
      -- Patch `α₀` on `[0, t₁]` and `β` on `[t₁, t₂]`.
      let α : ℝ → ℝ × ℝ := fun t ↦ if t ≤ t₁ then α₀ t else β t
      have hα_le : ∀ t ≤ t₁, α t = α₀ t := fun t ht ↦ by simp [α, ht]
      have hα_ge : ∀ t, t₁ ≤ t → α t = β t := fun t ht ↦ by
        by_cases hlt : t ≤ t₁
        · have heq : t = t₁ := le_antisymm hlt ht
          subst heq; simp [α, hβ_init]
        · simp [α, hlt]
      have hα_deriv_Icc : ∀ t ∈ Set.Icc (0 : ℝ) t₂,
          HasDerivWithinAt α (X.evalAt (α t)) (Set.Icc 0 t₂) t := by
        intro t ht
        rcases lt_trichotomy t t₁ with hlt | rfl | hgt
        · have hd := hα₀_deriv t ⟨ht.1, le_of_lt hlt⟩
          have hev : α =ᶠ[nhdsWithin t (Set.Icc 0 t₂)] α₀ := by
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
            exact hα_le s (le_of_lt hs)
          have hsub : Set.Icc 0 t₁ ∈ nhdsWithin t (Set.Icc 0 t₂) := by
            rw [mem_nhdsWithin]
            refine ⟨Set.Iio t₁, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, le_of_lt hs.1⟩⟩
          exact ((hd.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq hev (hα_le t (le_of_lt hlt)))
            |> fun h' ↦ by rwa [← hα_le t (le_of_lt hlt)] at h'
        · -- Glue at `t = t₁` using left and right derivatives!
          have hdL : HasDerivWithinAt α (X.evalAt (α t₁)) (Set.Icc 0 t₁) t₁ := by
            have hd := hα₀_deriv t₁ ⟨ht₁_nn, le_rfl⟩
            have hcongr := hd.congr (fun s hs ↦ hα_le s hs.2) (hα_le t₁ le_rfl)
            rwa [← hα_le t₁ le_rfl] at hcongr
          have hdR : HasDerivWithinAt α (X.evalAt (α t₁)) (Set.Icc t₁ t₂) t₁ := by
            have hd := hβ_deriv t₁ ⟨le_rfl, ht₁_le_t₂⟩
            have hcongr := hd.congr (fun s hs ↦ hα_ge s hs.1) (hα_ge t₁ le_rfl)
            rwa [← hα_ge t₁ le_rfl] at hcongr
          have hunion : Set.Icc (0 : ℝ) t₁ ∪ Set.Icc t₁ t₂ = Set.Icc 0 t₂ :=
            Set.Icc_union_Icc_eq_Icc ht₁_nn ht₁_le_t₂
          rw [← hunion]
          exact hdL.union hdR
        · have hd := hβ_deriv t ⟨le_of_lt hgt, ht.2⟩
          have hev : α =ᶠ[nhdsWithin t (Set.Icc 0 t₂)] β := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
            exact hα_ge s (le_of_lt hs)
          have hsub : Set.Icc t₁ t₂ ∈ nhdsWithin t (Set.Icc 0 t₂) := by
            rw [mem_nhdsWithin]
            refine ⟨Set.Ioi t₁, isOpen_Ioi, hgt, fun s hs ↦ ⟨le_of_lt hs.1, hs.2.2⟩⟩
          exact ((hd.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq hev (hα_ge t (le_of_lt hgt)))
            |> fun h' ↦ by rwa [← hα_ge t (le_of_lt hgt)] at h'
      -- Bootstrap `β t ∈ Metric.closedBall (α₀ t₁) (3 * r / 4) ⊆ Metric.closedBall (γ 0) R`
      -- via compactness of the first-exit set + IVT + Mean Value Inequality.
      have hball_sub34 : Metric.closedBall (α₀ t₁) (3 * r / 4) ⊆ Metric.closedBall (γ 0) R := by
        intro p hp
        rw [Metric.mem_closedBall] at hp ⊢
        have hγ_in : dist (γ t₁) (γ 0) ≤ R₀ := hR₀ ⟨t₁, ⟨ht₁_nn, ht₁_le_B⟩, rfl⟩
        calc dist p (γ 0) ≤ dist p (α₀ t₁) + dist (α₀ t₁) (γ 0) := dist_triangle _ _ _
          _ ≤ dist p (α₀ t₁) + (dist (α₀ t₁) (γ t₁) + dist (γ t₁) (γ 0)) := by
            linarith [dist_triangle (α₀ t₁) (γ t₁) (γ 0)]
          _ ≤ 3 * r / 4 + (r / 2 + R₀) := by linarith
          _ ≤ R := by dsimp [R]; linarith
      have hα_in_ball : ∀ t ∈ Set.Icc t₁ t₂, α t ∈ Metric.closedBall (γ 0) R := by
        intro t ht
        rw [hα_ge t ht.1]
        have hβ_cont : ContinuousOn β (Set.Icc t₁ t₂) :=
          fun s hs ↦ (hβ_deriv s hs).continuousWithinAt
        have hβ_le34 : dist (β t) (α₀ t₁) ≤ 3 * r / 4 := by
          by_contra hgt
          push Not at hgt
          let S : Set ℝ := Set.Icc t₁ t₂ ∩ {s | 3 * r / 4 ≤ dist (β s) (α₀ t₁)}
          have hS_ne : S.Nonempty := ⟨t, ht, le_of_lt hgt⟩
          have hdist_cont : ContinuousOn (fun s ↦ dist (β s) (α₀ t₁)) (Set.Icc t₁ t₂) :=
            continuous_dist.comp_continuousOn (hβ_cont.prodMk continuousOn_const)
          have hS_comp : IsCompact S :=
            isCompact_Icc.of_isClosed_subset
              (hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
              Set.inter_subset_left
          obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
          have htstar_ge : 3 * r / 4 ≤ dist (β tstar) (α₀ t₁) := htstar_mem.2
          have htstar_gt : t₁ < tstar := by
            rcases eq_or_lt_of_le htstar_mem.1.1 with heq | hlt
            · exfalso
              have h0 : dist (β tstar) (α₀ t₁) = 0 := by rw [← heq, hβ_init, dist_self]
              linarith [htstar_ge, h0]
            · exact hlt
          have hall_le : ∀ s ∈ Set.Icc t₁ tstar, dist (β s) (α₀ t₁) ≤ 3 * r / 4 := by
            intro s hs
            rcases eq_or_lt_of_le hs.2 with heq | hlt
            · rw [heq]
              by_contra hgt'
              push Not at hgt'
              have hivt := intermediate_value_Icc (le_of_lt htstar_gt)
                (f := fun u ↦ dist (β u) (α₀ t₁))
                (hdist_cont.mono (Set.Icc_subset_Icc_right htstar_mem.1.2))
              have hmem_ivt : 3 * r / 4 ∈ Set.Icc (dist (β t₁) (α₀ t₁)) (dist (β tstar) (α₀ t₁)) :=
                ⟨by rw [hβ_init, dist_self]; linarith, le_of_lt hgt'⟩
              obtain ⟨u, hu_Icc, hu_eq⟩ := hivt hmem_ivt
              have hu_lt : u < tstar := by
                rcases eq_or_lt_of_le hu_Icc.2 with heq' | hlt'
                · rw [heq'] at hu_eq; linarith
                · exact hlt'
              have hu_S : u ∈ S := ⟨⟨hu_Icc.1, le_trans hu_Icc.2 htstar_mem.1.2⟩, le_of_eq hu_eq.symm⟩
              exact not_lt_of_ge (htstar_min hu_S) hu_lt
            · by_contra hgt'
              push Not at hgt'
              have hs_S : s ∈ S := ⟨⟨hs.1, le_trans hs.2 htstar_mem.1.2⟩, le_of_lt hgt'⟩
              exact not_lt_of_ge (htstar_min hs_S) hlt
          have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := β) (f' := fun s ↦ X.evalAt (β s)) (s := Set.Icc t₁ tstar) (C := (M : ℝ))
            (fun s hs ↦ (hβ_deriv s ⟨hs.1, le_trans hs.2 htstar_mem.1.2⟩).mono
              (Set.Icc_subset_Icc_right htstar_mem.1.2))
            (fun s hs ↦ hM_bound (β s) (hball_sub34 (hall_le s hs)))
            (convex_Icc t₁ tstar) ⟨le_rfl, le_of_lt htstar_gt⟩ ⟨le_of_lt htstar_gt, le_rfl⟩
          rw [hβ_init, ← dist_eq_norm, Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt htstar_gt))] at hmvi
          have hle_h : tstar - t₁ ≤ h := by
            have : t₂ - t₁ = h := by dsimp [t₁, t₂]; push_cast; ring
            linarith [htstar_mem.1.2]
          have hbound : dist (β tstar) (α₀ t₁) ≤ r / 2 :=
            le_trans hmvi (le_trans (mul_le_mul_of_nonneg_left hle_h (NNReal.coe_nonneg M)) hMh)
          linarith [htstar_ge, hbound]
        exact hball_sub34 hβ_le34
      refine ⟨α, by rw [hα_le 0 ht₁_nn, hα₀0], hα_deriv_Icc, fun t ht ↦ ?_⟩
      by_cases hle : t ≤ t₁
      · rw [hα_le t hle]; exact hα₀_dist t ⟨ht.1, hle⟩
      · push Not at hle
        -- Apply `norm_le_gronwallBound_of_norm_deriv_right_le` to `α - γ` on `[t₁, t₂]`
        have hα_cont : ContinuousOn α (Set.Icc t₁ t₂) :=
          fun s hs ↦ (hα_deriv_Icc s ⟨le_trans ht₁_nn hs.1, hs.2⟩).continuousWithinAt.mono
            (Set.Icc_subset_Icc_left ht₁_nn)
        have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
          (f := fun s ↦ α s - γ s)
          (f' := fun s ↦ X.evalAt (α s) - X.evalAt (γ s))
          (δ := dist (α t₁) (γ t₁)) (K := (L : ℝ)) (ε := 0) (a := t₁) (b := t₂)
          (hα_cont.sub hcont_γ.continuousOn)
          (fun s hs ↦ by
            have hmem : Set.Icc (0 : ℝ) t₂ ∈ nhdsWithin s (Set.Ici s) := by
              rw [mem_nhdsWithin]
              exact ⟨Set.Iio t₂, isOpen_Iio, hs.2, fun u hu ↦ ⟨le_trans ht₁_nn (le_trans hs.1 hu.2), le_of_lt hu.1⟩⟩
            have hdα : HasDerivWithinAt α (X.evalAt (α s)) (Set.Ici s) s :=
              (hα_deriv_Icc s ⟨le_trans ht₁_nn hs.1, le_of_lt hs.2⟩).mono_of_mem_nhdsWithin hmem
            have hdγ : HasDerivWithinAt γ (X.evalAt (γ s)) (Set.Ici s) s :=
              ((hdx s).prodMk (hdy s)).hasDerivWithinAt
            exact hdα.sub hdγ)
          (by rw [← dist_eq_norm])
          (fun s hs ↦ by
            rw [add_zero, ← dist_eq_norm, ← dist_eq_norm]
            have hγ_ball : γ s ∈ Metric.closedBall (γ 0) R := by
              have h0 := hR₀ ⟨s, ⟨le_trans ht₁_nn hs.1, le_trans (le_of_lt hs.2) ht₂_le_B⟩, rfl⟩
              exact Metric.closedBall_subset_closedBall (by dsimp [R]; linarith) h0
            exact (lipschitzOnWith_iff_dist_le_mul.mp hLip) (α s)
              (hα_in_ball s (Set.Ico_subset_Icc_self hs)) (γ s) hγ_ball)
          t ⟨le_of_lt hle, ht.2⟩
        rw [← dist_eq_norm] at hgron
        have hgb : gronwallBound (dist (α t₁) (γ t₁)) (L : ℝ) 0 (t - t₁) =
            dist (α t₁) (γ t₁) * Real.exp ((L : ℝ) * (t - t₁)) := by
          dsimp [gronwallBound]
          split_ifs with hK
          · rw [hK]; simp
          · simp
        rw [hgb] at hgron
        have hdt1 : dist (α t₁) (γ t₁) ≤ dist q (γ 0) * Real.exp ((L : ℝ) * t₁) := by
          rw [hα_le t₁ le_rfl]; exact hα₀_dist t₁ ⟨ht₁_nn, le_rfl⟩
        calc dist (α t) (γ t) ≤ dist (α t₁) (γ t₁) * Real.exp ((L : ℝ) * (t - t₁)) := hgron
          _ ≤ (dist q (γ 0) * Real.exp ((L : ℝ) * t₁)) * Real.exp ((L : ℝ) * (t - t₁)) :=
            mul_le_mul_of_nonneg_right hdt1 (Real.exp_nonneg _)
          _ = dist q (γ 0) * Real.exp ((L : ℝ) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨α, hα0, hα_deriv, hα_dist⟩ := hstep N' le_rfl
  have hN'h : (N' : ℝ) * h = B := mul_div_cancel₀ B (ne_of_gt hN'_pos)
  rw [hN'h] at hα_deriv hα_dist
  exact ⟨α, hα0, hα_deriv, hα_dist, fun t ht ↦ le_trans (hα_dist t ht) (hq_exp t ht)⟩

/-! ## 3. Unified Period-Annulus Obstruction from a `C¹` Local First Integral -/

/-- Periodic extension of a `C¹` trajectory `α` on `[0, T]` with `α T = α 0` and
`α'(t) = X.evalAt (α t)` on `[0, T]`, yielding a genuine global `C¹` periodic orbit of `X`. -/
lemma periodic_extension_of_closed_segment (X : PlanarPolyVF) {T : ℝ} (hT : 0 < T)
    {α : ℝ → ℝ × ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt α (X.evalAt (α t)) (Set.Icc 0 T) t)
    (hclosed : α T = α 0)
    (hmin : ∀ s ∈ Set.Ioo (0 : ℝ) T, α s ≠ α 0) :
    ∃ γ : ℝ → ℝ × ℝ, X.IsPeriodicOrbit T γ ∧ Set.range γ = α '' Set.Icc 0 T := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ α (t - (⌊t / T⌋ : ℤ) * T)
  have hmod_mem : ∀ t : ℝ, t - (⌊t / T⌋ : ℤ) * T ∈ Set.Ico (0 : ℝ) T := by
    intro t
    have hlo : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have hhi : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    constructor
    · have := mul_le_mul_of_nonneg_right hlo (le_of_lt hT)
      rw [div_mul_cancel₀ _ (ne_of_gt hT)] at this
      linarith
    · have := mul_lt_mul_of_pos_right hhi hT
      rw [div_mul_cancel₀ _ (ne_of_gt hT), add_mul, one_mul] at this
      linarith
  have hshift : ∀ t : ℝ, γ (t + T) = γ t := by
    intro t
    dsimp [γ]
    have hfl : ⌊(t + T) / T⌋ = ⌊t / T⌋ + 1 := by
      rw [add_div, div_self (ne_of_gt hT), Int.floor_add_one]
    rw [hfl]
    push_cast
    congr 1; ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (X.evalAt (γ t)) t := by
    intro t
    set k : ℤ := ⌊t / T⌋
    set s₀ : ℝ := t - (k : ℝ) * T
    have hs₀ : s₀ ∈ Set.Ico (0 : ℝ) T := hmod_mem t
    by_cases hs0 : s₀ = 0
    · -- At `t = k * T`, combine left derivative (from `α` near `T`) and right derivative (near `0`).
      have ht_eq : t = (k : ℝ) * T := sub_eq_zero.mp hs0
      have hγ_t : γ t = α 0 := by dsimp [γ]; rw [show t - (⌊t / T⌋ : ℝ) * T = s₀ from rfl, hs0]
      -- Right derivative on `[t, t + T / 2]`
      have hdR : HasDerivWithinAt γ (X.evalAt (γ t)) (Set.Ici t) t := by
        have hmaps : Set.MapsTo (fun u : ℝ ↦ u - (k : ℝ) * T) (Set.Icc t (t + T / 2)) (Set.Icc 0 T) := by
          intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h0_d : HasDerivWithinAt α (X.evalAt (α (t - (k : ℝ) * T))) (Set.Icc 0 T) (t - (k : ℝ) * T) := by
          rw [show t - (k : ℝ) * T = 0 by linarith]; exact hderiv 0 ⟨le_rfl, le_of_lt hT⟩
        have hsub_d : HasDerivWithinAt (fun u : ℝ ↦ u - (k : ℝ) * T) 1 (Set.Icc t (t + T / 2)) t :=
          (hasDerivWithinAt_id t (Set.Icc t (t + T / 2))).sub_const ((k : ℝ) * T)
        have hcomp := h0_d.scomp t hsub_d hmaps
        simp only [one_smul] at hcomp
        have heq_on : Set.EqOn γ (fun u ↦ α (u - (k : ℝ) * T)) (Set.Icc t (t + T / 2)) := by
          intro u hu
          dsimp [γ]
          have hfl : ⌊u / T⌋ = k := by
            rw [Int.floor_eq_iff]
            exact ⟨(le_div_iff₀ hT).mpr (by linarith [hu.1]),
              (div_lt_iff₀ hT).mpr (by linarith [hu.2])⟩
          rw [hfl]
        have hd_icc : HasDerivWithinAt γ (X.evalAt (γ t)) (Set.Icc t (t + T / 2)) t := by
          rw [hγ_t]
          exact hcomp.congr heq_on (by dsimp only [Function.comp_apply]; rw [hγ_t, ht_eq, sub_self])
        have hmem : Set.Icc t (t + T / 2) ∈ nhdsWithin t (Set.Ici t) := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio (t + T / 2), isOpen_Iio, show t < t + T / 2 by linarith,
            fun u hu ↦ ⟨hu.2, le_of_lt hu.1⟩⟩
        exact hd_icc.mono_of_mem_nhdsWithin hmem
      -- Left derivative on `[t - T / 2, t]`
      have hdL : HasDerivWithinAt γ (X.evalAt (γ t)) (Set.Iic t) t := by
        have hmaps : Set.MapsTo (fun u : ℝ ↦ u - ((k - 1 : ℤ) : ℝ) * T)
            (Set.Icc (t - T / 2) t) (Set.Icc 0 T) := by
          intro u hu; push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hT_d : HasDerivWithinAt α (X.evalAt (α (t - ((k - 1 : ℤ) : ℝ) * T)))
            (Set.Icc 0 T) (t - ((k - 1 : ℤ) : ℝ) * T) := by
          rw [show t - ((k - 1 : ℤ) : ℝ) * T = T by push_cast; linarith]
          exact hderiv T ⟨le_of_lt hT, le_rfl⟩
        have hsub_d : HasDerivWithinAt (fun u : ℝ ↦ u - ((k - 1 : ℤ) : ℝ) * T) 1 (Set.Icc (t - T / 2) t) t :=
          (hasDerivWithinAt_id t (Set.Icc (t - T / 2) t)).sub_const (((k - 1 : ℤ) : ℝ) * T)
        have hcomp := hT_d.scomp t hsub_d hmaps
        simp only [one_smul] at hcomp
        have heq_on : Set.EqOn γ (fun u ↦ α (u - ((k - 1 : ℤ) : ℝ) * T))
            (Set.Icc (t - T / 2) t) := by
          intro u hu
          rcases eq_or_lt_of_le hu.2 with hu_eq | hlt
          · rw [hu_eq, hγ_t]; push_cast; rw [show t - ((k : ℝ) - 1) * T = T by linarith, hclosed]
          · dsimp [γ]
            have hfl : ⌊u / T⌋ = k - 1 := by
              rw [Int.floor_eq_iff]
              push_cast
              exact ⟨(le_div_iff₀ hT).mpr (by linarith [hu.1]),
                (div_lt_iff₀ hT).mpr (by linarith)⟩
            rw [hfl]
        have hd_icc : HasDerivWithinAt γ (X.evalAt (γ t)) (Set.Icc (t - T / 2) t) t := by
          rw [hγ_t, ← hclosed]
          exact hcomp.congr heq_on (by
            dsimp only [Function.comp_apply]
            rw [hγ_t]; push_cast; rw [show t - ((k : ℝ) - 1) * T = T by linarith, hclosed])
        have hmem : Set.Icc (t - T / 2) t ∈ nhdsWithin t (Set.Iic t) := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Ioi (t - T / 2), isOpen_Ioi, show t - T / 2 < t by linarith,
            fun u hu ↦ ⟨le_of_lt hu.1, hu.2⟩⟩
        exact hd_icc.mono_of_mem_nhdsWithin hmem
      have hunion := hdL.union hdR
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · -- Interior point `0 < s₀ < T`: `γ` agrees with `u ↦ α (u - k * T)` on a neighborhood of `t`.
      have hs_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 (Ne.symm hs0)
      have hnbhd : Set.Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) ∈ nhds t :=
        Ioo_mem_nhds (by linarith) (by linarith [hs₀.2])
      have hev : γ =ᶠ[nhds t] (fun u ↦ α (u - (k : ℝ) * T)) := by
        filter_upwards [hnbhd] with u hu
        dsimp [γ]
        have hfl : ⌊u / T⌋ = k := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [le_div_iff₀ hT]; exact le_of_lt hu.1
          · rw [div_lt_iff₀ hT]; exact hu.2
        rw [hfl]
      have hd_s0 : HasDerivAt α (X.evalAt (α s₀)) s₀ :=
        (hderiv s₀ ⟨le_of_lt hs_pos, le_of_lt hs₀.2⟩).hasDerivAt
          (Icc_mem_nhds hs_pos hs₀.2)
      have hd_comp : HasDerivAt (fun u ↦ α (u - (k : ℝ) * T)) (X.evalAt (α s₀)) t := by
        have hsub : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ) * T) 1 t := (hasDerivAt_id t).sub_const ((k : ℝ) * T)
        have hd_s0' : HasDerivAt α (X.evalAt (α s₀)) (t - (k : ℝ) * T) := hd_s0
        have h1 := hd_s0'.scomp t hsub
        rw [one_smul] at h1
        exact h1
      have hγ_t : γ t = α s₀ := rfl
      rw [hγ_t]
      exact hd_comp.congr_of_eventuallyEq hev
  refine ⟨γ, ⟨hT,
    fun t ↦ (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ_deriv t),
    fun t ↦ (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ_deriv t),
    hshift, fun s hs ↦ ?_⟩, ?_⟩
  · have hfl : ⌊s / T⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg (le_of_lt hs.1) (le_of_lt hT), (div_lt_one hT).mpr hs.2⟩
    have hγs : γ s = α s := by dsimp [γ]; rw [hfl]; simp
    have hγ0 : γ 0 = α 0 := by dsimp [γ]; simp
    rw [hγs, hγ0]
    exact hmin s hs
  · ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t - (⌊t / T⌋ : ℤ) * T, Set.Ico_subset_Icc_self (hmod_mem t), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      by_cases hsT : s = T
      · subst hsT; refine ⟨0, ?_⟩; dsimp [γ]; simp [hclosed]
      · refine ⟨s, ?_⟩
        have hs_lt : s < T := lt_of_le_of_ne hs.2 hsT
        have hfl : ⌊s / T⌋ = 0 := Int.floor_eq_zero_iff.mpr
          ⟨div_nonneg hs.1 (le_of_lt hT), (div_lt_one hT).mpr hs_lt⟩
        dsimp [γ]; rw [hfl]; simp

/-- **Unified Period-Annulus Obstruction**: If a periodic orbit `γ` of `X` has an open
neighborhood `U` on which there is a `C¹` first integral `u` (`X(u) = 0` on `U`) with
`∇u(γ 0) ≠ (0, 0)`, then `γ` is NOT a limit cycle (nearby orbits on the normal section close
up as distinct periodic orbits inside any open neighborhood `W` of `γ`). -/
theorem not_isLimitCycle_of_local_first_integral (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hlim : X.IsLimitCycle T γ)
    (U : Set (ℝ × ℝ)) (hU_open : IsOpen U) (hγU : Set.range γ ⊆ U)
    (u ux uy : ℝ × ℝ → ℝ)
    (hu_fderiv : ∀ p ∈ U, HasFDerivAt u
      (ux p • ContinuousLinearMap.fst ℝ ℝ ℝ + uy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hux_cont : ContinuousOn ux U) (huy_cont : ContinuousOn uy U)
    (hfirst : ∀ p ∈ U, (X.evalAt p).1 * ux p + (X.evalAt p).2 * uy p = 0)
    (hgrad0 : ux (γ 0) ≠ 0 ∨ uy (γ 0) ≠ 0) : False := by
  rcases hlim with ⟨hper, W, hW_open, hγW, hisol⟩
  -- Shrink `U` to `U ∩ W` so every orbit in `U'` automatically lies in `W`.
  let U' : Set (ℝ × ℝ) := U ∩ W
  have hU'_open : IsOpen U' := hU_open.inter hW_open
  have hγU' : Set.range γ ⊆ U' := Set.subset_inter hγU hγW
  rcases hper with ⟨hT, hdx, hdy, hshift, hmin⟩
  have hper' : X.IsPeriodicOrbit T γ := ⟨hT, hdx, hdy, hshift, hmin⟩
  have hcont_γ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((hdx t).prodMk (hdy t)).continuousAt
  set p₀ : ℝ × ℝ := γ 0
  set v : ℝ × ℝ := (ux p₀, uy p₀)
  set w : ℝ × ℝ := X.evalAt p₀
  have hp₀U : p₀ ∈ U := hγU ⟨0, rfl⟩
  have hp₀U' : p₀ ∈ U' := hγU' ⟨0, rfl⟩
  have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    rcases hgrad0 with h | h <;> positivity
  have hw_ne : w ≠ (0, 0) := periodicOrbit_evalAt_ne_zero X hper' 0
  have hw_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    have hdisj : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (Prod.ext h.1 h.2)
    rcases hdisj with h | h <;> positivity
  have hvw : w.1 * v.1 + w.2 * v.2 = 0 := hfirst p₀ hp₀U
  -- 1. Normal section `σ(s) = p₀ + s • v`: `u ∘ σ` is strictly increasing on `[-δ₁, δ₁]`.
  let σ : ℝ → ℝ × ℝ := fun s ↦ (p₀.1 + s * v.1, p₀.2 + s * v.2)
  have hσ_cont : Continuous σ :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hσ0 : σ 0 = p₀ := by simp [σ]
  let duσ : ℝ → ℝ := fun s ↦ v.1 * ux (σ s) + v.2 * uy (σ s)
  have hduσ_cont : ContinuousAt duσ 0 := by
    have hux0 : ContinuousAt ux (σ 0) := hux_cont.continuousAt (hU_open.mem_nhds (by rwa [hσ0]))
    have huy0 : ContinuousAt uy (σ 0) := huy_cont.continuousAt (hU_open.mem_nhds (by rwa [hσ0]))
    exact (continuousAt_const.mul (hux0.comp hσ_cont.continuousAt)).add
      (continuousAt_const.mul (huy0.comp hσ_cont.continuousAt))
  have hduσ_pos0 : 0 < duσ 0 := by
    dsimp [duσ]; rw [hσ0]; dsimp [v]; nlinarith [hv_pos]
  have hnbhd_σ : {s : ℝ | σ s ∈ U' ∧ 0 < duσ s ∧ X.evalAt (σ s) ≠ (0, 0)} ∈ nhds (0 : ℝ) := by
    have h1 : {s : ℝ | σ s ∈ U'} ∈ nhds (0 : ℝ) :=
      hσ_cont.continuousAt (hU'_open.mem_nhds (by rwa [hσ0]))
    have h2 : {s : ℝ | 0 < duσ s} ∈ nhds (0 : ℝ) :=
      hduσ_cont (Ioi_mem_nhds hduσ_pos0)
    have h3 : {s : ℝ | X.evalAt (σ s) ≠ (0, 0)} ∈ nhds (0 : ℝ) := by
      have hcont_Xσ : Continuous (fun s ↦ X.evalAt (σ s)) := (continuous_evalAt X).comp hσ_cont
      exact hcont_Xσ.continuousAt (isOpen_ne.mem_nhds (by rwa [hσ0]))
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  rw [Metric.mem_nhds_iff] at hnbhd_σ
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hnbhd_σ
  set δ₁ : ℝ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hσ_Icc : ∀ s ∈ Set.Icc (-δ₁) δ₁, σ s ∈ U' ∧ 0 < duσ s ∧ X.evalAt (σ s) ≠ (0, 0) := by
    intro s hs
    apply hδ₀_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hδ₁_def : δ₁ = δ₀ / 2 := rfl
    constructor <;> linarith [hs.1, hs.2, hδ₁_def]
  have huσ_deriv : ∀ s ∈ Set.Icc (-δ₁) δ₁, HasDerivAt (fun r ↦ u (σ r)) (duσ s) s := by
    intro s hs
    have hσ_d : HasDerivAt σ v s := by
      simpa [σ] using ((hasDerivAt_id s).mul_const v.1 |>.const_add p₀.1).prodMk
        ((hasDerivAt_id s).mul_const v.2 |>.const_add p₀.2)
    have hf := (hu_fderiv (σ s) (hσ_Icc s hs).1.1).comp_hasDerivAt s hσ_d
    have hval : ((ux (σ s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        uy (σ s) • ContinuousLinearMap.snd ℝ ℝ ℝ) v) = duσ s := by
      change ux (σ s) * v.1 + uy (σ s) * v.2 = v.1 * ux (σ s) + v.2 * uy (σ s)
      ring
    rw [hval] at hf
    exact hf
  have huσ_strict : StrictMonoOn (fun s ↦ u (σ s)) (Set.Icc (-δ₁) δ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-δ₁) δ₁)
      (fun s hs ↦ (huσ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ∈ Set.Icc (-δ₁) δ₁ := interior_subset hs
    rw [(huσ_deriv s hs').deriv]
    exact (hσ_Icc s hs').2.1
  -- 2. Transverse crossing functional `g(p) = ⟨p - p₀, w⟩` near `t = T`.
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p₀.1) * w.1 + (p.2 - p₀.2) * w.2
  have hg_T : g (γ T) = 0 := by
    have hγT : γ T = p₀ := by simpa using hshift 0
    rw [hγT]; simp [g]
  have hgγ_deriv : HasDerivAt (fun t ↦ g (γ t)) (w.1 ^ 2 + w.2 ^ 2) T := by
    have hγT : γ T = p₀ := by simpa using hshift 0
    have hd1 : HasDerivAt (fun t ↦ ((γ t).1 - p₀.1) * w.1) (w.1 * w.1) T := by
      have h1 := ((hdx T).sub_const p₀.1).mul_const w.1
      rwa [hγT] at h1
    have hd2 : HasDerivAt (fun t ↦ ((γ t).2 - p₀.2) * w.2) (w.2 * w.2) T := by
      have h2 := ((hdy T).sub_const p₀.2).mul_const w.2
      rwa [hγT] at h2
    convert hd1.add hd2 using 1; ring
  -- Choose `δ_T ∈ (0, T / 4)` so `g(γ(T - δ_T)) < 0 < g(γ(T + δ_T))` and `γ` stays close to `p₀`.
  set C_v : ℝ := (|v.1| + |v.2|) / (v.1 ^ 2 + v.2 ^ 2)
  have hCv_pos : 0 < C_v := by
    have hnum : 0 < |v.1| + |v.2| := by
      rcases hgrad0 with h | h
      · linarith [abs_pos.mpr h, abs_nonneg v.2]
      · linarith [abs_pos.mpr h, abs_nonneg v.1]
    exact div_pos hnum hv_pos
  have hlim_g := hgγ_deriv.tendsto_slope_zero
  have hpos_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      0 < h⁻¹ • (g (γ (T + h)) - g (γ T)) :=
    hlim_g (Ioi_mem_nhds hw_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  obtain ⟨δ_g, hδg_pos, hδg_prop⟩ := hpos_ev
  have hcont_γT : ContinuousAt γ T := hcont_γ.continuousAt
  have hγ_near : {t : ℝ | dist (γ t) p₀ < δ₁ / (2 * C_v)} ∈ nhds T := by
    have hγT : γ T = p₀ := by simpa using hshift 0
    have hmem : Metric.ball p₀ (δ₁ / (2 * C_v)) ∈ nhds (γ T) := by
      rw [hγT]
      exact Metric.ball_mem_nhds p₀ (div_pos hδ₁_pos (by positivity))
    exact hcont_γT hmem
  rw [Metric.mem_nhds_iff] at hγ_near
  obtain ⟨δ_c, hδc_pos, hδc_sub⟩ := hγ_near
  set δ_T : ℝ := min (min (T / 4) (δ_g / 2)) (δ_c / 2)
  have hδT_pos : 0 < δ_T := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδT_lt_T4 : δ_T ≤ T / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hg_neg : g (γ (T - δ_T)) < 0 := by
    have h1 := hδg_prop (y := -δ_T) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδT_pos]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith))
      (neg_ne_zero.mpr (ne_of_gt hδT_pos))
    simp only [smul_eq_mul, hg_T, sub_zero, inv_neg] at h1
    rw [show T + -δ_T = T - δ_T by ring] at h1
    have hinv_pos : 0 < δ_T⁻¹ := inv_pos.mpr hδT_pos
    nlinarith
  have hg_pos : 0 < g (γ (T + δ_T)) := by
    have h1 := hδg_prop (y := δ_T) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδT_pos]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith))
      (ne_of_gt hδT_pos)
    simp only [smul_eq_mul, hg_T, sub_zero] at h1
    have hinv_pos : 0 < δ_T⁻¹ := inv_pos.mpr hδT_pos
    nlinarith
  have hγ_close_T : ∀ t ∈ Set.Icc (T - δ_T) (T + δ_T), dist (γ t) p₀ < δ₁ / (2 * C_v) := by
    intro t ht
    apply hδc_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ_T ≤ δ_c / 2 := min_le_right _ _
    constructor <;> linarith [ht.1, ht.2]
  -- 3. Compact tube around `γ '' [0, T + δ_T]` inside `U'`.
  set B : ℝ := T + δ_T
  have hB_pos : 0 < B := by linarith
  have hcomp_γB : IsCompact (γ '' Set.Icc 0 B) := isCompact_Icc.image hcont_γ
  have hsub_γB : γ '' Set.Icc 0 B ⊆ U' := by
    rintro _ ⟨t, _, rfl⟩; exact hγU' ⟨t, rfl⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hcomp_γB.exists_thickening_subset_open hU'_open hsub_γB
  set r : ℝ := min r₀ (δ₁ / (2 * C_v))
  have hr_pos : 0 < r := lt_min hr₀_pos (div_pos hδ₁_pos (by positivity))
  -- 4. Local ODE flow stepping + Gronwall on `[0, B]`.
  obtain ⟨ε, L, hε_pos, hflow⟩ := exists_nearby_ode_solution X hB_pos hr_pos hdx hdy
  -- Choose `s ∈ (0, δ₁)` small enough for `dist (σ s) p₀ < ε` and sign preservation of `g`.
  set C_w : ℝ := |w.1| + |w.2| + 1
  have hCw_pos : 0 < C_w := by positivity
  set m_g : ℝ := min (-g (γ (T - δ_T))) (g (γ (T + δ_T)))
  have hmg_pos : 0 < m_g := lt_min (by linarith) hg_pos
  set η : ℝ := min (min (ε / 2) (r / 2)) (m_g / (2 * C_w * Real.exp ((L : ℝ) * B)))
  have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith))
    (div_pos hmg_pos (by positivity))
  set vnorm : ℝ := max |v.1| |v.2| + 1
  have hvnorm_pos : 0 < vnorm := by positivity
  set s : ℝ := min (δ₁ / 2) (η / vnorm)
  have hs_pos : 0 < s := lt_min (by linarith) (div_pos hη_pos hvnorm_pos)
  have hs_le : s ≤ δ₁ := le_trans (min_le_left _ _) (by linarith)
  have hdist_σs : dist (σ s) p₀ < η := by
    rw [Prod.dist_eq]
    have h1 : dist (σ s).1 p₀.1 = s * |v.1| := by
      simp [σ, abs_of_pos hs_pos]
    have h2 : dist (σ s).2 p₀.2 = s * |v.2| := by
      simp [σ, abs_of_pos hs_pos]
    rw [h1, h2, max_lt_iff]
    have hs_η : s ≤ η / vnorm := min_le_right _ _
    have hlt1 : s * |v.1| < s * vnorm :=
      mul_lt_mul_of_pos_left (by dsimp [vnorm]; linarith [le_max_left |v.1| |v.2|]) hs_pos
    have hlt2 : s * |v.2| < s * vnorm :=
      mul_lt_mul_of_pos_left (by dsimp [vnorm]; linarith [le_max_right |v.1| |v.2|]) hs_pos
    have hle_η : s * vnorm ≤ η := (le_div_iff₀ hvnorm_pos).mp hs_η
    exact ⟨lt_of_lt_of_le hlt1 hle_η, lt_of_lt_of_le hlt2 hle_η⟩
  have hdist_ε : dist (σ s) p₀ < ε :=
    lt_of_lt_of_le hdist_σs (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith)))
  obtain ⟨α, hα0, hα_deriv, hα_exp, hα_r2⟩ := hflow (σ s) hdist_ε
  have hα_in_U' : ∀ t ∈ Set.Icc (0 : ℝ) B, α t ∈ U' := by
    intro t ht
    apply hr₀_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨γ t, ⟨t, ht, rfl⟩, lt_of_le_of_lt (hα_r2 t ht) ?_⟩
    exact lt_of_lt_of_le (by linarith : r / 2 < r) (min_le_left _ _)
  -- 5. Sign change of `g ∘ α` on `[T - δ_T, T + δ_T]` and IVT crossing `T₁`.
  have hg_lip : ∀ p q : ℝ × ℝ, |g p - g q| ≤ C_w * dist p q := by
    intro p q
    have h1 : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have heq : g p - g q = (p.1 - q.1) * w.1 + (p.2 - q.2) * w.2 := by dsimp [g]; ring
    rw [heq]
    calc |(p.1 - q.1) * w.1 + (p.2 - q.2) * w.2|
        ≤ |(p.1 - q.1) * w.1| + |(p.2 - q.2) * w.2| := abs_add_le _ _
      _ = |p.1 - q.1| * |w.1| + |p.2 - q.2| * |w.2| := by rw [abs_mul, abs_mul]
      _ ≤ dist p q * |w.1| + dist p q * |w.2| := by
          gcongr
      _ ≤ (|w.1| + |w.2| + 1) * dist p q := by nlinarith [dist_nonneg (x := p) (y := q)]
  have hdist_g_bound : ∀ t ∈ Set.Icc (0 : ℝ) B, |g (α t) - g (γ t)| < m_g / 2 := by
    intro t ht
    have hexp_le : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * B) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg L))
    have hd_lt : dist (α t) (γ t) < η * Real.exp ((L : ℝ) * B) := by
      calc dist (α t) (γ t) ≤ dist (σ s) p₀ * Real.exp ((L : ℝ) * t) := hα_exp t ht
        _ ≤ dist (σ s) p₀ * Real.exp ((L : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hexp_le dist_nonneg
        _ < η * Real.exp ((L : ℝ) * B) :=
          mul_lt_mul_of_pos_right hdist_σs (Real.exp_pos _)
    have hη_le : η ≤ m_g / (2 * C_w * Real.exp ((L : ℝ) * B)) := min_le_right _ _
    have hprod : C_w * (η * Real.exp ((L : ℝ) * B)) ≤ m_g / 2 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * C_w * Real.exp ((L : ℝ) * B))).mp hη_le
      nlinarith
    calc |g (α t) - g (γ t)| ≤ C_w * dist (α t) (γ t) := hg_lip _ _
      _ < C_w * (η * Real.exp ((L : ℝ) * B)) := mul_lt_mul_of_pos_left hd_lt hCw_pos
      _ ≤ m_g / 2 := hprod
  have hgα_neg : g (α (T - δ_T)) < 0 := by
    have h1 := hdist_g_bound (T - δ_T) ⟨by linarith, by linarith⟩
    rw [abs_lt] at h1
    have h2 : m_g ≤ -g (γ (T - δ_T)) := min_le_left _ _
    linarith [h1.2]
  have hgα_pos : 0 < g (α (T + δ_T)) := by
    have h1 := hdist_g_bound (T + δ_T) ⟨by linarith, le_rfl⟩
    rw [abs_lt] at h1
    have h2 : m_g ≤ g (γ (T + δ_T)) := min_le_right _ _
    linarith [h1.1]
  have hgα_cont : ContinuousOn (fun t ↦ g (α t)) (Set.Icc (T - δ_T) (T + δ_T)) := by
    have hα_cont : ContinuousOn α (Set.Icc (T - δ_T) (T + δ_T)) :=
      fun t ht ↦ (hα_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousWithinAt.mono
        (Set.Icc_subset_Icc (by linarith) le_rfl)
    have hg_cont : Continuous g :=
      ((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)
    exact hg_cont.comp_continuousOn hα_cont
  obtain ⟨T₁, hT₁_Icc, hT₁_g0⟩ :=
    intermediate_value_Icc (by linarith : T - δ_T ≤ T + δ_T) hgα_cont
      ⟨le_of_lt hgα_neg, le_of_lt hgα_pos⟩
  have hT₁_pos : 0 < T₁ := by linarith [hT₁_Icc.1]
  have hT₁_le_B : T₁ ≤ B := hT₁_Icc.2
  -- 6. `g (α T₁) = 0` places `α T₁ = σ r₀` with `|r₀| ≤ δ₁`; constancy of `u` forces `r₀ = s`!
  set r₀_val : ℝ :=
    (((α T₁).1 - p₀.1) * v.1 + ((α T₁).2 - p₀.2) * v.2) / (v.1 ^ 2 + v.2 ^ 2)
  have hαT₁_eq_σ : α T₁ = σ r₀_val := by
    have hcross : ((α T₁).1 - p₀.1) * v.2 - ((α T₁).2 - p₀.2) * v.1 = 0 := by
      have hw1 : (((α T₁).1 - p₀.1) * v.2 - ((α T₁).2 - p₀.2) * v.1) * w.1 = 0 := by
        dsimp [g] at hT₁_g0
        linear_combination v.2 * hT₁_g0 - ((α T₁).2 - p₀.2) * hvw
      have hw2 : (((α T₁).1 - p₀.1) * v.2 - ((α T₁).2 - p₀.2) * v.1) * w.2 = 0 := by
        dsimp [g] at hT₁_g0
        linear_combination -v.1 * hT₁_g0 + ((α T₁).1 - p₀.1) * hvw
      have hdisj : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
        by_contra h; push Not at h; exact hw_ne (Prod.ext h.1 h.2)
      rcases hdisj with hw1' | hw2'
      · exact (mul_eq_zero.mp hw1).resolve_right hw1'
      · exact (mul_eq_zero.mp hw2).resolve_right hw2'
    ext
    · dsimp [σ, r₀_val]
      field_simp [ne_of_gt hv_pos]
      linear_combination v.2 * hcross
    · dsimp [σ, r₀_val]
      field_simp [ne_of_gt hv_pos]
      linear_combination -v.1 * hcross
  have hr₀_abs : |r₀_val| ≤ δ₁ := by
    have hdist_T₁ : dist (α T₁) p₀ < δ₁ / C_v := by
      calc dist (α T₁) p₀ ≤ dist (α T₁) (γ T₁) + dist (γ T₁) p₀ := dist_triangle _ _ _
        _ ≤ r / 2 + dist (γ T₁) p₀ := by linarith [hα_r2 T₁ ⟨le_of_lt hT₁_pos, hT₁_le_B⟩]
        _ < δ₁ / (2 * C_v) + δ₁ / (2 * C_v) := by
          have hr_le : r / 2 < δ₁ / (2 * C_v) := by
            have h1 : r ≤ δ₁ / (2 * C_v) := min_le_right r₀ (δ₁ / (2 * C_v))
            linarith [hr_pos]
          linarith [hγ_close_T T₁ hT₁_Icc]
        _ = δ₁ / C_v := by field_simp [ne_of_gt hCv_pos]; ring
    have h1 : |(α T₁).1 - p₀.1| ≤ dist (α T₁) p₀ := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |(α T₁).2 - p₀.2| ≤ dist (α T₁) p₀ := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    dsimp [r₀_val]
    rw [abs_div, abs_of_pos hv_pos]
    calc |((α T₁).1 - p₀.1) * v.1 + ((α T₁).2 - p₀.2) * v.2| / (v.1 ^ 2 + v.2 ^ 2)
        ≤ (|(α T₁).1 - p₀.1| * |v.1| + |(α T₁).2 - p₀.2| * |v.2|) / (v.1 ^ 2 + v.2 ^ 2) := by
          gcongr
          calc |((α T₁).1 - p₀.1) * v.1 + ((α T₁).2 - p₀.2) * v.2|
              ≤ |((α T₁).1 - p₀.1) * v.1| + |((α T₁).2 - p₀.2) * v.2| := abs_add_le _ _
            _ = |(α T₁).1 - p₀.1| * |v.1| + |(α T₁).2 - p₀.2| * |v.2| := by rw [abs_mul, abs_mul]
      _ ≤ (dist (α T₁) p₀ * |v.1| + dist (α T₁) p₀ * |v.2|) / (v.1 ^ 2 + v.2 ^ 2) := by
          gcongr
      _ = dist (α T₁) p₀ * C_v := by dsimp [C_v]; ring
      _ ≤ (δ₁ / C_v) * C_v := mul_le_mul_of_nonneg_right (le_of_lt hdist_T₁) (le_of_lt hCv_pos)
      _ = δ₁ := div_mul_cancel₀ _ (ne_of_gt hCv_pos)
  have huα_const : u (α T₁) = u (α 0) := by
    have hdu : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
        HasDerivWithinAt (fun τ ↦ u (α τ)) 0 (Set.Icc 0 T₁) t := by
      intro t ht
      have hαU : α t ∈ U := (hα_in_U' t ⟨ht.1, le_trans ht.2 hT₁_le_B⟩).1
      have hd := (hu_fderiv (α t) hαU).comp_hasDerivWithinAt t
        ((hα_deriv t ⟨ht.1, le_trans ht.2 hT₁_le_B⟩).mono (Set.Icc_subset_Icc_right hT₁_le_B))
      have hval : ((ux (α t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          uy (α t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X.evalAt (α t))) = 0 := by
        change ux (α t) * (X.evalAt (α t)).1 + uy (α t) * (X.evalAt (α t)).2 = 0
        linarith [hfirst (α t) hαU]
      rw [hval] at hd
      exact hd
    by_contra hne
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ u (α τ)) (fun _ ↦ 0) hT₁_pos
      (fun t ht ↦ (hdu t ht).continuousWithinAt)
      (fun t ht ↦ (hdu t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have hnum : u (α T₁) - u (α 0) = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hT₁_pos))
    exact hne (sub_eq_zero.mp hnum)
  rw [hαT₁_eq_σ, hα0] at huα_const
  have hr₀_eq_s : r₀_val = s :=
    huσ_strict.injOn (abs_le.mp hr₀_abs) ⟨by linarith, hs_le⟩ huα_const
  have hα_closed : α T₁ = α 0 := by rw [hαT₁_eq_σ, hr₀_eq_s, hα0]
  -- 7. Extract minimal positive period `T_min ∈ (0, T₁]` and extend `α` to a periodic orbit in `W`.
  have hα'_0_ne : X.evalAt (α 0) ≠ (0, 0) := by
    rw [hα0]; exact (hσ_Icc s ⟨by linarith, hs_le⟩).2.2
  have hex_pos_lb : ∃ c > 0, ∀ t ∈ Set.Ioo (0 : ℝ) c, α t ≠ α 0 := by
    have hd0 := hα_deriv 0 ⟨le_rfl, le_of_lt hB_pos⟩
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hd0
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Icc 0 B \ {0}), slope α 0 t ≠ (0, 0) :=
      htend (isOpen_ne.mem_nhds hα'_0_ne)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨c, hc_pos, hc_prop⟩ := hev
    refine ⟨min c B, lt_min hc_pos hB_pos, fun t ht hEq ↦ ?_⟩
    have ht_lt_c : t < c := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_le_B : t ≤ B := le_trans (le_of_lt ht.2) (min_le_right _ _)
    have h1 := hc_prop (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht_lt_c)
      ⟨⟨le_of_lt ht.1, ht_le_B⟩, ne_of_gt ht.1⟩
    exact h1 (by rw [slope_def_module, hEq, sub_self, smul_zero])
  obtain ⟨c_lb, hc_lb_pos, hc_lb_ne⟩ := hex_pos_lb
  let P_ret : Set ℝ := Set.Icc (min c_lb T₁) T₁ ∩ {t | α t = α 0}
  have hP_ne : P_ret.Nonempty := ⟨T₁, ⟨min_le_right _ _, le_rfl⟩, hα_closed⟩
  have hα_cont_T₁ : ContinuousOn α (Set.Icc (min c_lb T₁) T₁) :=
    fun t ht ↦ (hα_deriv t ⟨le_trans (le_min (le_of_lt hc_lb_pos) (le_of_lt hT₁_pos)) ht.1,
      le_trans ht.2 hT₁_le_B⟩).continuousWithinAt.mono
      (Set.Icc_subset_Icc (le_min (le_of_lt hc_lb_pos) (le_of_lt hT₁_pos)) hT₁_le_B)
  have hP_comp : IsCompact P_ret :=
    isCompact_Icc.of_isClosed_subset
      (hα_cont_T₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      Set.inter_subset_left
  obtain ⟨T_min, hTmin_mem, hTmin_le⟩ := hP_comp.exists_isMinOn hP_ne continuousOn_id
  have hTmin_pos : 0 < T_min :=
    lt_of_lt_of_le (lt_min hc_lb_pos hT₁_pos) hTmin_mem.1.1
  have hTmin_le_B : T_min ≤ B := le_trans hTmin_mem.1.2 hT₁_le_B
  have hTmin_min : ∀ t ∈ Set.Ioo (0 : ℝ) T_min, α t ≠ α 0 := by
    intro t ht hEq
    by_cases hlt : t < c_lb
    · exact hc_lb_ne t ⟨ht.1, hlt⟩ hEq
    · push Not at hlt
      have ht_P : t ∈ P_ret := ⟨⟨le_trans (min_le_left _ _) hlt,
        le_trans (le_of_lt ht.2) hTmin_mem.1.2⟩, hEq⟩
      exact not_lt_of_ge (hTmin_le ht_P) ht.2
  obtain ⟨α_per, hαper_orb, hαper_range⟩ := periodic_extension_of_closed_segment X hTmin_pos
    (fun t ht ↦ (hα_deriv t ⟨ht.1, le_trans ht.2 hTmin_le_B⟩).mono
      (Set.Icc_subset_Icc_right hTmin_le_B))
    hTmin_mem.2 hTmin_min
  have hαper_W : Set.range α_per ⊆ W := by
    rw [hαper_range]
    rintro _ ⟨t, ht, rfl⟩
    exact (hα_in_U' t ⟨ht.1, le_trans ht.2 hTmin_le_B⟩).2
  have hrange_eq : Set.range α_per = Set.range γ := hisol T_min α_per hαper_orb hαper_W
  -- `σ s = α 0 ∈ Set.range α_per = Set.range γ` implies `u (σ s) = u (p₀) = u (σ 0)`!
  have hσs_mem : σ s ∈ Set.range γ := by
    rw [← hrange_eq, hαper_range]
    exact ⟨0, ⟨le_rfl, le_of_lt hTmin_pos⟩, hα0⟩
  obtain ⟨t_γ, ht_γ⟩ := hσs_mem
  have hu_γ_const : u (γ t_γ) = u (γ 0) := by
    have hdu_γ : ∀ t : ℝ, HasDerivAt (fun τ ↦ u (γ τ)) 0 t := by
      intro t
      have hd := (hu_fderiv (γ t) (hγU ⟨t, rfl⟩)).comp_hasDerivAt t ((hdx t).prodMk (hdy t))
      have hval : ((ux (γ t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          uy (γ t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X.evalAt (γ t))) = 0 := by
        change ux (γ t) * (X.evalAt (γ t)).1 + uy (γ t) * (X.evalAt (γ t)).2 = 0
        linarith [hfirst (γ t) (hγU ⟨t, rfl⟩)]
      rw [hval] at hd
      exact hd
    exact is_const_of_deriv_eq_zero (fun t ↦ (hdu_γ t).differentiableAt)
      (fun t ↦ (hdu_γ t).deriv) t_γ 0
  rw [ht_γ] at hu_γ_const
  have hu_eq : u (σ s) = u (σ 0) := by rw [hσ0]; exact hu_γ_const
  exact ne_of_gt (huσ_strict ⟨by linarith, by linarith⟩ ⟨by linarith, hs_le⟩ hs_pos) hu_eq


end LogarithmicRigidity
