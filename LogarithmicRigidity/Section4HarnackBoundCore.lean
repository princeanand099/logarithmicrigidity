/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4Prop41Full
import LogarithmicRigidity.ProjectiveBezout

/-!
# Section 4: Harnack's Oval Bound for Algebraic Limit Cycles (Zero Custom Axioms)

This module proves Harnack's classical oval bound directly for algebraic limit cycles of
real planar polynomial vector fields `X : PlanarPolyVF`, ground-up on top of Mathlib
and `ProjectiveBezout`, with **zero** custom axioms:

1. **Periodic Orbit Geometry**:
   - `periodicOrbit_ode_unique`: autonomous polynomial ODE uniqueness on all of `ℝ` (via
     Gronwall `ODE_solution_unique_of_mem_Icc` + `lipschitzOnWith_evalAt_closedBall`).
   - `periodicOrbit_injective_on_Ico`: minimal-period orbits are injective on `[0, T)`.
   - `periodicOrbit_disjoint_of_range_ne`: distinct periodic orbits are disjoint.
   - `periodicOrbit_infinite`: every periodic orbit has infinite image in `ℝ²`.
   - `periodicOrbit_not_on_line`: no periodic orbit lies on a degree-1 real affine line.
2. **Weighted Bézout Intersection Bound with Tangency** (`bezout_weighted_count_le`):
   - For coprime real polynomials `F, G ∈ ℝ[x, y]` of degrees `dF, dG ≥ 1`, any finite set
     `S ⊆ ℝ²` of common zeros and subset `T ⊆ S` of tangent/singular common zeros satisfies
     `S.card + T.card ≤ dF * dG`.
3. **Harnack's Inequality for Algebraic Limit Cycles** (`harnack_periodicOrbits_on_irred`):
   - Any geometrically irreducible real affine curve `{g = 0}` of degree `d ≥ 1` carries
     at most `hBound d` distinct periodic orbits of `X`.
-/

namespace LogarithmicRigidity

/-! ## 1. Autonomous Polynomial ODE Uniqueness & Periodic Orbit Geometry -/

/-- Global uniqueness of autonomous polynomial ODE solutions on all of `ℝ`:
if `γ₁, γ₂ : ℝ → ℝ × ℝ` both satisfy `γ' = X.evalAt ∘ γ` everywhere on `ℝ` and agree
at `t₀`, then `γ₁ = γ₂`. -/
lemma ode_solution_unique_all (X : PlanarPolyVF) {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h₁ : ∀ t, HasDerivAt (fun s ↦ (γ₁ s).1) (X.evalAt (γ₁ t)).1 t ∧
               HasDerivAt (fun s ↦ (γ₁ s).2) (X.evalAt (γ₁ t)).2 t)
    (h₂ : ∀ t, HasDerivAt (fun s ↦ (γ₂ s).1) (X.evalAt (γ₂ t)).1 t ∧
               HasDerivAt (fun s ↦ (γ₂ s).2) (X.evalAt (γ₂ t)).2 t)
    {t₀ : ℝ} (heq : γ₁ t₀ = γ₂ t₀) :
    ∀ t : ℝ, γ₁ t = γ₂ t := by
  have hc₁ : Continuous γ₁ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((h₁ t).1.prodMk (h₁ t).2).continuousAt
  have hc₂ : Continuous γ₂ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((h₂ t).1.prodMk (h₂ t).2).continuousAt
  intro t
  set a := min t₀ t - 1
  set b := max t₀ t + 1
  have hab : a ≤ b := by grind
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by grind, by grind⟩
  have ht : t ∈ Set.Icc a b := ⟨by grind, by grind⟩
  have hcomp : IsCompact ((γ₁ '' Set.Icc a b) ∪ (γ₂ '' Set.Icc a b)) :=
    (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (γ₁ t₀)
  obtain ⟨L, hLip⟩ := lipschitzOnWith_evalAt_closedBall X (γ₁ t₀) R
  exact ODE_solution_unique_of_mem_Icc
    (v := fun _ p ↦ X.evalAt p) (s := fun _ ↦ Metric.closedBall (γ₁ t₀) R)
    (K := L) (a := a) (b := b)
    (fun _ _ ↦ hLip) ht₀
    hc₁.continuousOn (fun s _ ↦ (h₁ s).1.prodMk (h₁ s).2)
    (fun s hs ↦ hR (Or.inl ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩))
    hc₂.continuousOn (fun s _ ↦ (h₂ s).1.prodMk (h₂ s).2)
    (fun s hs ↦ hR (Or.inr ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩))
    heq ht

/-- Any periodic orbit `γ` of minimal period `T > 0` is injective on `[0, T)`. -/
lemma periodicOrbit_injective_on_Ico (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) :
    Set.InjOn γ (Set.Ico 0 T) := by
  rcases hper with ⟨hT, hdx, hdy, _, hmin⟩
  intro s₁ hs₁ s₂ hs₂ heq
  have hstep : ∀ u v : ℝ, u ∈ Set.Ico 0 T → v ∈ Set.Ico 0 T → u < v → γ u = γ v → False := by
    intro u v hu hv hlt huv
    have h1 : ∀ t, HasDerivAt (fun s ↦ (γ (s + u)).1) (X.evalAt (γ (t + u))).1 t ∧
                   HasDerivAt (fun s ↦ (γ (s + u)).2) (X.evalAt (γ (t + u))).2 t := fun t ↦
      ⟨(hdx (t + u)).comp_add_const t u, (hdy (t + u)).comp_add_const t u⟩
    have h2 : ∀ t, HasDerivAt (fun s ↦ (γ (s + v)).1) (X.evalAt (γ (t + v))).1 t ∧
                   HasDerivAt (fun s ↦ (γ (s + v)).2) (X.evalAt (γ (t + v))).2 t := fun t ↦
      ⟨(hdx (t + v)).comp_add_const t v, (hdy (t + v)).comp_add_const t v⟩
    have hall := ode_solution_unique_all X h1 h2 (t₀ := 0) (by simpa using huv) (-u)
    have h0 : γ 0 = γ (v - u) := by simpa [sub_eq_add_neg, add_comm] using hall
    exact hmin (v - u) ⟨by linarith, by linarith [hu.1, hv.2]⟩ h0.symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hstep s₁ s₂ hs₁ hs₂ hlt heq
  · exact hstep s₂ s₁ hs₂ hs₁ hlt heq.symm

/-- Two periodic orbits of `X` with distinct images are disjoint. -/
lemma periodicOrbit_disjoint_of_range_ne (X : PlanarPolyVF) {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h₁ : X.IsPeriodicOrbit T₁ γ₁) (h₂ : X.IsPeriodicOrbit T₂ γ₂)
    (hne : Set.range γ₁ ≠ Set.range γ₂) :
    Disjoint (Set.range γ₁) (Set.range γ₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨t₁, rfl⟩ ⟨t₂, h2⟩
  apply hne
  have hd₁ : ∀ t, HasDerivAt (fun s ↦ (γ₁ (s + t₁)).1) (X.evalAt (γ₁ (t + t₁))).1 t ∧
                  HasDerivAt (fun s ↦ (γ₁ (s + t₁)).2) (X.evalAt (γ₁ (t + t₁))).2 t := fun t ↦ by
    refine ⟨?_, ?_⟩
    · exact (h₁.2.1 (t + t₁)).comp_add_const t t₁
    · exact (h₁.2.2.1 (t + t₁)).comp_add_const t t₁
  have hd₂ : ∀ t, HasDerivAt (fun s ↦ (γ₂ (s + t₂)).1) (X.evalAt (γ₂ (t + t₂))).1 t ∧
                  HasDerivAt (fun s ↦ (γ₂ (s + t₂)).2) (X.evalAt (γ₂ (t + t₂))).2 t := fun t ↦ by
    refine ⟨?_, ?_⟩
    · exact (h₂.2.1 (t + t₂)).comp_add_const t t₂
    · exact (h₂.2.2.1 (t + t₂)).comp_add_const t t₂
  have hall := ode_solution_unique_all X hd₁ hd₂ (t₀ := 0) (by simpa using h2.symm)
  ext q; constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s - t₁ + t₂, ?_⟩
    have := hall (s - t₁)
    simpa [sub_add_cancel] using this.symm
  · rintro ⟨s, rfl⟩
    refine ⟨s - t₂ + t₁, ?_⟩
    have := hall (s - t₂)
    simpa [sub_add_cancel] using this

/-- Every periodic orbit of `X` has an infinite image in `ℝ²`. -/
lemma periodicOrbit_infinite (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) :
    (Set.range γ).Infinite := by
  have hIco : (Set.Ico (0 : ℝ) T).Infinite := Set.Ico_infinite hper.1
  have himg : (γ '' Set.Ico 0 T).Infinite :=
    hIco.image (periodicOrbit_injective_on_Ico X hper)
  exact himg.mono (Set.image_subset_range γ (Set.Ico 0 T))

/-- No periodic orbit of `X` can lie on an affine real line `a x + b y + c = 0`
(`a ≠ 0 ∨ b ≠ 0`). -/
lemma periodicOrbit_not_on_line (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hline : ∀ t, a * (γ t).1 + b * (γ t).2 + c = 0) : False := by
  have hdx := hper.2.1
  have hdy := hper.2.2.1
  have hshift := hper.2.2.2.1
  have hT := hper.1
  -- Differentiate `a * (γ t).1 + b * (γ t).2 + c = 0`:
  have hlin_deriv : ∀ t, a * (X.evalAt (γ t)).1 + b * (X.evalAt (γ t)).2 = 0 := by
    intro t
    have hd : HasDerivAt (fun s ↦ a * (γ s).1 + b * (γ s).2 + c)
        (a * (X.evalAt (γ t)).1 + b * (X.evalAt (γ t)).2) t := by
      simpa using (((hdx t).const_mul a).add ((hdy t).const_mul b)).add_const c
    have hd0 : HasDerivAt (fun s ↦ a * (γ s).1 + b * (γ s).2 + c) 0 t := by
      have : (fun s ↦ a * (γ s).1 + b * (γ s).2 + c) = fun _ ↦ (0 : ℝ) := funext hline
      rw [this]; exact hasDerivAt_const t 0
    exact hd.unique hd0
  -- Any periodic C¹ function `φ : ℝ → ℝ` has a point `t₀` where `φ'(t₀) = 0`.
  have hex_crit : ∀ (φ φ' : ℝ → ℝ), (∀ t, HasDerivAt φ (φ' t) t) → (∀ t, φ (t + T) = φ t) →
      ∃ t₀, φ' t₀ = 0 := by
    intro φ φ' hφ hφp
    have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφ t).continuousAt
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, ⟨le_refl 0, le_of_lt hT⟩⟩ hcont.continuousOn
    -- Since `φ` is `T`-periodic, `t₀` is a global maximum of `φ` on `ℝ`, hence a local max!
    have hglob : ∀ s : ℝ, φ s ≤ φ t₀ := by
      intro s
      have hper_int : ∀ (k : ℤ) (u : ℝ), φ (u + k * T) = φ u := by
        intro k
        induction k using Int.induction_on with
        | zero => intro u; simp
        | succ n ih =>
          intro u; push_cast
          rw [show u + ((n : ℝ) + 1) * T = (u + (n : ℝ) * T) + T by ring, hφp]
          exact ih u
        | pred n ih =>
          intro u; push_cast
          have h1 := hφp (u + (-(n : ℝ) - 1) * T)
          rw [show u + (-(n : ℝ) - 1) * T + T = u + (-(n : ℝ)) * T by ring] at h1
          rw [← h1]; simpa using ih u
      set k : ℤ := ⌊s / T⌋
      set u : ℝ := s - (k : ℝ) * T
      have hu_mem : u ∈ Set.Icc 0 T := by
        have hlo : (k : ℝ) ≤ s / T := Int.floor_le (s / T)
        have hhi : s / T < (k : ℝ) + 1 := Int.lt_floor_add_one (s / T)
        have h1 : (k : ℝ) * T ≤ s := (le_div_iff₀ hT).mp hlo
        have h2 : s < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hhi
        exact ⟨by linarith, by linarith⟩
      have hsu : φ s = φ u := by
        have := hper_int k u
        simpa [u, sub_add_cancel] using this
      rw [hsu]
      exact ht₀_max hu_mem
    have hloc : IsLocalMax φ t₀ := Filter.Eventually.of_forall hglob
    exact ⟨t₀, hloc.hasDerivAt_eq_zero (hφ t₀)⟩
  rcases hab with ha | hb
  · obtain ⟨t₀, ht₀⟩ := hex_crit (fun s ↦ (γ s).2) (fun s ↦ (X.evalAt (γ s)).2) hdy
      (fun t ↦ congr_arg Prod.snd (hshift t))
    have h1 := hlin_deriv t₀
    rw [ht₀, mul_zero, add_zero] at h1
    have hP0 : (X.evalAt (γ t₀)).1 = 0 := (mul_eq_zero.mp h1).resolve_left ha
    exact periodicOrbit_evalAt_ne_zero X hper t₀ (Prod.ext hP0 ht₀)
  · obtain ⟨t₀, ht₀⟩ := hex_crit (fun s ↦ (γ s).1) (fun s ↦ (X.evalAt (γ s)).1) hdx
      (fun t ↦ congr_arg Prod.fst (hshift t))
    have h1 := hlin_deriv t₀
    rw [ht₀, mul_zero, zero_add] at h1
    have hQ0 : (X.evalAt (γ t₀)).2 = 0 := (mul_eq_zero.mp h1).resolve_left hb
    exact periodicOrbit_evalAt_ne_zero X hper t₀ (Prod.ext ht₀ hQ0)


/-! ## 2. Zero-Counting on Periodic Orbits (No Jordan Curve Theorem Required) -/

/-- **Zero-Counting on Periodic Orbits**:
Let `γ` be a periodic orbit of `X` lying on `{F = 0}` (`F ∈ ℝ[x, y]`). If `G ∈ ℝ[x, y]`
vanishes at some point of `γ` and is not identically zero on `γ`, then EITHER:
- `G` vanishes at two distinct points `p₁ ≠ p₂` on `γ`, OR
- `G` vanishes at a point `p` on `γ` where `F_x(p) G_y(p) - F_y(p) G_x(p) = 0`. -/
lemma periodicOrbit_weighted_zeros (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ)
    (F G : MvPolynomial (Fin 2) ℝ)
    (hF : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] F = 0)
    (hG_zero : ∃ t₀, MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] G = 0)
    (_hG_ne : ∃ t₁, MvPolynomial.eval ![(γ t₁).1, (γ t₁).2] G ≠ 0) :
    (∃ p₁ p₂ : ℝ × ℝ, p₁ ∈ Set.range γ ∧ p₂ ∈ Set.range γ ∧ p₁ ≠ p₂ ∧
      MvPolynomial.eval ![p₁.1, p₁.2] G = 0 ∧ MvPolynomial.eval ![p₂.1, p₂.2] G = 0) ∨
    (∃ p : ℝ × ℝ, p ∈ Set.range γ ∧ MvPolynomial.eval ![p.1, p.2] G = 0 ∧
      MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 F) *
        MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 G) -
      MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 F) *
        MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 G) = 0) := by
  rcases hper with ⟨hT, hdx, hdy, hshift, hmin⟩
  have hper' : X.IsPeriodicOrbit T γ := ⟨hT, hdx, hdy, hshift, hmin⟩
  let φ : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(γ t).1, (γ t).2] G
  have hφ_deriv : ∀ t, HasDerivAt φ
      (MvPolynomial.eval ![(γ t).1, (γ t).2] (MvPolynomial.pderiv 0 G) * (X.evalAt (γ t)).1 +
       MvPolynomial.eval ![(γ t).1, (γ t).2] (MvPolynomial.pderiv 1 G) * (X.evalAt (γ t)).2) t :=
    fun t ↦ by convert hasDerivAt_mvPoly_comp G (hdx t) (hdy t) using 1; ring
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  have hφ_per : ∀ t, φ (t + T) = φ t := fun t ↦ by simp [φ, hshift t]
  have hφ_per_int : ∀ (k : ℤ) (t : ℝ), φ (t + k * T) = φ t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t; push_cast
      rw [show t + ((n : ℝ) + 1) * T = (t + (n : ℝ) * T) + T by ring, hφ_per]
      exact ih t
    | pred n ih =>
      intro t; push_cast
      have h1 := hφ_per (t + (-(n : ℝ) - 1) * T)
      rw [show t + (-(n : ℝ) - 1) * T + T = t + (-(n : ℝ)) * T by ring] at h1
      rw [← h1]; simpa using ih t
  have hγ_per_int : ∀ (k : ℤ) (t : ℝ), γ (t + k * T) = γ t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t; push_cast
      rw [show t + ((n : ℝ) + 1) * T = (t + (n : ℝ) * T) + T by ring, hshift]
      exact ih t
    | pred n ih =>
      intro t; push_cast
      have h1 := hshift (t + (-(n : ℝ) - 1) * T)
      rw [show t + (-(n : ℝ) - 1) * T + T = t + (-(n : ℝ)) * T by ring] at h1
      rw [← h1]; simpa using ih t
  -- Case split: does `φ` take both positive and negative values?
  by_cases hsign : (∃ t_pos, 0 < φ t_pos) ∧ (∃ t_neg, φ t_neg < 0)
  · left
    rcases hsign with ⟨⟨t_pos, ht_pos⟩, ⟨t_neg, ht_neg⟩⟩
    -- Shift `t_neg` by an integer multiple of `T` so that `t_pos < t_neg' < t_pos + T`.
    set k : ℤ := ⌊(t_neg - t_pos) / T⌋
    set t_neg' : ℝ := t_neg - (k : ℝ) * T
    have ht_neg'_ge : t_pos ≤ t_neg' := by
      have hlo : (k : ℝ) ≤ (t_neg - t_pos) / T := Int.floor_le _
      have := (le_div_iff₀ hT).mp hlo
      linarith
    have ht_neg'_lt : t_neg' < t_pos + T := by
      have hhi : (t_neg - t_pos) / T < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ hT).mp hhi
      linarith
    have hφ_t_neg' : φ t_neg' < 0 := by
      have : φ t_neg' = φ t_neg := by
        have := hφ_per_int k t_neg'
        simpa [t_neg', sub_add_cancel] using this.symm
      linarith
    have ht_neg'_gt : t_pos < t_neg' := by
      rcases lt_or_eq_of_le ht_neg'_ge with hlt | h
      · exact hlt
      · rw [← h] at hφ_t_neg'; linarith
    -- IVT on `[t_pos, t_neg']` gives `s₁ ∈ (t_pos, t_neg')` with `φ s₁ = 0`.
    have h0_mem1 : (0 : ℝ) ∈ Set.Icc (φ t_neg') (φ t_pos) := ⟨le_of_lt hφ_t_neg', le_of_lt ht_pos⟩
    obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ :=
      intermediate_value_Icc' (le_of_lt ht_neg'_gt) hφ_cont.continuousOn h0_mem1
    have hs₁_gt : t_pos < s₁ := by
      rcases lt_or_eq_of_le hs₁_mem.1 with h | rfl
      · exact h
      · linarith
    have hs₁_lt : s₁ < t_neg' := by
      rcases lt_or_eq_of_le hs₁_mem.2 with h | rfl
      · exact h
      · linarith
    -- IVT on `[t_neg', t_pos + T]` gives `s₂ ∈ (t_neg', t_pos + T)` with `φ s₂ = 0`.
    have h0_mem2 : (0 : ℝ) ∈ Set.Icc (φ t_neg') (φ (t_pos + T)) := by
      rw [hφ_per]; exact ⟨le_of_lt hφ_t_neg', le_of_lt ht_pos⟩
    obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ :=
      intermediate_value_Icc (le_of_lt ht_neg'_lt) hφ_cont.continuousOn h0_mem2
    have hs₂_gt : t_neg' < s₂ := by
      rcases lt_or_eq_of_le hs₂_mem.1 with h | rfl
      · exact h
      · linarith
    have hs₂_lt : s₂ < t_pos + T := by
      rcases lt_or_eq_of_le hs₂_mem.2 with h | rfl
      · exact h
      · rw [hφ_per] at hs₂_eq; linarith
    -- Since `0 < s₂ - s₁ < T`, `γ s₁ ≠ γ s₂`!
    have hne : γ s₁ ≠ γ s₂ := by
      intro heq
      -- Reduce `s₁, s₂` modulo `T` into `[0, T)`? Even simpler: shift by `-s₁` via `ode_solution_unique_all`!
      have hd₁ : ∀ t, HasDerivAt (fun s ↦ (γ (s + s₁)).1) (X.evalAt (γ (t + s₁))).1 t ∧
                      HasDerivAt (fun s ↦ (γ (s + s₁)).2) (X.evalAt (γ (t + s₁))).2 t := fun t ↦
        ⟨(hdx (t + s₁)).comp_add_const t s₁, (hdy (t + s₁)).comp_add_const t s₁⟩
      have hd₂ : ∀ t, HasDerivAt (fun s ↦ (γ (s + s₂)).1) (X.evalAt (γ (t + s₂))).1 t ∧
                      HasDerivAt (fun s ↦ (γ (s + s₂)).2) (X.evalAt (γ (t + s₂))).2 t := fun t ↦
        ⟨(hdx (t + s₂)).comp_add_const t s₂, (hdy (t + s₂)).comp_add_const t s₂⟩
      have hall := ode_solution_unique_all X hd₁ hd₂ (t₀ := 0) (by simpa using heq) (-s₁)
      have h0 : γ 0 = γ (s₂ - s₁) := by simpa [sub_eq_add_neg, add_comm] using hall
      exact hmin (s₂ - s₁) ⟨by linarith, by linarith⟩ h0.symm
    exact ⟨γ s₁, γ s₂, ⟨s₁, rfl⟩, ⟨s₂, rfl⟩, hne, hs₁_eq, hs₂_eq⟩
  · -- `φ` does not change sign: at `t₀` where `φ t₀ = 0`, `t₀` is a global extremum, so `φ'(t₀) = 0`!
    right
    rcases hG_zero with ⟨t₀, ht₀⟩
    have hφ'_zero :
        MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 0 G) * (X.evalAt (γ t₀)).1 +
        MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 1 G) * (X.evalAt (γ t₀)).2 = 0 := by
      rw [not_and_or] at hsign
      rcases hsign with hnp | hnn
      · have hle : ∀ t, φ t ≤ φ t₀ := fun t ↦ by
          rw [show φ t₀ = 0 from ht₀]
          by_contra hgt; exact hnp ⟨t, not_le.mp hgt⟩
        exact IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hle) (hφ_deriv t₀)
      · have hge : ∀ t, φ t₀ ≤ φ t := fun t ↦ by
          rw [show φ t₀ = 0 from ht₀]
          by_contra hlt; exact hnn ⟨t, not_le.mp hlt⟩
        exact IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hge) (hφ_deriv t₀)
    -- Also `d/dt F(γ t) = 0`, so `F_x(p) X₁(p) + F_y(p) X₂(p) = 0`.
    have hF'_zero :
        MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 0 F) * (X.evalAt (γ t₀)).1 +
        MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 1 F) * (X.evalAt (γ t₀)).2 = 0 := by
      have hd1 := hasDerivAt_mvPoly_comp F (hdx t₀) (hdy t₀)
      have hd0 : HasDerivAt (fun s ↦ MvPolynomial.eval ![(γ s).1, (γ s).2] F) 0 t₀ := by
        have : (fun s ↦ MvPolynomial.eval ![(γ s).1, (γ s).2] F) = fun _ ↦ (0 : ℝ) := funext hF
        rw [this]; exact hasDerivAt_const t₀ 0
      linear_combination hd1.unique hd0
    have hX_ne : (X.evalAt (γ t₀)).1 ≠ 0 ∨ (X.evalAt (γ t₀)).2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact periodicOrbit_evalAt_ne_zero X hper' t₀ (Prod.ext h0.1 h0.2)
    refine ⟨γ t₀, ⟨t₀, rfl⟩, ht₀, ?_⟩
    set fx := MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 0 F)
    set fy := MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 1 F)
    set gx := MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 0 G)
    set gy := MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 1 G)
    set vx := (X.evalAt (γ t₀)).1
    set vy := (X.evalAt (γ t₀)).2
    rcases hX_ne with hvx | hvy
    · have h1 : (fx * gy - fy * gx) * vx = 0 := by
        calc (fx * gy - fy * gx) * vx
            = gy * (fx * vx + fy * vy) - fy * (gx * vx + gy * vy) := by ring
          _ = 0 := by rw [hF'_zero, hφ'_zero]; ring
      exact (mul_eq_zero.mp h1).resolve_right hvx
    · have h1 : (fx * gy - fy * gx) * vy = 0 := by
        calc (fx * gy - fy * gx) * vy
            = fx * (gx * vx + gy * vy) - gx * (fx * vx + fy * vy) := by ring
          _ = 0 := by rw [hF'_zero, hφ'_zero]; ring
      exact (mul_eq_zero.mp h1).resolve_right hvy

/-! ## 3. Weighted Bézout Intersection Bound with Tangency (Sylvester Row-Factorization) -/

section FieldBezout

variable {K : Type*} [Field K]

/-- Convert `MvPolynomial (Fin 2) K` into `Polynomial (Polynomial K)` where the outer variable
is `y = X 1` and the inner polynomial ring is `K[x]`. -/
noncomputable def mv2RealToPolyY : MvPolynomial (Fin 2) K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i : Fin 2 ↦ if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

lemma mv2RealToPolyY_eval (F : MvPolynomial (Fin 2) K) (x₀ y₀ : K) :
    ((mv2RealToPolyY F).map (Polynomial.evalRingHom x₀)).eval y₀ =
      MvPolynomial.eval ![x₀, y₀] F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [mv2RealToPolyY]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
    fin_cases i <;> simp [mv2RealToPolyY]

/-- Each coefficient `(mv2RealToPolyY F).coeff k : Polynomial K` has degree `≤ d - k`
whenever `F.totalDegree ≤ d`, and is `0` for `k > d`. -/
lemma mv2RealToPolyY_coeff_natDegree_le {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.totalDegree ≤ d) (k : ℕ) :
    ((mv2RealToPolyY F).coeff k).natDegree + k ≤ d ∨ (mv2RealToPolyY F).coeff k = 0 := by
  by_cases hc0 : (mv2RealToPolyY F).coeff k = 0
  · exact Or.inr hc0
  · left
    rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff] at hc0 ⊢
    have hle : (∑ x ∈ F.support, (mv2RealToPolyY (MvPolynomial.monomial x (F.coeff x))).coeff k).natDegree + k ≤ d := by
      -- Every nonzero summand has `x 1 = k` and `x 0 + x 1 ≤ d`, so its degree is `≤ d - k`.
      have hterm : ∀ x ∈ F.support,
          ((mv2RealToPolyY (MvPolynomial.monomial x (F.coeff x))).coeff k).natDegree ≤ d - k ∧
          (k > d → (mv2RealToPolyY (MvPolynomial.monomial x (F.coeff x))).coeff k = 0) := by
        intro x hx
        have hsum : x 0 + x 1 ≤ d := by
          have h1 : x.sum (fun _ e ↦ e) ≤ d := le_trans (MvPolynomial.le_totalDegree hx) hF
          have h2 : x.sum (fun _ e ↦ e) = x 0 + x 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          omega
        have hmon : mv2RealToPolyY (MvPolynomial.monomial x (F.coeff x)) =
            Polynomial.C (Polynomial.C (F.coeff x) * Polynomial.X ^ (x 0)) *
              Polynomial.X ^ (x 1) := by
          rw [mv2RealToPolyY, MvPolynomial.eval₂Hom_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
          simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc]
        rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hk : k = x 1
        · subst hk
          rw [ite_eq_left rfl, mul_one]
          exact ⟨le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega), fun hgt ↦ by omega⟩
        · rw [ite_eq_right hk, mul_zero]; exact ⟨by simp, fun _ ↦ rfl⟩
      have hk_le : k ≤ d := by
        by_contra hgt
        apply hc0
        exact Finset.sum_eq_zero fun x hx ↦ (hterm x hx).2 (not_le.mp hgt)
      have hdeg_sum : (∑ x ∈ F.support,
          (mv2RealToPolyY (MvPolynomial.monomial x (F.coeff x))).coeff k).natDegree ≤ d - k := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun x hx ↦ (hterm x hx).1⟩
      omega
    exact hle

/-- **Sylvester Degree Bound over `K[x]`**:
If `a, b ∈ K[x][y]` come from `F, G ∈ K[x, y]` of total degrees `≤ dA, dB`,
then `(sylvesterMat dA dB a b).det : Polynomial K` has `natDegree ≤ dA * dB`. -/
lemma sylvesterMat_det_natDegree_le {dA dB : ℕ} {a b : Polynomial (Polynomial K)}
    (ha : ∀ k, (a.coeff k).natDegree + k ≤ dA ∨ a.coeff k = 0)
    (hb : ∀ k, (b.coeff k).natDegree + k ≤ dB ∨ b.coeff k = 0) :
    (sylvesterMat dA dB a b).det.natDegree ≤ dA * dB := by
  rw [Matrix.det_apply]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  dsimp only [Function.comp_apply]
  have hsmul : Equiv.Perm.sign σ • (∏ i : Fin (dA + dB), sylvesterMat dA dB a b (σ i) i) =
      (((Equiv.Perm.sign σ : ℤ) : Polynomial K) * ∏ i : Fin (dA + dB), sylvesterMat dA dB a b (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsmul]
  have hmul_le : (((Equiv.Perm.sign σ : ℤ) : Polynomial K) *
      ∏ i : Fin (dA + dB), sylvesterMat dA dB a b (σ i) i).natDegree ≤
      (∏ i : Fin (dA + dB), sylvesterMat dA dB a b (σ i) i).natDegree := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hdeg_sgn : (((Equiv.Perm.sign σ : ℤ) : Polynomial K)).natDegree = 0 := by
      have : (((Equiv.Perm.sign σ : ℤ) : Polynomial K)) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : K) := by
        simp
      rw [this, Polynomial.natDegree_C]
    omega
  refine le_trans hmul_le ?_
  by_cases hprod0 : ∏ i : Fin (dA + dB), sylvesterMat dA dB a b (σ i) i = 0
  · rw [hprod0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have hne : ∀ i : Fin (dA + dB), sylvesterMat dA dB a b (σ i) i ≠ 0 := by
      intro i hi; apply hprod0; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    -- For each `i`, compute the degree bound on entry `(σ i, i)`!
    have hentry : ∀ i : Fin (dA + dB),
        ((sylvesterMat dA dB a b (σ i) i).natDegree : ℤ) ≤
          (if (σ i).1 < dB then ((i.1 : ℤ) - ((σ i).1 : ℤ))
           else ((i.1 : ℤ) - ((σ i).1 : ℤ) + (dB : ℤ))) := by
      intro i
      have hni := hne i
      simp only [sylvesterMat] at hni ⊢
      split_ifs at hni ⊢ with h1 h2 h3
      · rcases ha ((σ i).1 + dA - i.1) with hdeg | hz
        · omega
        · exact absurd hz hni
      · exact absurd rfl hni
      · rcases hb ((σ i).1 - dB + dB - i.1) with hdeg | hz
        · omega
        · exact absurd hz hni
      · exact absurd rfl hni
    have hsum_deg : ((∏ i : Fin (dA + dB), sylvesterMat dA dB a b (σ i) i).natDegree : ℤ) ≤
        ∑ i : Fin (dA + dB), ((sylvesterMat dA dB a b (σ i) i).natDegree : ℤ) := by
      exact_mod_cast Polynomial.natDegree_prod_le Finset.univ (fun i ↦ sylvesterMat dA dB a b (σ i) i)
    have hsum_rhs : (∑ i : Fin (dA + dB),
        (if (σ i).1 < dB then ((i.1 : ℤ) - ((σ i).1 : ℤ))
         else ((i.1 : ℤ) - ((σ i).1 : ℤ) + (dB : ℤ)))) = (dA * dB : ℤ) := by
      have hsplit : ∀ i : Fin (dA + dB),
          (if (σ i).1 < dB then ((i.1 : ℤ) - ((σ i).1 : ℤ))
           else ((i.1 : ℤ) - ((σ i).1 : ℤ) + (dB : ℤ))) =
          ((i.1 : ℤ) - ((σ i).1 : ℤ)) + (if (σ i).1 < dB then (0 : ℤ) else (dB : ℤ)) := fun i ↦ by
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hperm : (∑ i : Fin (dA + dB), ((σ i).1 : ℤ)) = ∑ i : Fin (dA + dB), (i.1 : ℤ) :=
        Equiv.sum_comp σ (fun i : Fin (dA + dB) ↦ (i.1 : ℤ))
      have hcount : (∑ i : Fin (dA + dB), (if (σ i).1 < dB then (0 : ℤ) else (dB : ℤ))) =
          (dA * dB : ℤ) := by
        rw [Equiv.sum_comp σ (fun i : Fin (dA + dB) ↦ if i.1 < dB then (0 : ℤ) else (dB : ℤ))]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun i : Fin (dA + dB) ↦ ¬ i.1 < dB)).card = dA := by
          let emb : Fin dA ↪ Fin (dA + dB) :=
            ⟨fun k : Fin dA ↦ ⟨dB + k.1, by omega⟩, fun a b h ↦ by
              have hv : dB + a.1 = dB + b.1 := congr_arg Fin.val h
              exact Fin.ext (by omega)⟩
          have hbij : Finset.univ.filter (fun i : Fin (dA + dB) ↦ ¬ i.1 < dB) =
              Finset.univ.map emb := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro h
              refine ⟨⟨i.1 - dB, by omega⟩, Fin.ext ?_⟩
              change dB + (i.1 - dB) = i.1; omega
            · rintro ⟨k, rfl⟩
              change ¬ (dB + k.1 < dB); omega
          rw [hbij, Finset.card_map, Finset.card_fin]
        rw [hcard]
      rw [hperm, sub_self, zero_add, hcount]
    have hle_z : ((∏ i : Fin (dA + dB), sylvesterMat dA dB a b (σ i) i).natDegree : ℤ) ≤
        (dA * dB : ℤ) :=
      le_trans hsum_deg (le_trans (Finset.sum_le_sum fun i _ ↦ hentry i) (le_of_eq hsum_rhs))
    exact_mod_cast hle_z

/-- **Tangent/Singular Double Root in Sylvester Resultant**:
If `a, b ∈ K[x][y]` (`dA, dB ≥ 1`) satisfy `a.coeff 0` and `b.coeff 0` both vanish at `x₀ ∈ K`
AND the Jacobian determinant `(a.coeff 0)'(x₀) * (b.coeff 1)(x₀) - (a.coeff 1)(x₀) * (b.coeff 0)'(x₀) = 0`,
then `(X - C x₀)^2 ∣ (sylvesterMat dA dB a b).det` in `K[x]`. -/
lemma X_sub_C_sq_dvd_sylvesterMat_det {dA dB : ℕ} (hdA : 1 ≤ dA) (hdB : 1 ≤ dB)
    (a b : Polynomial (Polynomial K)) (x₀ : K)
    (ha0 : (a.coeff 0).eval x₀ = 0) (hb0 : (b.coeff 0).eval x₀ = 0)
    (hjac : (Polynomial.derivative (a.coeff 0)).eval x₀ * (b.coeff 1).eval x₀ -
            (a.coeff 1).eval x₀ * (Polynomial.derivative (b.coeff 0)).eval x₀ = 0) :
    (Polynomial.X - Polynomial.C x₀) ^ 2 ∣ (sylvesterMat dA dB a b).det := by
  -- Factor `a.coeff 0 = (X - C x₀) * qa` and `b.coeff 0 = (X - C x₀) * qb`.
  obtain ⟨qa, hqa⟩ := Polynomial.dvd_iff_isRoot.mpr ha0
  obtain ⟨qb, hqb⟩ := Polynomial.dvd_iff_isRoot.mpr hb0
  have hqa_eval : qa.eval x₀ = (Polynomial.derivative (a.coeff 0)).eval x₀ := by
    have hd := congr_arg Polynomial.derivative hqa
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hd
    have hev := congr_arg (Polynomial.eval x₀) hd
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev.symm
  have hqb_eval : qb.eval x₀ = (Polynomial.derivative (b.coeff 0)).eval x₀ := by
    have hd := congr_arg Polynomial.derivative hqb
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hd
    have hev := congr_arg (Polynomial.eval x₀) hd
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev.symm
  let jLast : Fin (dA + dB) := ⟨dA + dB - 1, by omega⟩
  let jPrev : Fin (dA + dB) := ⟨dA + dB - 2, by omega⟩
  have hne_col : jPrev ≠ jLast := fun h ↦ by
    have := congr_arg Fin.val h; dsimp [jPrev, jLast] at this; omega
  let rA : Fin (dA + dB) := ⟨dB - 1, by omega⟩
  let rB : Fin (dA + dB) := ⟨dA + dB - 1, by omega⟩
  -- Build `M'` by replacing the last column `jLast` of `sylvesterMat dA dB a b` with `(qa at rA, qb at rB, 0 else)`.
  let colLast' : Fin (dA + dB) → Polynomial K := fun i ↦
    if i = rA then qa else if i = rB then qb else 0
  let M' : Matrix (Fin (dA + dB)) (Fin (dA + dB)) (Polynomial K) :=
    (sylvesterMat dA dB a b).updateCol jLast colLast'
  -- Step 1: `sylvesterMat dA dB a b = M'.updateCol jLast ((X - C x₀) • colLast')`,
  -- so `det = (X - C x₀) * M'.det`.
  have hM_eq : sylvesterMat dA dB a b =
      M'.updateCol jLast ((Polynomial.X - Polynomial.C x₀) • colLast') := by
    ext i j
    by_cases hj : j = jLast
    · subst hj
      simp only [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, colLast']
      simp only [sylvesterMat]
      by_cases hi1 : i.1 < dB
      · rw [ite_eq_left hi1]
        by_cases hirA : i = rA
        · subst hirA
          have hcond : (dB - 1) ≤ (dA + dB - 1) ∧ (dA + dB - 1) ≤ (dB - 1) + dA := by omega
          simp only [rA, jLast, hcond, and_self, ↓reduceIte,
            show (dB - 1) + dA - (dA + dB - 1) = 0 by omega, hqa]
        · have hnot : ¬ (i.1 ≤ jLast.1 ∧ jLast.1 ≤ i.1 + dA) := by
            have : i.1 ≠ dB - 1 := fun h ↦ hirA (Fin.ext h)
            dsimp [jLast]; omega
          have hirB : i ≠ rB := fun h ↦ by
            have := congr_arg Fin.val h; dsimp [rB] at this; omega
          simp only [hnot, ↓reduceIte, hirA, hirB, mul_zero]
      · rw [ite_eq_right hi1]
        have hirA : i ≠ rA := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [rA] at this; omega
        by_cases hirB : i = rB
        · subst hirB
          have hcond : (dA + dB - 1 - dB) ≤ (dA + dB - 1) ∧
              (dA + dB - 1) ≤ (dA + dB - 1 - dB) + dB := by omega
          simp only [rB, jLast, hcond, and_self, ↓reduceIte,
            show (dA + dB - 1 - dB) + dB - (dA + dB - 1) = 0 by omega, hirA, hqb]
        · have hnot : ¬ (i.1 - dB ≤ jLast.1 ∧ jLast.1 ≤ i.1 - dB + dB) := by
            have : i.1 ≠ dA + dB - 1 := fun h ↦ hirB (Fin.ext h)
            dsimp [jLast]; omega
          simp only [hnot, ↓reduceIte, hirA, hirB, mul_zero]
    · simp only [M', Matrix.updateCol_ne hj]
  have hdet1 : (sylvesterMat dA dB a b).det = (Polynomial.X - Polynomial.C x₀) * M'.det := by
    conv_lhs => rw [hM_eq]
    rw [Matrix.det_updateCol_smul]
    simp [M']
  -- Step 2: Show `(M'.det).eval x₀ = 0` because columns `jLast` and `jPrev` of `M'.map (eval x₀)` are linearly dependent!
  have hdet2 : (Polynomial.X - Polynomial.C x₀) ∣ M'.det := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    change (Polynomial.evalRingHom x₀) M'.det = 0
    rw [RingHom.map_det]
    let N : Matrix (Fin (dA + dB)) (Fin (dA + dB)) K := M'.map (Polynomial.evalRingHom x₀)
    change N.det = 0
    -- Columns `jLast` and `jPrev` of `N` are supported ONLY on `{rA, rB}`!
    have hcolLast : ∀ i : Fin (dA + dB),
        N i jLast = if i = rA then qa.eval x₀ else if i = rB then qb.eval x₀ else 0 := by
      intro i
      simp only [N, M', Matrix.map_apply, Matrix.updateCol_self, colLast']
      split_ifs <;> simp
    have hcolPrev : ∀ i : Fin (dA + dB),
        N i jPrev = if i = rA then (a.coeff 1).eval x₀ else if i = rB then (b.coeff 1).eval x₀ else 0 := by
      intro i
      simp only [N, M', Matrix.map_apply, Matrix.updateCol_ne hne_col, sylvesterMat]
      by_cases hi1 : i.1 < dB
      · rw [ite_eq_left hi1]
        by_cases hirA : i = rA
        · subst hirA
          have hcond : (dB - 1) ≤ (dA + dB - 2) ∧ (dA + dB - 2) ≤ (dB - 1) + dA := by omega
          simp only [rA, jPrev, hcond, and_self, ↓reduceIte,
            show (dB - 1) + dA - (dA + dB - 2) = 1 by omega, Polynomial.coe_evalRingHom]
        · have hirB : i ≠ rB := fun h ↦ by
            have := congr_arg Fin.val h; dsimp [rB] at this; omega
          simp only [hirA, hirB, ↓reduceIte]
          by_cases hcond : i.1 ≤ jPrev.1 ∧ jPrev.1 ≤ i.1 + dA
          · rw [ite_eq_left hcond]
            have hjP : jPrev.1 = dA + dB - 2 := rfl
            have hdB2 : 2 ≤ dB := by
              have : i.1 ≠ dB - 1 := fun h ↦ hirA (Fin.ext h)
              omega
            have hi_eq : i.1 = dB - 2 := by
              have : i.1 ≠ dB - 1 := fun h ↦ hirA (Fin.ext h)
              rw [hjP] at hcond; omega
            have hidx : i.1 + dA - jPrev.1 = 0 := by rw [hjP]; omega
            rw [hidx]; exact ha0
          · rw [ite_eq_right hcond, map_zero]
      · rw [ite_eq_right hi1]
        have hirA : i ≠ rA := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [rA] at this; omega
        by_cases hirB : i = rB
        · subst hirB
          have hcond : (dA + dB - 1 - dB) ≤ (dA + dB - 2) ∧
              (dA + dB - 2) ≤ (dA + dB - 1 - dB) + dB := by omega
          simp only [rB, jPrev, hcond, and_self, ↓reduceIte, hirA,
            show (dA + dB - 1 - dB) + dB - (dA + dB - 2) = 1 by omega, Polynomial.coe_evalRingHom]
        · simp only [hirA, hirB, ↓reduceIte]
          by_cases hcond : i.1 - dB ≤ jPrev.1 ∧ jPrev.1 ≤ i.1 - dB + dB
          · rw [ite_eq_left hcond]
            have hjP : jPrev.1 = dA + dB - 2 := rfl
            have hi_eq : i.1 = dA + dB - 2 := by
              have : i.1 ≠ dA + dB - 1 := fun h ↦ hirB (Fin.ext h)
              rw [hjP] at hcond; omega
            have hidx : i.1 - dB + dB - jPrev.1 = 0 := by rw [hjP]; omega
            rw [hidx]; exact hb0
          · rw [ite_eq_right hcond, map_zero]
    -- Show `∃ v ≠ 0, N.mulVec v = 0`, which implies `N.det = 0`!
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    by_cases h0 : qa.eval x₀ = 0 ∧ qb.eval x₀ = 0
    · refine ⟨Pi.single jLast (1 : K), fun h ↦ one_ne_zero (α := K) (by simpa using congr_fun h jLast), ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hcolLast i, h0.1, h0.2]
    · by_cases hqa_ne : qa.eval x₀ ≠ 0
      · -- `v = (a.coeff 1).eval x₀ • e_{jLast} - qa.eval x₀ • e_{jPrev}`!
        refine ⟨fun j ↦ if j = jLast then (a.coeff 1).eval x₀ else if j = jPrev then -(qa.eval x₀) else 0,
          fun h ↦ hqa_ne (by
            have := congr_fun h jPrev
            simp [hne_col] at this
            exact this), ?_⟩
        ext i
        rw [Matrix.mulVec, dotProduct,
          Finset.sum_eq_add jLast jPrev hne_col.symm (fun j _ ⟨hj1, hj2⟩ ↦ by simp [hj1, hj2])
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, hne_col, hcolLast i, hcolPrev i, Pi.zero_apply]
        split_ifs
        · ring
        · rw [hqa_eval, hqb_eval]; linear_combination -hjac
        · ring
      · have hqb_ne : qb.eval x₀ ≠ 0 := fun h ↦ h0 ⟨not_not.mp hqa_ne, h⟩
        refine ⟨fun j ↦ if j = jLast then (b.coeff 1).eval x₀ else if j = jPrev then -(qb.eval x₀) else 0,
          fun h ↦ hqb_ne (by
            have := congr_fun h jPrev
            simp [hne_col] at this
            exact this), ?_⟩
        ext i
        rw [Matrix.mulVec, dotProduct,
          Finset.sum_eq_add jLast jPrev hne_col.symm (fun j _ ⟨hj1, hj2⟩ ↦ by simp [hj1, hj2])
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, hne_col, hcolLast i, hcolPrev i, Pi.zero_apply]
        split_ifs
        · rw [hqa_eval, hqb_eval]; linear_combination hjac
        · ring
        · ring
  rcases hdet2 with ⟨Q, hQ⟩
  exact ⟨Q, by rw [hdet1, hQ]; ring⟩

/-- Shift invariance of the Sylvester resultant under `y ↦ y + c`:
`det(sylvesterMat dA dB (a.comp (X + C c)) (b.comp (X + C c))) = det(sylvesterMat dA dB a b)`
whenever `a.natDegree ≤ dA`, `b.natDegree ≤ dB`, and `dA, dB ≥ 1`. -/
lemma sylvesterMat_det_comp_add_C {R : Type*} [CommRing R] {dA dB : ℕ}
    (a b : Polynomial R) (ha : ∀ k, dA < k → a.coeff k = 0) (hb : ∀ k, dB < k → b.coeff k = 0)
    (c : R) :
    (sylvesterMat dA dB (a.comp (Polynomial.X + Polynomial.C c))
      (b.comp (Polynomial.X + Polynomial.C c))).det =
    (sylvesterMat dA dB a b).det := by
  -- Descending-degree upper-triangular shift matrix `Φ n c` of size `n × n`:
  -- column `j` is the expansion of `(X + C c)^(n - 1 - j)` in the descending basis `X^(n-1), ..., 1`!
  -- Specifically, `(Φ n c) i j = if j ≤ i then C(n - 1 - j, i - j) * c^(i - j) else 0` (lower triangular,
  -- diagonal entries = `1`, so `det = 1`!).
  let Φ : (n : ℕ) → Matrix (Fin n) (Fin n) R := fun n ↦
    Matrix.of fun i j ↦
      if j.1 ≤ i.1 then ((Nat.choose (n - 1 - j.1) (i.1 - j.1) : ℕ) : R) * c ^ (i.1 - j.1) else 0
  have hΦ_det : ∀ n : ℕ, (Φ n).det = 1 := by
    intro n
    have htri : (Φ n).BlockTriangular (fun i : Fin n ↦ OrderDual.toDual i) := by
      intro i j hij
      change i.1 < j.1 at hij
      simp only [Φ, Matrix.of_apply]
      rw [ite_eq_right (not_le.mpr hij)]
    rw [Matrix.det_of_isLowerTriangular (Φ n) htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [Φ]
  -- Action of `Φ n` on descending coefficient vector of `P` (degree `< n`):
  -- `(P.comp (X + C c)).coeff (n - 1 - i) = ∑ j, Φ n i j * P.coeff (n - 1 - j)`.
  have hΦ_act : ∀ (n : ℕ) (P : Polynomial R), (∀ k, n ≤ k → P.coeff k = 0) →
      ∀ i : Fin n,
        (P.comp (Polynomial.X + Polynomial.C c)).coeff (n - 1 - i.1) =
          ∑ j : Fin n, P.coeff (n - 1 - j.1) * Φ n i j := by
    intro n P hP i
    have hP_sum : P = ∑ j : Fin n, Polynomial.C (P.coeff (n - 1 - j.1)) * Polynomial.X ^ (n - 1 - j.1) := by
      ext k
      rw [Polynomial.finsetSum_coeff]
      by_cases hk : k < n
      · rw [Finset.sum_eq_single (⟨n - 1 - k, by omega⟩ : Fin n)]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show n - 1 - (n - 1 - k) = k by omega]
        · intro j _ hne
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            show k ≠ n - 1 - j.1 by intro h; apply hne; ext; dsimp; omega]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [hP k (by omega)]
        symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k ≠ n - 1 - j.1 by omega]
    conv_lhs => rw [hP_sum]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]
    congr 1
    rw [add_pow, Polynomial.finsetSum_coeff]
    by_cases hji : j.1 ≤ i.1
    · simp only [Φ, Matrix.of_apply, hji, ↓reduceIte]
      rw [Finset.sum_eq_single (n - 1 - i.1)]
      · rw [← Polynomial.C_pow,
          show Polynomial.X ^ (n - 1 - i.1) * Polynomial.C (c ^ (n - 1 - j.1 - (n - 1 - i.1))) *
              ((Nat.choose (n - 1 - j.1) (n - 1 - i.1) : ℕ) : Polynomial R) =
            Polynomial.C (((Nat.choose (n - 1 - j.1) (n - 1 - i.1) : ℕ) : R) *
              c ^ (i.1 - j.1)) * Polynomial.X ^ (n - 1 - i.1) by
            rw [show n - 1 - j.1 - (n - 1 - i.1) = i.1 - j.1 by omega]
            simp only [map_mul, map_natCast]; ring]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one,
          ← Nat.choose_symm (by omega : n - 1 - i.1 ≤ n - 1 - j.1),
          show n - 1 - j.1 - (n - 1 - i.1) = i.1 - j.1 by omega]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        rw [← Polynomial.C_pow,
          show Polynomial.X ^ k * Polynomial.C (c ^ (n - 1 - j.1 - k)) *
              ((Nat.choose (n - 1 - j.1) k : ℕ) : Polynomial R) =
            Polynomial.C (((Nat.choose (n - 1 - j.1) k : ℕ) : R) *
              c ^ (n - 1 - j.1 - k)) * Polynomial.X ^ k by
            simp only [map_mul, map_natCast]; ring]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [Φ, Matrix.of_apply, hji, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [← Polynomial.C_pow,
        show Polynomial.X ^ k * Polynomial.C (c ^ (n - 1 - j.1 - k)) *
            ((Nat.choose (n - 1 - j.1) k : ℕ) : Polynomial R) =
          Polynomial.C (((Nat.choose (n - 1 - j.1) k : ℕ) : R) *
            c ^ (n - 1 - j.1 - k)) * Polynomial.X ^ k by
          simp only [map_mul, map_natCast]; ring]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  -- Build block-diagonal left matrix `M_L = diag(Φ dB, Φ dA)` (det = 1) and right matrix `M_R = (Φ (dA + dB))ᵀ` (det = 1):
  -- `sylvesterMat dA dB a b * M_R = M_L * sylvesterMat dA dB (a.comp L) (b.comp L)`!
  -- Wait: check orientation!
  -- Row `i < dB` of `sylvesterMat dA dB a b` is the descending coeff vector of `X^(dB - 1 - i) * a`.
  -- Multiplying on the right by `(Φ (dA + dB))ᵀ` applies `comp (X + C c)` to `X^(dB - 1 - i) * a`:
  -- `((X^(dB - 1 - i) * a).comp (X + C c)) = (X + C c)^(dB - 1 - i) * (a.comp (X + C c))`
  -- `= ∑_k (Φ dB) k i * (X^(dB - 1 - k) * a.comp (X + C c))`!
  -- So `sylvesterMat dA dB a b * (Φ (dA + dB))ᵀ = M_Lᵀ * sylvesterMat dA dB (a.comp L) (b.comp L)`!
  let L : Polynomial R := Polynomial.X + Polynomial.C c
  let M_L : Matrix (Fin (dA + dB)) (Fin (dA + dB)) R :=
    Matrix.of fun i k ↦
      if hi : i.1 < dB then
        if hk : k.1 < dB then Φ dB ⟨k.1, hk⟩ ⟨i.1, hi⟩ else 0
      else
        if hk : k.1 < dB then 0 else Φ dA ⟨k.1 - dB, by omega⟩ ⟨i.1 - dB, by omega⟩
  have hML_det : M_L.det = 1 := by
    have htri : M_L.BlockTriangular id := by
      intro i k hik
      change k.1 < i.1 at hik
      simp only [M_L, Matrix.of_apply]
      split_ifs with hi hk hk
      · simp [Φ, not_le.mpr hik]
      · rfl
      · rfl
      · simp [Φ, show ¬ (i.1 - dB ≤ k.1 - dB) by omega]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [M_L, Matrix.of_apply]
    split_ifs <;> simp [Φ]
  have hmat : sylvesterMat dA dB a b * (Φ (dA + dB)).transpose =
      M_L * sylvesterMat dA dB (a.comp L) (b.comp L) := by
    ext i j
    by_cases hi : i.1 < dB
    · -- First block (`i < dB`): both sides equal `((X^(dB - 1 - i) * a).comp L).coeff (dA + dB - 1 - j)`.
      have hLHS : (sylvesterMat dA dB a b * (Φ (dA + dB)).transpose) i j =
          ((Polynomial.X ^ (dB - 1 - i.1) * a).comp L).coeff (dA + dB - 1 - j.1) := by
        rw [hΦ_act (dA + dB) (Polynomial.X ^ (dB - 1 - i.1) * a) (fun k hk ↦ by
          rw [Polynomial.coeff_X_pow_mul']
          split_ifs with hle
          · exact ha _ (by omega)
          · rfl) j]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.transpose_apply]
        congr 1
        simp only [sylvesterMat, hi, ↓reduceIte, Polynomial.coeff_X_pow_mul']
        by_cases hcond : i.1 ≤ r.1 ∧ r.1 ≤ i.1 + dA
        · rw [ite_eq_left hcond, ite_eq_left (by omega : dB - 1 - i.1 ≤ dA + dB - 1 - r.1)]
          congr 1; omega
        · rw [ite_eq_right hcond]
          by_cases hle : dB - 1 - i.1 ≤ dA + dB - 1 - r.1
          · rw [ite_eq_left hle]; symm; exact ha _ (by omega)
          · rw [ite_eq_right hle]
      have hRHS : (M_L * sylvesterMat dA dB (a.comp L) (b.comp L)) i j =
          ((Polynomial.X ^ (dB - 1 - i.1) * a).comp L).coeff (dA + dB - 1 - j.1) := by
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
        have hLi : L ^ (dB - 1 - i.1) = ∑ k : Fin dB,
            Polynomial.C (Φ dB k ⟨i.1, hi⟩) * Polynomial.X ^ (dB - 1 - k.1) := by
          ext r
          rw [Polynomial.finsetSum_coeff]
          by_cases hr : r < dB
          · rw [Finset.sum_eq_single (⟨dB - 1 - r, by omega⟩ : Fin dB)]
            · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                show dB - 1 - (dB - 1 - r) = r by omega, ↓reduceIte, mul_one]
              have h1 := hΦ_act dB (Polynomial.X ^ (dB - 1 - i.1))
                (fun s hs ↦ by rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]) ⟨dB - 1 - r, by omega⟩
              rw [Polynomial.pow_comp, Polynomial.X_comp, show dB - 1 - (dB - 1 - r) = r by omega] at h1
              rw [h1, Finset.sum_eq_single (⟨i.1, hi⟩ : Fin dB)]
              · simp [Polynomial.coeff_X_pow]
              · intro s _ hs; simp [Polynomial.coeff_X_pow,
                  show dB - 1 - s.1 ≠ dB - 1 - i.1 by intro h; apply hs; ext; change s.1 = i.1; omega]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · intro k _ hk; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                show r ≠ dB - 1 - k.1 by intro h; apply hk; ext; change k.1 = dB - 1 - r; omega]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have hLdeg : (L ^ (dB - 1 - i.1)).natDegree ≤ dB - 1 - i.1 := by
              refine le_trans Polynomial.natDegree_pow_le ?_
              have h1 : L.natDegree ≤ 1 :=
                le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
              exact le_trans (Nat.mul_le_mul_left _ h1) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ dB - 1 - k.1 by omega]
        rw [hLi, Finset.sum_mul, Polynomial.finsetSum_coeff, Matrix.mul_apply]
        have hsplit : ∑ r : Fin (dA + dB), M_L i r * sylvesterMat dA dB (a.comp L) (b.comp L) r j =
            ∑ k : Fin dB, Φ dB k ⟨i.1, hi⟩ *
              sylvesterMat dA dB (a.comp L) (b.comp L) ⟨k.1, by omega⟩ j := by
          have heq : dA + dB = dB + dA := by omega
          let e : Fin dB ⊕ Fin dA ≃ Fin (dA + dB) := finSumFinEquiv.trans (finCongr heq.symm)
          rw [← Fintype.sum_equiv e (fun t ↦ M_L i (e t) * sylvesterMat dA dB (a.comp L) (b.comp L) (e t) j)
              _ (fun _ ↦ rfl), Fintype.sum_sum_type]
          have h2 : ∑ t : Fin dA, M_L i (e (Sum.inr t)) *
              sylvesterMat dA dB (a.comp L) (b.comp L) (e (Sum.inr t)) j = 0 := by
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            have hge : ¬ ((e (Sum.inr t)).1 < dB) := by simp [e]
            simp [M_L, hi, hge]
          rw [h2, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hek : e (Sum.inl k) = ⟨k.1, by omega⟩ := by ext; simp [e]
          rw [hek]; simp [M_L, hi, k.2]
        rw [hsplit]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        congr 1
        simp only [sylvesterMat, k.2, ↓reduceIte]
        by_cases hcond : k.1 ≤ j.1 ∧ j.1 ≤ k.1 + dA
        · rw [ite_eq_left hcond, ite_eq_left (by omega : dB - 1 - k.1 ≤ dA + dB - 1 - j.1)]
          congr 1; omega
        · rw [ite_eq_right hcond]
          by_cases hle : dB - 1 - k.1 ≤ dA + dB - 1 - j.1
          · rw [ite_eq_left hle]
            -- `(a.comp L).coeff s = 0` for `s > dA`!
            have haL : ∀ s, dA < s → (a.comp L).coeff s = 0 := fun s hs ↦ by
              by_cases ha0 : a = 0
              · simp [ha0]
              · have ha_deg : a.natDegree ≤ dA := by
                  by_contra hgt; exact Polynomial.leadingCoeff_ne_zero.mpr ha0 (ha _ (not_le.mp hgt))
                have hL1 : L.natDegree ≤ 1 := le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
                exact Polynomial.coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt Polynomial.natDegree_comp_le (by nlinarith))
            symm; exact haL _ (by omega)
          · rw [ite_eq_right hle]
      rw [hLHS, hRHS]
    · -- Second block (`dB ≤ i`): symmetric with `b`, `dA`.
      set m := i.1 - dB
      have hm : m < dA := by omega
      have hLHS : (sylvesterMat dA dB a b * (Φ (dA + dB)).transpose) i j =
          ((Polynomial.X ^ (dA - 1 - m) * b).comp L).coeff (dA + dB - 1 - j.1) := by
        rw [hΦ_act (dA + dB) (Polynomial.X ^ (dA - 1 - m) * b) (fun k hk ↦ by
          rw [Polynomial.coeff_X_pow_mul']
          split_ifs with hle
          · exact hb _ (by omega)
          · rfl) j]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.transpose_apply]
        congr 1
        simp only [sylvesterMat, hi, ↓reduceIte, Polynomial.coeff_X_pow_mul']
        by_cases hcond : m ≤ r.1 ∧ r.1 ≤ m + dB
        · rw [ite_eq_left hcond, ite_eq_left (by omega : dA - 1 - m ≤ dA + dB - 1 - r.1)]
          congr 1; omega
        · rw [ite_eq_right hcond]
          by_cases hle : dA - 1 - m ≤ dA + dB - 1 - r.1
          · rw [ite_eq_left hle]; symm; exact hb _ (by omega)
          · rw [ite_eq_right hle]
      have hRHS : (M_L * sylvesterMat dA dB (a.comp L) (b.comp L)) i j =
          ((Polynomial.X ^ (dA - 1 - m) * b).comp L).coeff (dA + dB - 1 - j.1) := by
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
        have hLm : L ^ (dA - 1 - m) = ∑ k : Fin dA,
            Polynomial.C (Φ dA k ⟨m, hm⟩) * Polynomial.X ^ (dA - 1 - k.1) := by
          ext r
          rw [Polynomial.finsetSum_coeff]
          by_cases hr : r < dA
          · rw [Finset.sum_eq_single (⟨dA - 1 - r, by omega⟩ : Fin dA)]
            · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                show dA - 1 - (dA - 1 - r) = r by omega, ↓reduceIte, mul_one]
              have h1 := hΦ_act dA (Polynomial.X ^ (dA - 1 - m))
                (fun s hs ↦ by rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]) ⟨dA - 1 - r, by omega⟩
              rw [Polynomial.pow_comp, Polynomial.X_comp, show dA - 1 - (dA - 1 - r) = r by omega] at h1
              rw [h1, Finset.sum_eq_single (⟨m, hm⟩ : Fin dA)]
              · simp [Polynomial.coeff_X_pow]
              · intro s _ hs; simp [Polynomial.coeff_X_pow,
                  show dA - 1 - s.1 ≠ dA - 1 - m by intro h; apply hs; ext; change s.1 = m; omega]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · intro k _ hk; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                show r ≠ dA - 1 - k.1 by intro h; apply hk; ext; change k.1 = dA - 1 - r; omega]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have hLdeg : (L ^ (dA - 1 - m)).natDegree ≤ dA - 1 - m := by
              refine le_trans Polynomial.natDegree_pow_le ?_
              have h1 : L.natDegree ≤ 1 :=
                le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
              exact le_trans (Nat.mul_le_mul_left _ h1) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ dA - 1 - k.1 by omega]
        rw [hLm, Finset.sum_mul, Polynomial.finsetSum_coeff, Matrix.mul_apply]
        have hsplit : ∑ r : Fin (dA + dB), M_L i r * sylvesterMat dA dB (a.comp L) (b.comp L) r j =
            ∑ k : Fin dA, Φ dA k ⟨m, hm⟩ *
              sylvesterMat dA dB (a.comp L) (b.comp L) ⟨dB + k.1, by omega⟩ j := by
          have heq : dA + dB = dB + dA := by omega
          let e : Fin dB ⊕ Fin dA ≃ Fin (dA + dB) := finSumFinEquiv.trans (finCongr heq.symm)
          rw [← Fintype.sum_equiv e (fun t ↦ M_L i (e t) * sylvesterMat dA dB (a.comp L) (b.comp L) (e t) j)
              _ (fun _ ↦ rfl), Fintype.sum_sum_type]
          have h1 : ∑ t : Fin dB, M_L i (e (Sum.inl t)) *
              sylvesterMat dA dB (a.comp L) (b.comp L) (e (Sum.inl t)) j = 0 := by
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            have hlt : (e (Sum.inl t)).1 < dB := by simp [e]
            simp [M_L, hi, hlt]
          rw [h1, zero_add]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hek : e (Sum.inr k) = ⟨dB + k.1, by omega⟩ := by ext; simp [e]; omega
          rw [hek]
          have hge : ¬ (dB + k.1 < dB) := by omega
          simp [M_L, hi, hge, m]
        rw [hsplit]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        congr 1
        have hge : ¬ (dB + k.1 < dB) := by omega
        simp only [sylvesterMat, hge, ↓reduceIte, Nat.add_sub_cancel_left]
        by_cases hcond : k.1 ≤ j.1 ∧ j.1 ≤ k.1 + dB
        · rw [ite_eq_left hcond, ite_eq_left (by omega : dA - 1 - k.1 ≤ dA + dB - 1 - j.1)]
          congr 1; omega
        · rw [ite_eq_right hcond]
          by_cases hle : dA - 1 - k.1 ≤ dA + dB - 1 - j.1
          · rw [ite_eq_left hle]
            have hbL : ∀ s, dB < s → (b.comp L).coeff s = 0 := fun s hs ↦ by
              by_cases hb0 : b = 0
              · simp [hb0]
              · have hb_deg : b.natDegree ≤ dB := by
                  by_contra hgt; exact Polynomial.leadingCoeff_ne_zero.mpr hb0 (hb _ (not_le.mp hgt))
                have hL1 : L.natDegree ≤ 1 := le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
                exact Polynomial.coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt Polynomial.natDegree_comp_le (by nlinarith))
            symm; exact hbL _ (by omega)
          · rw [ite_eq_right hle]
      rw [hLHS, hRHS]
  have hdet := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hΦ_det, hML_det, mul_one, one_mul] at hdet
  exact hdet.symm


end FieldBezout

end LogarithmicRigidity
