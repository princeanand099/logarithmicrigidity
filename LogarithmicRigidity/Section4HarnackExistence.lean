/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackExistenceCore

/-!
# Section 4: Smooth Oval Persistence and Star-Shaped Annulus Construction

Proves `smoothOval_persist` (persistence of a `SmoothOval` under small polynomial
perturbations) and `smoothOval_of_starShaped_annulus` (constructing a `SmoothOval` from
strict radial monotonicity on a sheared polar annulus).
-/

namespace LogarithmicRigidity

open MvPolynomial

set_option maxHeartbeats 800000 in
lemma smoothOval_persist (f₀ g : MvPolynomial (Fin 2) ℝ) (O : SmoothOval f₀)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ →
      ∃ O₁ : SmoothOval (f₀ + MvPolynomial.C ε * g),
        O₁.T = O.T ∧
        (∀ t, |(O₁.γ t).1 - (O.γ t).1| < r ∧ |(O₁.γ t).2 - (O.γ t).2| < r) := by
  have hγ_cont : Continuous O.γ := continuous_iff_continuousAt.mpr fun t ↦ (O.hderiv t).continuousAt
  have hγ'_per : ∀ t, O.γ' (t + O.T) = O.γ' t := fun t ↦ by
    have h1 : HasDerivAt (fun u ↦ O.γ (u + O.T)) (O.γ' (t + O.T)) t := by
      exact (O.hderiv (t + O.T)).comp_add_const t O.T
    have h2 : HasDerivAt (fun u ↦ O.γ (u + O.T)) (O.γ' t) t := by
      simpa [O.hper] using O.hderiv t
    exact h1.unique h2
  -- Normal vector field `n(t) = ∇f₀(O.γ t)` and its continuous derivative `n'(t)`.
  let nx : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 f₀)
  let ny : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 f₀)
  let nx' : ℝ → ℝ := fun t ↦
    MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 (pderiv 0 f₀)) * (O.γ' t).1 +
    MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 (pderiv 0 f₀)) * (O.γ' t).2
  let ny' : ℝ → ℝ := fun t ↦
    MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 (pderiv 1 f₀)) * (O.γ' t).1 +
    MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 (pderiv 1 f₀)) * (O.γ' t).2
  have hnx_deriv : ∀ t, HasDerivAt nx (nx' t) t := fun t ↦
    hasDerivAt_eval_mv2 (pderiv 0 f₀) ((O.hderiv t).fst) ((O.hderiv t).snd)
  have hny_deriv : ∀ t, HasDerivAt ny (ny' t) t := fun t ↦
    hasDerivAt_eval_mv2 (pderiv 1 f₀) ((O.hderiv t).fst) ((O.hderiv t).snd)
  have hnx_cont : Continuous nx := (continuous_eval_mv2 (pderiv 0 f₀)).comp hγ_cont
  have hny_cont : Continuous ny := (continuous_eval_mv2 (pderiv 1 f₀)).comp hγ_cont
  have hnx'_cont : Continuous nx' :=
    (((continuous_eval_mv2 (pderiv 0 (pderiv 0 f₀))).comp hγ_cont).mul
      (continuous_fst.comp O.hcont')).add
    (((continuous_eval_mv2 (pderiv 1 (pderiv 0 f₀))).comp hγ_cont).mul
      (continuous_snd.comp O.hcont'))
  have hny'_cont : Continuous ny' :=
    (((continuous_eval_mv2 (pderiv 0 (pderiv 1 f₀))).comp hγ_cont).mul
      (continuous_fst.comp O.hcont')).add
    (((continuous_eval_mv2 (pderiv 1 (pderiv 1 f₀))).comp hγ_cont).mul
      (continuous_snd.comp O.hcont'))
  have hnx_per : ∀ t, nx (t + O.T) = nx t := fun t ↦ by simp [nx, O.hper]
  have hny_per : ∀ t, ny (t + O.T) = ny t := fun t ↦ by simp [ny, O.hper]
  have hnx'_per : ∀ t, nx' (t + O.T) = nx' t := fun t ↦ by simp [nx', O.hper, hγ'_per]
  have hny'_per : ∀ t, ny' (t + O.T) = ny' t := fun t ↦ by simp [ny', O.hper, hγ'_per]
  -- Positive lower bound `m_n > 0` on `nx(t)^2 + ny(t)^2`.
  have hnsq_pos : ∀ t, 0 < nx t ^ 2 + ny t ^ 2 := fun t ↦ by
    rcases O.hgrad t with h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (nx t), sq_nonneg (ny t)]
  obtain ⟨t_n, _, ht_n⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_of_lt O.hT)) ((hnx_cont.pow 2).add (hny_cont.pow 2)).continuousOn
  set m_n : ℝ := nx t_n ^ 2 + ny t_n ^ 2
  have hm_n_pos : 0 < m_n := hnsq_pos t_n
  have hnsq_ge : ∀ t, m_n ≤ nx t ^ 2 + ny t ^ 2 := fun t ↦ by
    obtain ⟨t', ht', heq⟩ := periodic_exists_Icc O.hT O.hper t
    have : nx t' ^ 2 + ny t' ^ 2 = nx t ^ 2 + ny t ^ 2 := by simp [nx, ny, heq]
    rw [← this]; exact ht_n ht'
  -- Tubular map `Φ(t, s) = O.γ t + s • n(t)`.
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((O.γ p.1).1 + p.2 * nx p.1, (O.γ p.1).2 + p.2 * ny p.1)
  have hΦ_cont : Continuous Φ :=
    ((continuous_fst.comp (hγ_cont.comp continuous_fst)).add
      (continuous_snd.mul (hnx_cont.comp continuous_fst))).prodMk
    ((continuous_snd.comp (hγ_cont.comp continuous_fst)).add
      (continuous_snd.mul (hny_cont.comp continuous_fst)))
  have hΦ_per : ∀ t s, Φ (t + O.T, s) = Φ (t, s) := fun t s ↦ by
    simp [Φ, O.hper, hnx_per, hny_per]
  -- Base directional derivatives `F0_s` and `F0_t`.
  let F0_s : ℝ × ℝ → ℝ := fun p ↦
    MvPolynomial.eval ![(Φ p).1, (Φ p).2] (pderiv 0 f₀) * nx p.1 +
    MvPolynomial.eval ![(Φ p).1, (Φ p).2] (pderiv 1 f₀) * ny p.1
  let F0_t : ℝ × ℝ → ℝ := fun p ↦
    MvPolynomial.eval ![(Φ p).1, (Φ p).2] (pderiv 0 f₀) * ((O.γ' p.1).1 + p.2 * nx' p.1) +
    MvPolynomial.eval ![(Φ p).1, (Φ p).2] (pderiv 1 f₀) * ((O.γ' p.1).2 + p.2 * ny' p.1)
  have hF0_s_cont : Continuous F0_s :=
    (((continuous_eval_mv2 (pderiv 0 f₀)).comp hΦ_cont).mul (hnx_cont.comp continuous_fst)).add
    (((continuous_eval_mv2 (pderiv 1 f₀)).comp hΦ_cont).mul (hny_cont.comp continuous_fst))
  have hF0_t_cont : Continuous F0_t :=
    (((continuous_eval_mv2 (pderiv 0 f₀)).comp hΦ_cont).mul
      ((continuous_fst.comp (O.hcont'.comp continuous_fst)).add
        (continuous_snd.mul (hnx'_cont.comp continuous_fst)))).add
    (((continuous_eval_mv2 (pderiv 1 f₀)).comp hΦ_cont).mul
      ((continuous_snd.comp (O.hcont'.comp continuous_fst)).add
        (continuous_snd.mul (hny'_cont.comp continuous_fst))))
  have hF0_s_per : ∀ t s, F0_s (t + O.T, s) = F0_s (t, s) := fun t s ↦ by
    simp [F0_s, hΦ_per, hnx_per, hny_per]
  have hF0_t_per : ∀ t s, F0_t (t + O.T, s) = F0_t (t, s) := fun t s ↦ by
    simp [F0_t, hΦ_per, hγ'_per, hnx'_per, hny'_per]
  have hF0_s_0 : ∀ t, F0_s (t, 0) = nx t ^ 2 + ny t ^ 2 := fun t ↦ by
    simp only [F0_s, Φ, zero_mul, add_zero, nx, ny]; ring
  have hF0_t_0 : ∀ t, F0_t (t, 0) = 0 := fun t ↦ by
    have h1 := hasDerivAt_eval_mv2 f₀ ((O.hderiv t).fst) ((O.hderiv t).snd)
    have h2 : HasDerivAt (fun u ↦ MvPolynomial.eval ![(O.γ u).1, (O.γ u).2] f₀) 0 t := by
      simpa [O.hon] using hasDerivAt_const t (0 : ℝ)
    have h3 := h1.unique h2
    simpa [F0_t, Φ] using h3
  -- Step 1: Choose `δ ∈ (0, 1]` so `F0_s (t, s) ≥ m_n / 2` on `ℝ × [-δ, δ]`.
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_Fs⟩ :=
    exists_delta_uniform_small_at_zero O.hT hF0_s_cont hF0_s_per (half_pos hm_n_pos)
  have hF0_s_ge : ∀ t, ∀ s ∈ Set.Icc (-δ) δ, m_n / 2 ≤ F0_s (t, s) := fun t s hs ↦ by
    have h1 := (abs_lt.mp (hδ_Fs t s hs)).1
    have h2 := hnsq_ge t
    rw [hF0_s_0 t] at h1; linarith
  -- Step 2: Obtain open tubular neighborhood `W_r` for `δ`, and its margin `r_W > 0`.
  obtain ⟨W_r, hWr_open, hγWr, hWr_surj⟩ := tubular_surj_ball f₀ O hδ_pos
  obtain ⟨r_W, hrW_pos, hrW_mem⟩ := exists_margin_of_open_superset O hWr_open hγWr
  -- Step 3: Obtain `C¹`-closeness thresholds `ρ_inj`, `ρ_vel`, `ρ_area`.
  obtain ⟨ρ_inj, hρ_inj_pos, hρ_inj⟩ := smoothOval_injOn_of_C1_close f₀ O
  obtain ⟨t_v, _, ht_v⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_of_lt O.hT))
    (((continuous_fst.comp O.hcont').abs).add ((continuous_snd.comp O.hcont').abs)).continuousOn
  set m_v : ℝ := |(O.γ' t_v).1| + |(O.γ' t_v).2|
  have hm_v_pos : 0 < m_v := by
    by_contra hle; push Not at hle
    have h1 : |(O.γ' t_v).1| = 0 := by linarith [abs_nonneg (O.γ' t_v).1, abs_nonneg (O.γ' t_v).2]
    have h2 : |(O.γ' t_v).2| = 0 := by linarith [abs_nonneg (O.γ' t_v).1, abs_nonneg (O.γ' t_v).2]
    exact O.hγ'_ne t_v (Prod.ext (abs_eq_zero.mp h1) (abs_eq_zero.mp h2))
  let ρ_vel : ℝ := m_v / 3
  have hρ_vel_pos : 0 < ρ_vel := by positivity
  -- Bounds on `O.γ`, `O.γ'`, `nx`, `ny`, `nx'`, `ny'`, `g`, `pderiv g` on `ℝ × [-1, 1]`.
  obtain ⟨M_y, hMy_ge1, hMy⟩ := exists_bound_periodic_prod O.hT
    (continuous_snd.comp (hγ_cont.comp continuous_fst)) (fun t _ ↦ by simp [O.hper])
  obtain ⟨M_v1, hMv1_ge1, hMv1⟩ := exists_bound_periodic_prod O.hT
    (continuous_fst.comp (O.hcont'.comp continuous_fst)) (fun t _ ↦ by simp [hγ'_per])
  obtain ⟨M_nx, hMnx_ge1, hMnx⟩ := exists_bound_periodic_prod O.hT
    (hnx_cont.comp continuous_fst) (fun t _ ↦ hnx_per t)
  obtain ⟨M_ny, hMny_ge1, hMny⟩ := exists_bound_periodic_prod O.hT
    (hny_cont.comp continuous_fst) (fun t _ ↦ hny_per t)
  let M_n : ℝ := max M_nx M_ny
  have hMn_ge1 : 1 ≤ M_n := le_trans hMnx_ge1 (le_max_left _ _)
  obtain ⟨M_nx', hMnx'_ge1, hMnx'⟩ := exists_bound_periodic_prod O.hT
    (hnx'_cont.comp continuous_fst) (fun t _ ↦ hnx'_per t)
  obtain ⟨M_ny', hMny'_ge1, hMny'⟩ := exists_bound_periodic_prod O.hT
    (hny'_cont.comp continuous_fst) (fun t _ ↦ hny'_per t)
  let M_n' : ℝ := max M_nx' M_ny'
  have hMn'_ge1 : 1 ≤ M_n' := le_trans hMnx'_ge1 (le_max_left _ _)
  obtain ⟨M_g, hMg_ge1, hMg⟩ := exists_bound_periodic_prod O.hT
    ((continuous_eval_mv2 g).comp hΦ_cont) (fun t s ↦ by simp [hΦ_per])
  let G_s : ℝ × ℝ → ℝ := fun p ↦
    MvPolynomial.eval ![(Φ p).1, (Φ p).2] (pderiv 0 g) * nx p.1 +
    MvPolynomial.eval ![(Φ p).1, (Φ p).2] (pderiv 1 g) * ny p.1
  let G_t : ℝ × ℝ → ℝ := fun p ↦
    MvPolynomial.eval ![(Φ p).1, (Φ p).2] (pderiv 0 g) * ((O.γ' p.1).1 + p.2 * nx' p.1) +
    MvPolynomial.eval ![(Φ p).1, (Φ p).2] (pderiv 1 g) * ((O.γ' p.1).2 + p.2 * ny' p.1)
  have hGs_cont : Continuous G_s :=
    (((continuous_eval_mv2 (pderiv 0 g)).comp hΦ_cont).mul (hnx_cont.comp continuous_fst)).add
    (((continuous_eval_mv2 (pderiv 1 g)).comp hΦ_cont).mul (hny_cont.comp continuous_fst))
  have hGt_cont : Continuous G_t :=
    (((continuous_eval_mv2 (pderiv 0 g)).comp hΦ_cont).mul
      ((continuous_fst.comp (O.hcont'.comp continuous_fst)).add
        (continuous_snd.mul (hnx'_cont.comp continuous_fst)))).add
    (((continuous_eval_mv2 (pderiv 1 g)).comp hΦ_cont).mul
      ((continuous_snd.comp (O.hcont'.comp continuous_fst)).add
        (continuous_snd.mul (hny'_cont.comp continuous_fst))))
  obtain ⟨M_Gs, hMGs_ge1, hMGs⟩ := exists_bound_periodic_prod O.hT hGs_cont
    (fun t s ↦ by simp [G_s, hΦ_per, hnx_per, hny_per])
  obtain ⟨M_Gt, hMGt_ge1, hMGt⟩ := exists_bound_periodic_prod O.hT hGt_cont
    (fun t s ↦ by simp [G_t, hΦ_per, hγ'_per, hnx'_per, hny'_per])
  set I₀ : ℝ := ∫ t in (0 : ℝ)..O.T, (O.γ t).2 * (O.γ' t).1
  have hI₀_pos : 0 < |I₀| := abs_pos.mpr O.harea
  let ρ_area : ℝ := min 1 (|I₀| / (2 * O.T * (M_v1 + 1 + M_y)))
  have hρ_area_pos : 0 < ρ_area := by
    refine lt_min one_pos (div_pos hI₀_pos ?_)
    exact mul_pos (mul_pos two_pos O.hT) (by linarith)
  let ρ_all : ℝ := min (min r r_W) (min ρ_inj (min ρ_vel ρ_area))
  have hρ_all_pos : 0 < ρ_all :=
    lt_min (lt_min hr hrW_pos) (lt_min hρ_inj_pos (lt_min hρ_vel_pos hρ_area_pos))
  -- Step 4: Shrink `δ' ∈ (0, δ]` so `F0_t`, `δ' * M_n`, and `δ' * M_n'` are tiny.
  let η_t : ℝ := (m_n / 4) * (ρ_all / (4 * M_n))
  have hη_t_pos : 0 < η_t := by
    have : 0 < M_n := by linarith
    positivity
  obtain ⟨δ_t, hδ_t_pos, _, hδ_Ft⟩ :=
    exists_delta_uniform_small_at_zero O.hT hF0_t_cont hF0_t_per hη_t_pos
  let δ' : ℝ := min (min δ δ_t) (min (ρ_all / (2 * M_n)) (ρ_all / (3 * M_n')))
  have hδ'_pos : 0 < δ' := by
    have hMn_pos : 0 < M_n := by linarith
    have hMn'_pos : 0 < M_n' := by linarith
    exact lt_min (lt_min hδ_pos hδ_t_pos) (lt_min (by positivity) (by positivity))
  have hδ'_le_δ : δ' ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ'_le_δt : δ' ≤ δ_t := le_trans (min_le_left _ _) (min_le_right _ _)
  -- Step 5: Choose `ε₀ > 0`.
  let ε₀ : ℝ := min ((m_n / 4) / (2 * M_Gs))
    (min ((m_n / 4) * δ' / (2 * M_g)) (η_t / (2 * M_Gt)))
  have hε₀_pos : 0 < ε₀ := by
    have : 0 < M_Gs := by linarith
    have : 0 < M_g := by linarith
    have : 0 < M_Gt := by linarith
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  let fε : MvPolynomial (Fin 2) ℝ := f₀ + MvPolynomial.C ε * g
  let Fε : ℝ → ℝ → ℝ := fun t s ↦ MvPolynomial.eval ![(Φ (t, s)).1, (Φ (t, s)).2] fε
  let Fε_s : ℝ → ℝ → ℝ := fun t s ↦ F0_s (t, s) + ε * G_s (t, s)
  let Fε_t : ℝ → ℝ → ℝ := fun t s ↦ F0_t (t, s) + ε * G_t (t, s)
  have hε_Gs : |ε| * M_Gs < m_n / 4 := by
    have h1 : |ε| < (m_n / 4) / (2 * M_Gs) := lt_of_lt_of_le hε (min_le_left _ _)
    have hM : 0 < M_Gs := by linarith
    have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * M_Gs)).mp h1
    nlinarith
  have hε_g : |ε| * M_g < (m_n / 4) * δ' := by
    have h1 : |ε| < (m_n / 4) * δ' / (2 * M_g) :=
      lt_of_lt_of_le hε (le_trans (min_le_right _ _) (min_le_left _ _))
    have hM : 0 < M_g := by linarith
    have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * M_g)).mp h1
    nlinarith
  have hε_Gt : |ε| * M_Gt < η_t := by
    have h1 : |ε| < η_t / (2 * M_Gt) :=
      lt_of_lt_of_le hε (le_trans (min_le_right _ _) (min_le_right _ _))
    have hM : 0 < M_Gt := by linarith
    have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * M_Gt)).mp h1
    nlinarith
  -- Partial derivatives of `Fε`.
  have hFε_ds : ∀ t s, HasDerivAt (fun u ↦ Fε t u) (Fε_s t s) s := fun t s ↦ by
    have hx : HasDerivAt (fun u ↦ (O.γ t).1 + u * nx t) (nx t) s := by
      have h1 := ((hasDerivAt_id s).mul_const (nx t)).const_add (O.γ t).1
      exact h1.congr_deriv (one_mul _)
    have hy : HasDerivAt (fun u ↦ (O.γ t).2 + u * ny t) (ny t) s := by
      have h1 := ((hasDerivAt_id s).mul_const (ny t)).const_add (O.γ t).2
      exact h1.congr_deriv (one_mul _)
    have h1 := hasDerivAt_eval_mv2 fε hx hy
    have heq : MvPolynomial.eval ![(Φ (t, s)).1, (Φ (t, s)).2] (pderiv 0 fε) * nx t +
        MvPolynomial.eval ![(Φ (t, s)).1, (Φ (t, s)).2] (pderiv 1 fε) * ny t = Fε_s t s := by
      simp only [fε, Fε_s, F0_s, G_s, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C,
        mul_zero, map_zero, map_mul, eval_C]
      ring
    rwa [heq] at h1
  have hFε_dt : ∀ t s, HasDerivAt (fun u ↦ Fε u s) (Fε_t t s) t := fun t s ↦ by
    have hx : HasDerivAt (fun u ↦ (O.γ u).1 + s * nx u) ((O.γ' t).1 + s * nx' t) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (O.hderiv t)).add
        ((hnx_deriv t).const_mul s)
    have hy : HasDerivAt (fun u ↦ (O.γ u).2 + s * ny u) ((O.γ' t).2 + s * ny' t) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (O.hderiv t)).add
        ((hny_deriv t).const_mul s)
    have h1 := hasDerivAt_eval_mv2 fε hx hy
    have heq : MvPolynomial.eval ![(Φ (t, s)).1, (Φ (t, s)).2] (pderiv 0 fε) *
          ((O.γ' t).1 + s * nx' t) +
        MvPolynomial.eval ![(Φ (t, s)).1, (Φ (t, s)).2] (pderiv 1 fε) *
          ((O.γ' t).2 + s * ny' t) = Fε_t t s := by
      simp only [fε, Fε_t, F0_t, G_t, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C,
        mul_zero, map_zero, map_mul, eval_C]
      ring
    rwa [heq] at h1
  have hFε_s_ge : ∀ t, ∀ s ∈ Set.Icc (-δ) δ, m_n / 4 ≤ Fε_s t s := fun t s hs ↦ by
    have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := hF0_s_ge t s hs
    have h2 : |ε * G_s (t, s)| ≤ |ε| * M_Gs := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMGs t s hs1) (abs_nonneg ε)
    have h3 := (abs_le.mp h2).1
    dsimp only [Fε_s]; linarith
  have hFε_0_lt : ∀ t, |Fε t 0| < (m_n / 4) * δ' := fun t ↦ by
    have h0 : Fε t 0 = ε * MvPolynomial.eval ![(Φ (t, 0)).1, (Φ (t, 0)).2] g := by
      simp only [Fε, fε, map_add, map_mul, eval_C, Φ, zero_mul, add_zero, O.hon t, zero_add]
    rw [h0, abs_mul]
    have h1 := hMg t 0 ⟨by norm_num, by norm_num⟩
    have h2 : |ε| * |MvPolynomial.eval ![(Φ (t, 0)).1, (Φ (t, 0)).2] g| ≤ |ε| * M_g :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg ε)
    linarith
  -- Step 6: For each `t`, get the unique zero `s(t) ∈ (-δ, δ)` (actually `|s(t)| < δ'`).
  have hex_s : ∀ t : ℝ,
      (∃ s₀ ∈ Set.Ioo (-δ) δ, Fε t s₀ = 0 ∧ |s₀| < δ') ∧
      (∀ s₁ ∈ Set.Icc (-δ) δ, ∀ s₂ ∈ Set.Icc (-δ) δ, Fε t s₁ = 0 → Fε t s₂ = 0 → s₁ = s₂) := by
    intro t
    have hcont_s : ContinuousOn (fun s ↦ Fε_s t s) (Set.Icc (-δ) δ) :=
      ((hF0_s_cont.comp (continuous_const.prodMk continuous_id)).add
        (continuous_const.mul (hGs_cont.comp (continuous_const.prodMk continuous_id)))).continuousOn
    have hge_abs : ∀ s ∈ Set.Icc (-δ) δ, m_n / 4 ≤ |Fε_s t s| := fun s hs ↦
      le_trans (hFε_s_ge t s hs) (le_abs_self _)
    have h0_δ : |Fε t 0| < (m_n / 4) * δ :=
      lt_of_lt_of_le (hFε_0_lt t) (mul_le_mul_of_nonneg_left hδ'_le_δ (by positivity))
    obtain ⟨⟨s₀, hs₀_mem, hs₀_zero, hs₀_bd⟩, huniq⟩ :=
      existsUnique_zero_of_abs_deriv_ge hδ_pos (by positivity : 0 < m_n / 4)
        (fun s _ ↦ hFε_ds t s) hcont_s hge_abs h0_δ
    have hs₀_lt' : |s₀| < δ' :=
      lt_of_le_of_lt hs₀_bd ((div_lt_iff₀ (by positivity : 0 < m_n / 4)).mpr (by linarith [hFε_0_lt t]))
    exact ⟨⟨s₀, hs₀_mem, hs₀_zero, hs₀_lt'⟩, huniq⟩
  choose s_fn hs_mem hs_zero hs_lt' using fun t ↦ (hex_s t).1
  have hs_uniq : ∀ t, ∀ s₁ ∈ Set.Icc (-δ) δ, ∀ s₂ ∈ Set.Icc (-δ) δ,
      Fε t s₁ = 0 → Fε t s₂ = 0 → s₁ = s₂ := fun t ↦ (hex_s t).2
  have hs_per : ∀ t, s_fn (t + O.T) = s_fn t := fun t ↦ by
    refine hs_uniq t (s_fn (t + O.T)) (Set.Ioo_subset_Icc_self (hs_mem (t + O.T)))
      (s_fn t) (Set.Ioo_subset_Icc_self (hs_mem t)) ?_ (hs_zero t)
    have h1 : Fε (t + O.T) (s_fn (t + O.T)) = Fε t (s_fn (t + O.T)) := by
      simp [Fε, hΦ_per]
    rw [← h1]; exact hs_zero (t + O.T)
  -- Continuity of `s_fn` via 1D MVT in `s`.
  have hs_cont : Continuous s_fn := by
    rw [Metric.continuous_iff]
    intro t₀ η hη
    have hFt_cont : Continuous (fun t ↦ Fε t (s_fn t₀)) :=
      (continuous_eval_mv2 fε).comp (hΦ_cont.comp (continuous_id.prodMk continuous_const))
    obtain ⟨δ_c, hδ_c, hFc⟩ := Metric.continuous_iff.mp hFt_cont t₀ ((m_n / 4) * η) (by positivity)
    refine ⟨δ_c, hδ_c, fun t ht ↦ ?_⟩
    have hF_small : |Fε t (s_fn t₀)| < (m_n / 4) * η := by
      have h1 := hFc t ht
      rw [Real.dist_eq, hs_zero t₀, sub_zero] at h1
      exact h1
    by_cases heq : s_fn t = s_fn t₀
    · rw [heq, dist_self]; exact hη
    · have hcont_u : ContinuousOn (fun u ↦ Fε t u) (Set.Icc (-δ) δ) :=
        fun u _ ↦ (hFε_ds t u).continuousAt.continuousWithinAt
      have hmvt : (m_n / 4) * |s_fn t - s_fn t₀| ≤ |Fε t (s_fn t) - Fε t (s_fn t₀)| := by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · have hsub : Set.Icc (s_fn t) (s_fn t₀) ⊆ Set.Icc (-δ) δ := fun u hu ↦
            ⟨le_trans (le_of_lt (hs_mem t).1) hu.1, le_trans hu.2 (le_of_lt (hs_mem t₀).2)⟩
          obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ Fε t u) (fun u ↦ Fε_s t u)
            hlt (hcont_u.mono hsub) (fun u _ ↦ hFε_ds t u)
          have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hξ_eq
          have hge := hFε_s_ge t ξ (hsub (Set.Ioo_subset_Icc_self hξ))
          have habs : |Fε t (s_fn t) - Fε t (s_fn t₀)| = |Fε_s t ξ| * |s_fn t - s_fn t₀| := by
            rw [abs_sub_comm (Fε t (s_fn t)), abs_sub_comm (s_fn t), ← abs_mul, hmul]
          rw [habs]
          exact mul_le_mul_of_nonneg_right (le_trans hge (le_abs_self _)) (abs_nonneg _)
        · have hsub : Set.Icc (s_fn t₀) (s_fn t) ⊆ Set.Icc (-δ) δ := fun u hu ↦
            ⟨le_trans (le_of_lt (hs_mem t₀).1) hu.1, le_trans hu.2 (le_of_lt (hs_mem t).2)⟩
          obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ Fε t u) (fun u ↦ Fε_s t u)
            hgt (hcont_u.mono hsub) (fun u _ ↦ hFε_ds t u)
          have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp hξ_eq
          have hge := hFε_s_ge t ξ (hsub (Set.Ioo_subset_Icc_self hξ))
          have habs : |Fε t (s_fn t) - Fε t (s_fn t₀)| = |Fε_s t ξ| * |s_fn t - s_fn t₀| := by
            rw [← abs_mul, hmul]
          rw [habs]
          exact mul_le_mul_of_nonneg_right (le_trans hge (le_abs_self _)) (abs_nonneg _)
      rw [hs_zero t, zero_sub, abs_neg] at hmvt
      rw [Real.dist_eq]
      have hmn4 : 0 < m_n / 4 := by positivity
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hmvt hF_small) (le_of_lt hmn4)
  -- Differentiability of `s_fn` via `hasDerivAt_implicit_1d`.
  let s'_fn : ℝ → ℝ := fun t ↦ -(Fε_t t (s_fn t)) / Fε_s t (s_fn t)
  have hFε_s_ne : ∀ t, Fε_s t (s_fn t) ≠ 0 := fun t ↦
    ne_of_gt (lt_of_lt_of_le (by positivity : 0 < m_n / 4)
      (hFε_s_ge t (s_fn t) (Set.Ioo_subset_Icc_self (hs_mem t))))
  have hs_deriv : ∀ t, HasDerivAt s_fn (s'_fn t) t := fun t ↦ by
    have hFs_cont_2d : Continuous (fun p : ℝ × ℝ ↦ Fε_s p.1 p.2) :=
      hF0_s_cont.add (continuous_const.mul hGs_cont)
    exact hasDerivAt_implicit_1d
      (fun p ↦ Fε p.1 p.2) (fun p ↦ Fε_t p.1 p.2) (fun p ↦ Fε_s p.1 p.2) s_fn t
      (Filter.Eventually.of_forall hs_zero)
      (hFε_dt t (s_fn t))
      (Filter.Eventually.of_forall fun p ↦ hFε_ds p.1 p.2)
      hFs_cont_2d.continuousAt (hFε_s_ne t) hs_cont.continuousAt
  have hs'_cont : Continuous s'_fn := by
    have hnum : Continuous (fun t ↦ -(Fε_t t (s_fn t))) :=
      ((hF0_t_cont.add (continuous_const.mul hGt_cont)).comp (continuous_id.prodMk hs_cont)).neg
    have hden : Continuous (fun t ↦ Fε_s t (s_fn t)) :=
      (hF0_s_cont.add (continuous_const.mul hGs_cont)).comp (continuous_id.prodMk hs_cont)
    exact hnum.div hden hFε_s_ne
  -- Define the perturbed curve `γ₁(t) = Φ(t, s_fn t)` and its derivative `γ₁'(t)`.
  let γ₁ : ℝ → ℝ × ℝ := fun t ↦ Φ (t, s_fn t)
  let γ₁' : ℝ → ℝ × ℝ := fun t ↦
    ((O.γ' t).1 + s'_fn t * nx t + s_fn t * nx' t,
     (O.γ' t).2 + s'_fn t * ny t + s_fn t * ny' t)
  have hγ₁_per : ∀ t, γ₁ (t + O.T) = γ₁ t := fun t ↦ by
    simp only [γ₁, hs_per, hΦ_per]
  have hγ₁_deriv : ∀ t, HasDerivAt γ₁ (γ₁' t) t := fun t ↦ by
    have hx : HasDerivAt (fun u ↦ (O.γ u).1 + s_fn u * nx u)
        ((O.γ' t).1 + s'_fn t * nx t + s_fn t * nx' t) t := by
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (O.hderiv t)).add
        ((hs_deriv t).mul (hnx_deriv t))
      exact h1.congr_deriv (by dsimp; ring)
    have hy : HasDerivAt (fun u ↦ (O.γ u).2 + s_fn u * ny u)
        ((O.γ' t).2 + s'_fn t * ny t + s_fn t * ny' t) t := by
      have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (O.hderiv t)).add
        ((hs_deriv t).mul (hny_deriv t))
      exact h1.congr_deriv (by dsimp; ring)
    exact hx.prodMk hy
  have hγ₁'_cont : Continuous γ₁' :=
    (((continuous_fst.comp O.hcont').add (hs'_cont.mul hnx_cont)).add
      (hs_cont.mul hnx'_cont)).prodMk
    (((continuous_snd.comp O.hcont').add (hs'_cont.mul hny_cont)).add
      (hs_cont.mul hny'_cont))
  -- `C⁰` and `C¹` closeness to `O.γ` within `ρ_all`.
  have hclose0 : ∀ t, |(γ₁ t).1 - (O.γ t).1| < ρ_all ∧ |(γ₁ t).2 - (O.γ t).2| < ρ_all := by
    intro t
    have hMn_pos : 0 < M_n := by linarith
    have hδ'Mn : δ' * M_n ≤ ρ_all / 2 := by
      have h1 : δ' ≤ ρ_all / (2 * M_n) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * M_n)).mp h1
      linarith
    have hnx_bd : |nx t| ≤ M_n :=
      le_trans (hMnx t 0 ⟨by norm_num, by norm_num⟩) (le_max_left _ _)
    have hny_bd : |ny t| ≤ M_n :=
      le_trans (hMny t 0 ⟨by norm_num, by norm_num⟩) (le_max_right _ _)
    constructor
    · have hsub : (γ₁ t).1 - (O.γ t).1 = s_fn t * nx t := by simp [γ₁, Φ]
      rw [hsub, abs_mul]
      have h1 : |s_fn t| * |nx t| ≤ |s_fn t| * M_n := mul_le_mul_of_nonneg_left hnx_bd (abs_nonneg _)
      have h2 : |s_fn t| * M_n < δ' * M_n := mul_lt_mul_of_pos_right (hs_lt' t) hMn_pos
      linarith
    · have hsub : (γ₁ t).2 - (O.γ t).2 = s_fn t * ny t := by simp [γ₁, Φ]
      rw [hsub, abs_mul]
      have h1 : |s_fn t| * |ny t| ≤ |s_fn t| * M_n := mul_le_mul_of_nonneg_left hny_bd (abs_nonneg _)
      have h2 : |s_fn t| * M_n < δ' * M_n := mul_lt_mul_of_pos_right (hs_lt' t) hMn_pos
      linarith
  have hclose1 : ∀ t, |(γ₁' t).1 - (O.γ' t).1| < ρ_all ∧ |(γ₁' t).2 - (O.γ' t).2| < ρ_all := by
    intro t
    have hMn_pos : 0 < M_n := by linarith
    have hMn'_pos : 0 < M_n' := by linarith
    have hs_mem_δt : s_fn t ∈ Set.Icc (-δ_t) δ_t :=
      abs_le.mp (le_of_lt (lt_of_lt_of_le (hs_lt' t) hδ'_le_δt))
    have hs_mem_1 : s_fn t ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (le_of_lt (lt_of_lt_of_le (hs_lt' t) (le_trans hδ'_le_δ hδ_le1)))
    have hF0t_lt : |F0_t (t, s_fn t)| < η_t := by
      have h1 := hδ_Ft t (s_fn t) hs_mem_δt
      rwa [hF0_t_0 t, sub_zero] at h1
    have hFt_lt : |Fε_t t (s_fn t)| < 2 * η_t := by
      have h1 : |Fε_t t (s_fn t)| ≤ |F0_t (t, s_fn t)| + |ε * G_t (t, s_fn t)| := abs_add_le _ _
      have h2 : |ε * G_t (t, s_fn t)| ≤ |ε| * M_Gt := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMGt t (s_fn t) hs_mem_1) (abs_nonneg ε)
      linarith
    have hs'_lt : |s'_fn t| * M_n < ρ_all / 2 := by
      have hden_ge : m_n / 4 ≤ |Fε_s t (s_fn t)| :=
        le_trans (hFε_s_ge t (s_fn t) (Set.Ioo_subset_Icc_self (hs_mem t))) (le_abs_self _)
      have hden_pos : 0 < |Fε_s t (s_fn t)| := lt_of_lt_of_le (by positivity) hden_ge
      have habs_s' : |s'_fn t| = |Fε_t t (s_fn t)| / |Fε_s t (s_fn t)| := by
        simp only [s'_fn, abs_div, abs_neg]
      rw [habs_s', div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      have h1 : |Fε_t t (s_fn t)| * M_n < (2 * η_t) * M_n :=
        mul_lt_mul_of_pos_right hFt_lt hMn_pos
      have h2 : (2 * η_t) * M_n = (m_n / 4) * (ρ_all / 2) := by
        dsimp only [η_t]; field_simp [ne_of_gt hMn_pos]; ring
      have h3 : (m_n / 4) * (ρ_all / 2) ≤ (ρ_all / 2) * |Fε_s t (s_fn t)| := by nlinarith
      linarith
    have hδ'Mn' : δ' * M_n' ≤ ρ_all / 3 := by
      have h1 : δ' ≤ ρ_all / (3 * M_n') :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 3 * M_n')).mp h1
      linarith
    have hnx_bd : |nx t| ≤ M_n :=
      le_trans (hMnx t 0 ⟨by norm_num, by norm_num⟩) (le_max_left _ _)
    have hny_bd : |ny t| ≤ M_n :=
      le_trans (hMny t 0 ⟨by norm_num, by norm_num⟩) (le_max_right _ _)
    have hnx'_bd : |nx' t| ≤ M_n' :=
      le_trans (hMnx' t 0 ⟨by norm_num, by norm_num⟩) (le_max_left _ _)
    have hny'_bd : |ny' t| ≤ M_n' :=
      le_trans (hMny' t 0 ⟨by norm_num, by norm_num⟩) (le_max_right _ _)
    constructor
    · have hsub : (γ₁' t).1 - (O.γ' t).1 = s'_fn t * nx t + s_fn t * nx' t := by dsimp only [γ₁']; ring
      rw [hsub]
      have htri := abs_add_le (s'_fn t * nx t) (s_fn t * nx' t)
      rw [abs_mul, abs_mul] at htri
      have h1 : |s'_fn t| * |nx t| ≤ |s'_fn t| * M_n := mul_le_mul_of_nonneg_left hnx_bd (abs_nonneg _)
      have h2 : |s_fn t| * |nx' t| ≤ |s_fn t| * M_n' := mul_le_mul_of_nonneg_left hnx'_bd (abs_nonneg _)
      have h3 : |s_fn t| * M_n' < δ' * M_n' := mul_lt_mul_of_pos_right (hs_lt' t) hMn'_pos
      linarith
    · have hsub : (γ₁' t).2 - (O.γ' t).2 = s'_fn t * ny t + s_fn t * ny' t := by dsimp only [γ₁']; ring
      rw [hsub]
      have htri := abs_add_le (s'_fn t * ny t) (s_fn t * ny' t)
      rw [abs_mul, abs_mul] at htri
      have h1 : |s'_fn t| * |ny t| ≤ |s'_fn t| * M_n := mul_le_mul_of_nonneg_left hny_bd (abs_nonneg _)
      have h2 : |s_fn t| * |ny' t| ≤ |s_fn t| * M_n' := mul_le_mul_of_nonneg_left hny'_bd (abs_nonneg _)
      have h3 : |s_fn t| * M_n' < δ' * M_n' := mul_lt_mul_of_pos_right (hs_lt' t) hMn'_pos
      linarith
  -- Assemble the `SmoothOval fε`!
  have hγ₁'_ne : ∀ t, γ₁' t ≠ 0 := fun t h0 ↦ by
    obtain ⟨t', ht', heq⟩ := periodic_exists_Icc O.hT hγ'_per t
    have hge : m_v ≤ |(O.γ' t).1| + |(O.γ' t).2| := by
      have : |(O.γ' t).1| + |(O.γ' t).2| = |(O.γ' t').1| + |(O.γ' t').2| := by rw [heq]
      rw [this]; exact ht_v ht'
    have h1 := (hclose1 t).1
    have h2 := (hclose1 t).2
    have hρv : ρ_all ≤ m_v / 3 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [h0] at h1 h2
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg] at h1 h2
    linarith
  have hγ₁_inj : Set.InjOn γ₁ (Set.Ico 0 O.T) := by
    have hρi : ρ_all ≤ ρ_inj := le_trans (min_le_right _ _) (min_le_left _ _)
    exact hρ_inj γ₁ γ₁' hγ₁_per hγ₁_deriv
      (fun t ↦ ⟨lt_of_lt_of_le (hclose0 t).1 hρi, lt_of_lt_of_le (hclose0 t).2 hρi⟩)
      (fun t ↦ ⟨lt_of_lt_of_le (hclose1 t).1 hρi, lt_of_lt_of_le (hclose1 t).2 hρi⟩)
  have hγ₁_grad : ∀ t,
      MvPolynomial.eval ![(γ₁ t).1, (γ₁ t).2] (pderiv 0 fε) ≠ 0 ∨
      MvPolynomial.eval ![(γ₁ t).1, (γ₁ t).2] (pderiv 1 fε) ≠ 0 := fun t ↦ by
    by_contra hboth; push Not at hboth
    have h1 : Fε_s t (s_fn t) = 0 := by
      have h2 : MvPolynomial.eval ![(Φ (t, s_fn t)).1, (Φ (t, s_fn t)).2] (pderiv 0 fε) * nx t +
          MvPolynomial.eval ![(Φ (t, s_fn t)).1, (Φ (t, s_fn t)).2] (pderiv 1 fε) * ny t = Fε_s t (s_fn t) := by
        simp only [fε, Fε_s, F0_s, G_s, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C,
          mul_zero, map_zero, map_mul, eval_C]
        ring
      rw [← h2, show Φ (t, s_fn t) = γ₁ t from rfl, hboth.1, hboth.2]; ring
    exact hFε_s_ne t h1
  have hγ₁_area : ∫ t in (0 : ℝ)..O.T, (γ₁ t).2 * (γ₁' t).1 ≠ 0 := by
    have hρa : ρ_all ≤ ρ_area :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hρa1 : ρ_area ≤ 1 := min_le_left _ _
    have hρa_bd : ρ_area * (O.T * (M_v1 + 1 + M_y)) ≤ |I₀| / 2 := by
      have hpos : 0 < 2 * O.T * (M_v1 + 1 + M_y) :=
        mul_pos (mul_pos two_pos O.hT) (by linarith)
      have h1 : ρ_area ≤ |I₀| / (2 * O.T * (M_v1 + 1 + M_y)) := min_le_right _ _
      have h2 := (le_div_iff₀ hpos).mp h1
      linarith
    have hint1 : IntervalIntegrable (fun t ↦ (γ₁ t).2 * (γ₁' t).1) MeasureTheory.volume 0 O.T :=
      (((continuous_snd.comp (hΦ_cont.comp (continuous_id.prodMk hs_cont))).mul
        (continuous_fst.comp hγ₁'_cont))).intervalIntegrable 0 O.T
    have hint0 : IntervalIntegrable (fun t ↦ (O.γ t).2 * (O.γ' t).1) MeasureTheory.volume 0 O.T :=
      ((continuous_snd.comp hγ_cont).mul (continuous_fst.comp O.hcont')).intervalIntegrable 0 O.T
    have hdiff_le : |(∫ t in (0 : ℝ)..O.T, (γ₁ t).2 * (γ₁' t).1) - I₀| ≤ |I₀| / 2 := by
      rw [← intervalIntegral.integral_sub hint1 hint0]
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs (le_of_lt O.hT)) ?_
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) O.T,
          |(γ₁ t).2 * (γ₁' t).1 - (O.γ t).2 * (O.γ' t).1| ≤ ρ_area * (M_v1 + 1 + M_y) := by
        intro t _
        have hident : (γ₁ t).2 * (γ₁' t).1 - (O.γ t).2 * (O.γ' t).1 =
            ((γ₁ t).2 - (O.γ t).2) * (γ₁' t).1 + (O.γ t).2 * ((γ₁' t).1 - (O.γ' t).1) := by ring
        rw [hident]
        have htri := abs_add_le (((γ₁ t).2 - (O.γ t).2) * (γ₁' t).1)
          ((O.γ t).2 * ((γ₁' t).1 - (O.γ' t).1))
        rw [abs_mul, abs_mul] at htri
        have h1 : |(γ₁ t).2 - (O.γ t).2| ≤ ρ_area := le_of_lt (lt_of_lt_of_le (hclose0 t).2 hρa)
        have h2 : |(γ₁' t).1 - (O.γ' t).1| ≤ ρ_area := le_of_lt (lt_of_lt_of_le (hclose1 t).1 hρa)
        have h3 : |(O.γ t).2| ≤ M_y := hMy t 0 ⟨by norm_num, by norm_num⟩
        have h4 : |(O.γ' t).1| ≤ M_v1 := hMv1 t 0 ⟨by norm_num, by norm_num⟩
        have h5 : |(γ₁' t).1| ≤ M_v1 + 1 := by
          have : (γ₁' t).1 = (O.γ' t).1 + ((γ₁' t).1 - (O.γ' t).1) := by ring
          rw [this]
          linarith [abs_add_le (O.γ' t).1 ((γ₁' t).1 - (O.γ' t).1)]
        nlinarith [abs_nonneg ((γ₁ t).2 - (O.γ t).2), abs_nonneg (γ₁' t).1,
          abs_nonneg (O.γ t).2, abs_nonneg ((γ₁' t).1 - (O.γ' t).1)]
      have hint_abs : IntervalIntegrable (fun t ↦ |(γ₁ t).2 * (γ₁' t).1 - (O.γ t).2 * (O.γ' t).1|)
          MeasureTheory.volume 0 O.T := (hint1.sub hint0).abs
      have hle_int := intervalIntegral.integral_mono_on (le_of_lt O.hT) hint_abs
        intervalIntegrable_const (fun t ht ↦ hpt t ht)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
      linarith
    intro h0
    rw [h0, zero_sub, abs_neg] at hdiff_le
    linarith
  have hγ₁_W : Set.range γ₁ ⊆ W_r := by
    rintro _ ⟨t, rfl⟩
    have hρw : ρ_all ≤ r_W := le_trans (min_le_left _ _) (min_le_right _ _)
    exact hrW_mem t (γ₁ t) (lt_of_lt_of_le (hclose0 t).1 hρw) (lt_of_lt_of_le (hclose0 t).2 hρw)
  have hγ₁_isol : ∀ p ∈ W_r, MvPolynomial.eval ![p.1, p.2] fε = 0 → p ∈ Set.range γ₁ := by
    intro p hpW hp0
    obtain ⟨t, s, hs_lt, rfl⟩ := hWr_surj p hpW
    have hs_eq : s = s_fn t :=
      hs_uniq t s (abs_le.mp (le_of_lt hs_lt)) (s_fn t) (Set.Ioo_subset_Icc_self (hs_mem t))
        hp0 (hs_zero t)
    exact ⟨t, by simp [γ₁, Φ, nx, ny, hs_eq]⟩
  refine ⟨{
    T := O.T
    hT := O.hT
    γ := γ₁
    γ' := γ₁'
    hper := hγ₁_per
    hderiv := hγ₁_deriv
    hcont' := hγ₁'_cont
    hγ'_ne := hγ₁'_ne
    hinj := hγ₁_inj
    hon := fun t ↦ hs_zero t
    hgrad := hγ₁_grad
    harea := hγ₁_area
    W := W_r
    hW_open := hWr_open
    hγW := hγ₁_W
    hW_isol := hγ₁_isol
  }, rfl, fun t ↦ ?_⟩
  have hρr : ρ_all ≤ r := le_trans (min_le_left _ _) (min_le_left _ _)
  exact ⟨lt_of_lt_of_le (hclose0 t).1 hρr, lt_of_lt_of_le (hclose0 t).2 hρr⟩


private lemma continuous_eval_mv2_comp {α : Type*} [TopologicalSpace α]
    (P : MvPolynomial (Fin 2) ℝ) {g₁ g₂ : α → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    Continuous (fun a ↦ MvPolynomial.eval ![g₁ a, g₂ a] P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]; exact hp.mul h₁
    · simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.head_cons]; exact hp.mul h₂

private lemma starShaped_hasDerivAt_r (f : MvPolynomial (Fin 2) ℝ)
    (h h' : ℝ → ℝ) (hh_deriv : ∀ x, HasDerivAt h (h' x) x)
    (x₀ a_x a_y θ r : ℝ) :
    HasDerivAt
      (fun u ↦ MvPolynomial.eval ![x₀ + u * a_x * Real.cos θ,
        h (x₀ + u * a_x * Real.cos θ) + u * a_y * Real.sin θ] f)
      (MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
          h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] (pderiv 0 f) *
          (a_x * Real.cos θ) +
        MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
          h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] (pderiv 1 f) *
          (h' (x₀ + r * a_x * Real.cos θ) * (a_x * Real.cos θ) + a_y * Real.sin θ)) r := by
  have hx : HasDerivAt (fun u ↦ x₀ + u * a_x * Real.cos θ) (a_x * Real.cos θ) r := by
    have h1 := (hasDerivAt_const r x₀).add (((hasDerivAt_id r).mul_const a_x).mul_const (Real.cos θ))
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      simp only [Pi.add_apply, id_eq])).congr_deriv (by ring)
  have hy : HasDerivAt (fun u ↦ h (x₀ + u * a_x * Real.cos θ) + u * a_y * Real.sin θ)
      (h' (x₀ + r * a_x * Real.cos θ) * (a_x * Real.cos θ) + a_y * Real.sin θ) r := by
    have h1 := ((hh_deriv (x₀ + r * a_x * Real.cos θ)).comp r hx).add
      (((hasDerivAt_id r).mul_const a_y).mul_const (Real.sin θ))
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      simp only [Pi.add_apply, Function.comp_apply, id_eq])).congr_deriv (by ring)
  exact hasDerivAt_eval_mv2 f hx hy

private lemma starShaped_hasDerivAt_θ (f : MvPolynomial (Fin 2) ℝ)
    (h h' : ℝ → ℝ) (hh_deriv : ∀ x, HasDerivAt h (h' x) x)
    (x₀ a_x a_y θ r : ℝ) :
    HasDerivAt
      (fun u ↦ MvPolynomial.eval ![x₀ + r * a_x * Real.cos u,
        h (x₀ + r * a_x * Real.cos u) + r * a_y * Real.sin u] f)
      (MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
          h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] (pderiv 0 f) *
          (-r * a_x * Real.sin θ) +
        MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
          h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] (pderiv 1 f) *
          (h' (x₀ + r * a_x * Real.cos θ) * (-r * a_x * Real.sin θ) + r * a_y * Real.cos θ)) θ := by
  have hx : HasDerivAt (fun u ↦ x₀ + r * a_x * Real.cos u) (-r * a_x * Real.sin θ) θ := by
    have h1 := (hasDerivAt_const θ x₀).add ((Real.hasDerivAt_cos θ).const_mul (r * a_x))
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      simp only [Pi.add_apply])).congr_deriv (by ring)
  have hy : HasDerivAt (fun u ↦ h (x₀ + r * a_x * Real.cos u) + r * a_y * Real.sin u)
      (h' (x₀ + r * a_x * Real.cos θ) * (-r * a_x * Real.sin θ) + r * a_y * Real.cos θ) θ := by
    have h1 := ((hh_deriv (x₀ + r * a_x * Real.cos θ)).comp θ hx).add
      ((Real.hasDerivAt_sin θ).const_mul (r * a_y))
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      simp only [Pi.add_apply, Function.comp_apply])).congr_deriv (by ring)
  exact hasDerivAt_eval_mv2 f hx hy

private lemma starShaped_continuous_pair (h : ℝ → ℝ) (hh_cont : Continuous h) (x₀ a_x a_y : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      (x₀ + p.2 * a_x * Real.cos p.1,
       h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1)) := by
  have hx : Continuous (fun p : ℝ × ℝ ↦ x₀ + p.2 * a_x * Real.cos p.1) := by fun_prop
  have hy : Continuous (fun p : ℝ × ℝ ↦
      h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1) :=
    (hh_cont.comp hx).add (by fun_prop)
  exact hx.prodMk hy

private lemma starShaped_continuous_dr (f : MvPolynomial (Fin 2) ℝ)
    (h h' : ℝ → ℝ) (hh_cont : Continuous h) (hh'_cont : Continuous h') (x₀ a_x a_y : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
        h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 0 f) *
        (a_x * Real.cos p.1) +
      MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
        h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 1 f) *
        (h' (x₀ + p.2 * a_x * Real.cos p.1) * (a_x * Real.cos p.1) + a_y * Real.sin p.1)) := by
  have hx : Continuous (fun p : ℝ × ℝ ↦ x₀ + p.2 * a_x * Real.cos p.1) := by fun_prop
  have hy : Continuous (fun p : ℝ × ℝ ↦
      h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1) :=
    (hh_cont.comp hx).add (by fun_prop)
  have hf0 : Continuous (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
      h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 0 f)) :=
    continuous_eval_mv2_comp (pderiv 0 f) hx hy
  have hf1 : Continuous (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
      h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 1 f)) :=
    continuous_eval_mv2_comp (pderiv 1 f) hx hy
  have hh'x : Continuous (fun p : ℝ × ℝ ↦ h' (x₀ + p.2 * a_x * Real.cos p.1)) := hh'_cont.comp hx
  fun_prop

private lemma starShaped_continuous_dθ (f : MvPolynomial (Fin 2) ℝ)
    (h h' : ℝ → ℝ) (hh_cont : Continuous h) (hh'_cont : Continuous h') (x₀ a_x a_y : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
        h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 0 f) *
        (-p.2 * a_x * Real.sin p.1) +
      MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
        h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 1 f) *
        (h' (x₀ + p.2 * a_x * Real.cos p.1) * (-p.2 * a_x * Real.sin p.1) +
          p.2 * a_y * Real.cos p.1)) := by
  have hx : Continuous (fun p : ℝ × ℝ ↦ x₀ + p.2 * a_x * Real.cos p.1) := by fun_prop
  have hy : Continuous (fun p : ℝ × ℝ ↦
      h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1) :=
    (hh_cont.comp hx).add (by fun_prop)
  have hf0 : Continuous (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
      h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 0 f)) :=
    continuous_eval_mv2_comp (pderiv 0 f) hx hy
  have hf1 : Continuous (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
      h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 1 f)) :=
    continuous_eval_mv2_comp (pderiv 1 f) hx hy
  have hh'x : Continuous (fun p : ℝ × ℝ ↦ h' (x₀ + p.2 * a_x * Real.cos p.1)) := hh'_cont.comp hx
  fun_prop

set_option maxHeartbeats 800000 in
-- implicit radius proof involves large polynomial partial-derivative terms
/-- Implicit radius function `r_fn(θ) ∈ (r_min, R)` for a star-shaped annular level set. -/
private lemma exists_starShaped_radius (f : MvPolynomial (Fin 2) ℝ)
    (h h' : ℝ → ℝ) (hh_deriv : ∀ x, HasDerivAt h (h' x) x) (hh'_cont : Continuous h')
    (x₀ a_x a_y r_min R c : ℝ) (hr_min : 0 < r_min) (hR : r_min < R) (hc : 0 < c)
    (hneg : ∀ θ : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) r_min,
      MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
        h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] f < 0)
    (hpos : ∀ θ : ℝ,
      0 < MvPolynomial.eval ![x₀ + R * a_x * Real.cos θ,
        h (x₀ + R * a_x * Real.cos θ) + R * a_y * Real.sin θ] f)
    (hderiv_ge : ∀ θ : ℝ, ∀ r ∈ Set.Icc r_min R,
      c ≤ MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
            h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] (pderiv 0 f) *
            (a_x * Real.cos θ) +
          MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
            h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] (pderiv 1 f) *
            (h' (x₀ + r * a_x * Real.cos θ) * (a_x * Real.cos θ) + a_y * Real.sin θ)) :
    ∃ r_fn r'_fn : ℝ → ℝ,
      (∀ θ, r_fn θ ∈ Set.Ioo r_min R) ∧
      (∀ θ, MvPolynomial.eval ![x₀ + r_fn θ * a_x * Real.cos θ,
        h (x₀ + r_fn θ * a_x * Real.cos θ) + r_fn θ * a_y * Real.sin θ] f = 0) ∧
      (∀ θ, ∀ r₁ ∈ Set.Icc r_min R, ∀ r₂ ∈ Set.Icc r_min R,
        MvPolynomial.eval ![x₀ + r₁ * a_x * Real.cos θ,
          h (x₀ + r₁ * a_x * Real.cos θ) + r₁ * a_y * Real.sin θ] f = 0 →
        MvPolynomial.eval ![x₀ + r₂ * a_x * Real.cos θ,
          h (x₀ + r₂ * a_x * Real.cos θ) + r₂ * a_y * Real.sin θ] f = 0 → r₁ = r₂) ∧
      (∀ θ, r_fn (θ + 2 * Real.pi) = r_fn θ) ∧
      Continuous r_fn ∧
      (∀ θ, HasDerivAt r_fn (r'_fn θ) θ) ∧
      Continuous r'_fn := by
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ (hh_deriv x).continuousAt
  have hΨ_cont := starShaped_continuous_pair h hh_cont x₀ a_x a_y
  have hφ_r_cont := starShaped_continuous_dr f h h' hh_cont hh'_cont x₀ a_x a_y
  have hφ_θ_cont := starShaped_continuous_dθ f h h' hh_cont hh'_cont x₀ a_x a_y
  have hmvt : ∀ θ, ∀ r₁ ∈ Set.Icc r_min R, ∀ r₂ ∈ Set.Icc r_min R,
      c * |r₁ - r₂| ≤
        |MvPolynomial.eval ![x₀ + r₁ * a_x * Real.cos θ,
            h (x₀ + r₁ * a_x * Real.cos θ) + r₁ * a_y * Real.sin θ] f -
         MvPolynomial.eval ![x₀ + r₂ * a_x * Real.cos θ,
            h (x₀ + r₂ * a_x * Real.cos θ) + r₂ * a_y * Real.sin θ] f| := by
    intro θ r₁ hr₁ r₂ hr₂
    have hcont : ContinuousOn
        (fun u ↦ MvPolynomial.eval ![x₀ + u * a_x * Real.cos θ,
          h (x₀ + u * a_x * Real.cos θ) + u * a_y * Real.sin θ] f) (Set.Icc r_min R) :=
      fun u _ ↦ (starShaped_hasDerivAt_r f h h' hh_deriv x₀ a_x a_y θ u).continuousAt.continuousWithinAt
    by_cases heq : r₁ = r₂
    · simp [heq]
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hsub : Set.Icc r₁ r₂ ⊆ Set.Icc r_min R :=
          fun u hu ↦ ⟨le_trans hr₁.1 hu.1, le_trans hu.2 hr₂.2⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope _ _ hlt (hcont.mono hsub)
          (fun u _ ↦ starShaped_hasDerivAt_r f h h' hh_deriv x₀ a_x a_y θ u)
        have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hξ_eq
        have hge := hderiv_ge θ ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have habs : |MvPolynomial.eval ![x₀ + r₁ * a_x * Real.cos θ,
              h (x₀ + r₁ * a_x * Real.cos θ) + r₁ * a_y * Real.sin θ] f -
            MvPolynomial.eval ![x₀ + r₂ * a_x * Real.cos θ,
              h (x₀ + r₂ * a_x * Real.cos θ) + r₂ * a_y * Real.sin θ] f| =
            |MvPolynomial.eval ![x₀ + ξ * a_x * Real.cos θ,
                h (x₀ + ξ * a_x * Real.cos θ) + ξ * a_y * Real.sin θ] (pderiv 0 f) *
                (a_x * Real.cos θ) +
              MvPolynomial.eval ![x₀ + ξ * a_x * Real.cos θ,
                h (x₀ + ξ * a_x * Real.cos θ) + ξ * a_y * Real.sin θ] (pderiv 1 f) *
                (h' (x₀ + ξ * a_x * Real.cos θ) * (a_x * Real.cos θ) + a_y * Real.sin θ)| *
            |r₁ - r₂| := by
          rw [abs_sub_comm (MvPolynomial.eval _ f), abs_sub_comm r₁, ← abs_mul, hmul]
        rw [habs]; exact mul_le_mul_of_nonneg_right (le_trans hge (le_abs_self _)) (abs_nonneg _)
      · have hsub : Set.Icc r₂ r₁ ⊆ Set.Icc r_min R :=
          fun u hu ↦ ⟨le_trans hr₂.1 hu.1, le_trans hu.2 hr₁.2⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope _ _ hgt (hcont.mono hsub)
          (fun u _ ↦ starShaped_hasDerivAt_r f h h' hh_deriv x₀ a_x a_y θ u)
        have hmul := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp hξ_eq
        have hge := hderiv_ge θ ξ (hsub (Set.Ioo_subset_Icc_self hξ))
        have habs : |MvPolynomial.eval ![x₀ + r₁ * a_x * Real.cos θ,
              h (x₀ + r₁ * a_x * Real.cos θ) + r₁ * a_y * Real.sin θ] f -
            MvPolynomial.eval ![x₀ + r₂ * a_x * Real.cos θ,
              h (x₀ + r₂ * a_x * Real.cos θ) + r₂ * a_y * Real.sin θ] f| =
            |MvPolynomial.eval ![x₀ + ξ * a_x * Real.cos θ,
                h (x₀ + ξ * a_x * Real.cos θ) + ξ * a_y * Real.sin θ] (pderiv 0 f) *
                (a_x * Real.cos θ) +
              MvPolynomial.eval ![x₀ + ξ * a_x * Real.cos θ,
                h (x₀ + ξ * a_x * Real.cos θ) + ξ * a_y * Real.sin θ] (pderiv 1 f) *
                (h' (x₀ + ξ * a_x * Real.cos θ) * (a_x * Real.cos θ) + a_y * Real.sin θ)| *
            |r₁ - r₂| := by
          rw [← abs_mul, hmul]
        rw [habs]; exact mul_le_mul_of_nonneg_right (le_trans hge (le_abs_self _)) (abs_nonneg _)
  have hex_r : ∀ θ : ℝ, ∃ r ∈ Set.Ioo r_min R,
      MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
        h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] f = 0 := by
    intro θ
    have hcont : ContinuousOn
        (fun u ↦ MvPolynomial.eval ![x₀ + u * a_x * Real.cos θ,
          h (x₀ + u * a_x * Real.cos θ) + u * a_y * Real.sin θ] f) (Set.Icc r_min R) :=
      fun u _ ↦ (starShaped_hasDerivAt_r f h h' hh_deriv x₀ a_x a_y θ u).continuousAt.continuousWithinAt
    have h1 := hneg θ r_min ⟨le_of_lt hr_min, le_rfl⟩
    have h2 := hpos θ
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc (le_of_lt hR) hcont ⟨le_of_lt h1, le_of_lt h2⟩
    have hr_ne1 : r ≠ r_min := fun hEq ↦ by rw [hEq] at hr0; linarith
    have hr_ne2 : r ≠ R := fun hEq ↦ by rw [hEq] at hr0; linarith
    exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 hr_ne1.symm, lt_of_le_of_ne hr_mem.2 hr_ne2⟩, hr0⟩
  choose r_fn hr_mem hr_zero using hex_r
  have hr_uniq : ∀ θ, ∀ r₁ ∈ Set.Icc r_min R, ∀ r₂ ∈ Set.Icc r_min R,
      MvPolynomial.eval ![x₀ + r₁ * a_x * Real.cos θ,
        h (x₀ + r₁ * a_x * Real.cos θ) + r₁ * a_y * Real.sin θ] f = 0 →
      MvPolynomial.eval ![x₀ + r₂ * a_x * Real.cos θ,
        h (x₀ + r₂ * a_x * Real.cos θ) + r₂ * a_y * Real.sin θ] f = 0 → r₁ = r₂ := by
    intro θ r₁ hr₁ r₂ hr₂ h1 h2
    have hle := hmvt θ r₁ hr₁ r₂ hr₂
    rw [h1, h2, sub_self, abs_zero] at hle
    have habs0 : |r₁ - r₂| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
    linarith [abs_eq_zero.mp habs0]
  have hr_per : ∀ θ, r_fn (θ + 2 * Real.pi) = r_fn θ := fun θ ↦ by
    refine hr_uniq θ (r_fn (θ + 2 * Real.pi)) (Set.Ioo_subset_Icc_self (hr_mem _))
      (r_fn θ) (Set.Ioo_subset_Icc_self (hr_mem _)) ?_ (hr_zero θ)
    have h1 := hr_zero (θ + 2 * Real.pi)
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi] at h1
    exact h1
  have hr_cont : Continuous r_fn := by
    rw [Metric.continuous_iff]
    intro θ₀ η hη
    have hxt : Continuous (fun θ ↦ x₀ + r_fn θ₀ * a_x * Real.cos θ) := by fun_prop
    have hyt : Continuous (fun θ ↦
        h (x₀ + r_fn θ₀ * a_x * Real.cos θ) + r_fn θ₀ * a_y * Real.sin θ) :=
      (hh_cont.comp hxt).add (by fun_prop)
    have hφt : Continuous (fun θ ↦ MvPolynomial.eval ![x₀ + r_fn θ₀ * a_x * Real.cos θ,
        h (x₀ + r_fn θ₀ * a_x * Real.cos θ) + r_fn θ₀ * a_y * Real.sin θ] f) :=
      continuous_eval_mv2_comp f hxt hyt
    obtain ⟨δ_c, hδ_c, hFc⟩ := Metric.continuous_iff.mp hφt θ₀ (c * η) (by positivity)
    refine ⟨δ_c, hδ_c, fun θ hθ ↦ ?_⟩
    have h1 : |MvPolynomial.eval ![x₀ + r_fn θ₀ * a_x * Real.cos θ,
        h (x₀ + r_fn θ₀ * a_x * Real.cos θ) + r_fn θ₀ * a_y * Real.sin θ] f| < c * η := by
      have h2 := hFc θ hθ; rw [Real.dist_eq, hr_zero θ₀, sub_zero] at h2; exact h2
    have h2 := hmvt θ (r_fn θ) (Set.Ioo_subset_Icc_self (hr_mem θ))
      (r_fn θ₀) (Set.Ioo_subset_Icc_self (hr_mem θ₀))
    rw [hr_zero θ, zero_sub, abs_neg] at h2
    rw [Real.dist_eq]; nlinarith
  let r'_fn : ℝ → ℝ := fun θ ↦
    -(MvPolynomial.eval ![x₀ + r_fn θ * a_x * Real.cos θ,
          h (x₀ + r_fn θ * a_x * Real.cos θ) + r_fn θ * a_y * Real.sin θ] (pderiv 0 f) *
          (-r_fn θ * a_x * Real.sin θ) +
        MvPolynomial.eval ![x₀ + r_fn θ * a_x * Real.cos θ,
          h (x₀ + r_fn θ * a_x * Real.cos θ) + r_fn θ * a_y * Real.sin θ] (pderiv 1 f) *
          (h' (x₀ + r_fn θ * a_x * Real.cos θ) * (-r_fn θ * a_x * Real.sin θ) +
            r_fn θ * a_y * Real.cos θ)) /
      (MvPolynomial.eval ![x₀ + r_fn θ * a_x * Real.cos θ,
          h (x₀ + r_fn θ * a_x * Real.cos θ) + r_fn θ * a_y * Real.sin θ] (pderiv 0 f) *
          (a_x * Real.cos θ) +
        MvPolynomial.eval ![x₀ + r_fn θ * a_x * Real.cos θ,
          h (x₀ + r_fn θ * a_x * Real.cos θ) + r_fn θ * a_y * Real.sin θ] (pderiv 1 f) *
          (h' (x₀ + r_fn θ * a_x * Real.cos θ) * (a_x * Real.cos θ) + a_y * Real.sin θ))
  have hφ_r_ne : ∀ θ,
      MvPolynomial.eval ![x₀ + r_fn θ * a_x * Real.cos θ,
          h (x₀ + r_fn θ * a_x * Real.cos θ) + r_fn θ * a_y * Real.sin θ] (pderiv 0 f) *
          (a_x * Real.cos θ) +
        MvPolynomial.eval ![x₀ + r_fn θ * a_x * Real.cos θ,
          h (x₀ + r_fn θ * a_x * Real.cos θ) + r_fn θ * a_y * Real.sin θ] (pderiv 1 f) *
          (h' (x₀ + r_fn θ * a_x * Real.cos θ) * (a_x * Real.cos θ) + a_y * Real.sin θ) ≠ 0 :=
    fun θ ↦ ne_of_gt (lt_of_lt_of_le hc (hderiv_ge θ (r_fn θ) (Set.Ioo_subset_Icc_self (hr_mem θ))))
  have hr_deriv : ∀ θ, HasDerivAt r_fn (r'_fn θ) θ := fun θ ↦
    hasDerivAt_implicit_1d
      (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
        h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] f)
      (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
          h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 0 f) *
          (-p.2 * a_x * Real.sin p.1) +
        MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
          h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 1 f) *
          (h' (x₀ + p.2 * a_x * Real.cos p.1) * (-p.2 * a_x * Real.sin p.1) +
            p.2 * a_y * Real.cos p.1))
      (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
          h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 0 f) *
          (a_x * Real.cos p.1) +
        MvPolynomial.eval ![x₀ + p.2 * a_x * Real.cos p.1,
          h (x₀ + p.2 * a_x * Real.cos p.1) + p.2 * a_y * Real.sin p.1] (pderiv 1 f) *
          (h' (x₀ + p.2 * a_x * Real.cos p.1) * (a_x * Real.cos p.1) + a_y * Real.sin p.1))
      r_fn θ
      (Filter.Eventually.of_forall hr_zero)
      (starShaped_hasDerivAt_θ f h h' hh_deriv x₀ a_x a_y θ (r_fn θ))
      (Filter.Eventually.of_forall fun p ↦ starShaped_hasDerivAt_r f h h' hh_deriv x₀ a_x a_y p.1 p.2)
      hφ_r_cont.continuousAt (hφ_r_ne θ) hr_cont.continuousAt
  have hr'_cont : Continuous r'_fn :=
    ((hφ_θ_cont.comp (continuous_id.prodMk hr_cont)).neg).div
      (hφ_r_cont.comp (continuous_id.prodMk hr_cont)) hφ_r_ne
  exact ⟨r_fn, r'_fn, hr_mem, hr_zero, hr_uniq, hr_per, hr_cont, hr_deriv, hr'_cont⟩

set_option maxHeartbeats 800000 in
/-- **Star-Shaped Annular Level Set → `SmoothOval`**:
Given a polynomial `f : MvPolynomial (Fin 2) ℝ`, a `C¹` centerline `h : ℝ → ℝ`, a center `x₀`,
semi-axes `a_x, a_y > 0`, and radii `0 < r_min < R`, consider the sheared polar map
`Ψ(r, θ) = (x₀ + r * a_x * cos θ, h (x₀ + r * a_x * cos θ) + r * a_y * sin θ)`.
If `f(Ψ(r, θ)) < 0` on `[0, r_min]`, `f(Ψ(R, θ)) > 0`, and `∂/∂r [f(Ψ(r, θ))] ≥ c > 0` on
`[r_min, R]` for all `θ`, then `{f = 0}` inside the open sheared ellipse `r < R` is a single
`SmoothOval f` with period `2π` and isolating neighborhood `W = {p | r(p) < R}`. -/
lemma smoothOval_of_starShaped_annulus (f : MvPolynomial (Fin 2) ℝ)
    (h h' : ℝ → ℝ) (hh_deriv : ∀ x, HasDerivAt h (h' x) x) (hh'_cont : Continuous h')
    (x₀ a_x a_y r_min R c : ℝ) (hax : 0 < a_x) (hay : 0 < a_y)
    (hr_min : 0 < r_min) (hR : r_min < R) (hc : 0 < c)
    (hneg : ∀ θ : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) r_min,
      MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
        h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] f < 0)
    (hpos : ∀ θ : ℝ,
      0 < MvPolynomial.eval ![x₀ + R * a_x * Real.cos θ,
        h (x₀ + R * a_x * Real.cos θ) + R * a_y * Real.sin θ] f)
    (hderiv_ge : ∀ θ : ℝ, ∀ r ∈ Set.Icc r_min R,
      c ≤ MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
            h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] (pderiv 0 f) *
            (a_x * Real.cos θ) +
          MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
            h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] (pderiv 1 f) *
            (h' (x₀ + r * a_x * Real.cos θ) * (a_x * Real.cos θ) + a_y * Real.sin θ)) :
    ∃ O : SmoothOval f,
      O.T = 2 * Real.pi ∧
      O.W = {p : ℝ × ℝ | ((p.1 - x₀) / a_x) ^ 2 + ((p.2 - h p.1) / a_y) ^ 2 < R ^ 2} ∧
      ∀ θ : ℝ, ∃ r ∈ Set.Ioo r_min R,
        O.γ θ = (x₀ + r * a_x * Real.cos θ,
          h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ) := by
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ (hh_deriv x).continuousAt
  obtain ⟨r_fn, r'_fn, hr_mem, hr_zero, hr_uniq, hr_per, hr_cont, hr_deriv, hr'_cont⟩ :=
    exists_starShaped_radius f h h' hh_deriv hh'_cont x₀ a_x a_y r_min R c hr_min hR hc
      hneg hpos hderiv_ge
  let Ψ : ℝ → ℝ → ℝ × ℝ := fun θ r ↦
    (x₀ + r * a_x * Real.cos θ, h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ)
  let γ : ℝ → ℝ × ℝ := fun θ ↦ Ψ θ (r_fn θ)
  let x_fn : ℝ → ℝ := fun θ ↦ x₀ + r_fn θ * a_x * Real.cos θ
  let x'_fn : ℝ → ℝ := fun θ ↦ r'_fn θ * a_x * Real.cos θ - r_fn θ * a_x * Real.sin θ
  let y'_fn : ℝ → ℝ := fun θ ↦
    h' (x_fn θ) * x'_fn θ + r'_fn θ * a_y * Real.sin θ + r_fn θ * a_y * Real.cos θ
  let γ' : ℝ → ℝ × ℝ := fun θ ↦ (x'_fn θ, y'_fn θ)
  have hx_deriv : ∀ θ, HasDerivAt x_fn (x'_fn θ) θ := fun θ ↦ by
    have h1 := (((hr_deriv θ).mul_const a_x).mul (Real.hasDerivAt_cos θ)).const_add x₀
    exact h1.congr_deriv (by simp only [x'_fn]; ring)
  have hγ_deriv : ∀ θ, HasDerivAt γ (γ' θ) θ := fun θ ↦ by
    have hy : HasDerivAt (fun u ↦ h (x_fn u) + r_fn u * a_y * Real.sin u) (y'_fn θ) θ := by
      have h1 := ((hh_deriv (x_fn θ)).comp θ (hx_deriv θ)).add
        (((hr_deriv θ).mul_const a_y).mul (Real.hasDerivAt_sin θ))
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply])).congr_deriv (by simp only [y'_fn]; ring)
    exact (hx_deriv θ).prodMk hy
  have hx_cont : Continuous x_fn :=
    continuous_const.add ((hr_cont.mul continuous_const).mul Real.continuous_cos)
  have hx'_cont : Continuous x'_fn :=
    ((hr'_cont.mul continuous_const).mul Real.continuous_cos).sub
      ((hr_cont.mul continuous_const).mul Real.continuous_sin)
  have hγ'_cont : Continuous γ' :=
    hx'_cont.prodMk
      ((((hh'_cont.comp hx_cont).mul hx'_cont).add
        ((hr'_cont.mul continuous_const).mul Real.continuous_sin)).add
        ((hr_cont.mul continuous_const).mul Real.continuous_cos))
  have hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ := fun θ ↦ by
    simp [γ, Ψ, hr_per, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hγ'_ne : ∀ θ, γ' θ ≠ 0 := fun θ h0 ↦ by
    have h1 : x'_fn θ = 0 := congr_arg Prod.fst h0
    have h2 : y'_fn θ = 0 := congr_arg Prod.snd h0
    have h3 : r'_fn θ * a_y * Real.sin θ + r_fn θ * a_y * Real.cos θ = 0 := by
      dsimp only [y'_fn] at h2; rw [h1, mul_zero, zero_add] at h2; exact h2
    have h4 : r'_fn θ * Real.cos θ - r_fn θ * Real.sin θ = 0 := by
      dsimp only [x'_fn] at h1
      have : a_x * (r'_fn θ * Real.cos θ - r_fn θ * Real.sin θ) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hax)
    have h5 : r'_fn θ * Real.sin θ + r_fn θ * Real.cos θ = 0 := by
      have : a_y * (r'_fn θ * Real.sin θ + r_fn θ * Real.cos θ) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hay)
    have hr0 : r_fn θ = 0 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      linear_combination Real.cos θ * h5 - Real.sin θ * h4 - r_fn θ * hcs
    linarith [(hr_mem θ).1]
  have hγ_inj : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hx_eq : x_fn θ₁ = x_fn θ₂ := congr_arg Prod.fst heq
    have hy_eq : h (x_fn θ₁) + r_fn θ₁ * a_y * Real.sin θ₁ =
        h (x_fn θ₂) + r_fn θ₂ * a_y * Real.sin θ₂ := congr_arg Prod.snd heq
    have hc_eq : r_fn θ₁ * Real.cos θ₁ = r_fn θ₂ * Real.cos θ₂ := by
      have : a_x * (r_fn θ₁ * Real.cos θ₁ - r_fn θ₂ * Real.cos θ₂) = 0 := by
        dsimp only [x_fn] at hx_eq; linarith
      linarith [(mul_eq_zero.mp this).resolve_left (ne_of_gt hax)]
    have hs_eq : r_fn θ₁ * Real.sin θ₁ = r_fn θ₂ * Real.sin θ₂ := by
      rw [hx_eq] at hy_eq
      have : a_y * (r_fn θ₁ * Real.sin θ₁ - r_fn θ₂ * Real.sin θ₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left (ne_of_gt hay)]
    have hr_sq : r_fn θ₁ ^ 2 = r_fn θ₂ ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ₁
      have h2 := Real.cos_sq_add_sin_sq θ₂
      linear_combination (r_fn θ₁ * Real.cos θ₁ + r_fn θ₂ * Real.cos θ₂) * hc_eq +
        (r_fn θ₁ * Real.sin θ₁ + r_fn θ₂ * Real.sin θ₂) * hs_eq -
        r_fn θ₁ ^ 2 * h1 + r_fn θ₂ ^ 2 * h2
    have hr1_pos : 0 < r_fn θ₁ := lt_trans hr_min (hr_mem θ₁).1
    have hr2_pos : 0 < r_fn θ₂ := lt_trans hr_min (hr_mem θ₂).1
    have hr_eq : r_fn θ₁ = r_fn θ₂ := by nlinarith
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by rw [hr_eq] at hc_eq; exact mul_left_cancel₀ (ne_of_gt hr2_pos) hc_eq
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by rw [hr_eq] at hs_eq; exact mul_left_cancel₀ (ne_of_gt hr2_pos) hs_eq
    have hsub : Real.cos (θ₁ - θ₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin]; simpa [sq] using Real.cos_sq_add_sin_sq θ₂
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
    have hge := hderiv_ge θ (r_fn θ) (Set.Ioo_subset_Icc_self (hr_mem θ))
    change MvPolynomial.eval ![x₀ + r_fn θ * a_x * Real.cos θ,
      h (x₀ + r_fn θ * a_x * Real.cos θ) + r_fn θ * a_y * Real.sin θ] (pderiv 0 f) = 0 ∧
      MvPolynomial.eval ![x₀ + r_fn θ * a_x * Real.cos θ,
      h (x₀ + r_fn θ * a_x * Real.cos θ) + r_fn θ * a_y * Real.sin θ] (pderiv 1 f) = 0 at hboth
    rw [hboth.1, hboth.2] at hge; linarith
  -- Signed area: `∫₀^{2π} y(θ) x'(θ) dθ = -(a_x * a_y / 2) * ∫₀^{2π} r(θ)² dθ < 0`.
  have hγ_area : ∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ).2 * (γ' θ).1 ≠ 0 := by
    let H : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, h t
    have hH_deriv : ∀ u, HasDerivAt H (h u) u := fun u ↦
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 u)
        (hh_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds u)) hh_cont.continuousAt
    let F_ant : ℝ → ℝ := fun θ ↦ H (x_fn θ) + (a_x * a_y / 2) * r_fn θ ^ 2 * Real.sin θ * Real.cos θ
    have hF_deriv : ∀ θ, HasDerivAt F_ant
        ((γ θ).2 * (γ' θ).1 + (a_x * a_y / 2) * r_fn θ ^ 2) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun u ↦ H (x_fn u)) (h (x_fn θ) * x'_fn θ) θ :=
        (hH_deriv (x_fn θ)).comp θ (hx_deriv θ)
      have h2 : HasDerivAt (fun u ↦ (a_x * a_y / 2) * r_fn u ^ 2 * Real.sin u * Real.cos u)
          ((a_x * a_y / 2) * (2 * r_fn θ * r'_fn θ * Real.sin θ * Real.cos θ +
            r_fn θ ^ 2 * Real.cos θ * Real.cos θ - r_fn θ ^ 2 * Real.sin θ * Real.sin θ)) θ := by
        have hr2 : HasDerivAt (fun u ↦ (a_x * a_y / 2) * r_fn u ^ 2)
            ((a_x * a_y / 2) * (2 * r_fn θ * r'_fn θ)) θ :=
          (((hr_deriv θ).pow 2).const_mul (a_x * a_y / 2)).congr_deriv (by ring)
        have hsc : HasDerivAt (fun u ↦ Real.sin u * Real.cos u)
            (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ) θ :=
          ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).congr_deriv (by ring)
        exact ((hr2.mul hsc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          simp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by
        have hcs := Real.cos_sq_add_sin_sq θ
        dsimp only [γ, Ψ, γ', x_fn, x'_fn]
        linear_combination (a_x * a_y / 2 * r_fn θ ^ 2) * hcs)
    have hint1 : IntervalIntegrable (fun θ ↦ (γ θ).2 * (γ' θ).1) MeasureTheory.volume 0 (2 * Real.pi) :=
      (((hh_cont.comp hx_cont).add ((hr_cont.mul continuous_const).mul Real.continuous_sin)).mul
        hx'_cont).intervalIntegrable 0 (2 * Real.pi)
    have hint2 : IntervalIntegrable (fun θ ↦ (a_x * a_y / 2) * r_fn θ ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hr_cont.pow 2)).intervalIntegrable 0 (2 * Real.pi)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hF_deriv θ) (hint1.add hint2)
    have hF_per : F_ant (2 * Real.pi) = F_ant 0 := by
      have hx2 : x_fn (2 * Real.pi) = x_fn 0 := by
        have := hr_per 0; simp only [zero_add] at this
        simp [x_fn, this, Real.cos_two_pi, Real.cos_zero]
      simp [F_ant, hx2, Real.sin_two_pi, Real.sin_zero]
    rw [hF_per, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
    have hpos_int : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), (a_x * a_y / 2) * r_fn θ ^ 2 := by
      have hle := intervalIntegral.integral_mono_on (le_of_lt Real.two_pi_pos)
        intervalIntegrable_const hint2 (fun θ _ ↦ show (a_x * a_y / 2) * r_min ^ 2 ≤
          (a_x * a_y / 2) * r_fn θ ^ 2 by
            have h1 := (hr_mem θ).1
            have h2 : r_min ^ 2 ≤ r_fn θ ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left h2 (by positivity))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      have hstrict : 0 < 2 * Real.pi * ((a_x * a_y / 2) * r_min ^ 2) := by
        have := Real.two_pi_pos; positivity
      linarith
    linarith
  -- Isolating open neighborhood `W`.
  let W : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | ((p.1 - x₀) / a_x) ^ 2 + ((p.2 - h p.1) / a_y) ^ 2 < R ^ 2}
  have hW_open : IsOpen W :=
    isOpen_lt ((((continuous_fst.sub continuous_const).div_const a_x).pow 2).add
      (((continuous_snd.sub (hh_cont.comp continuous_fst)).div_const a_y).pow 2)) continuous_const
  have hγ_W : Set.range γ ⊆ W := by
    rintro _ ⟨θ, rfl⟩
    show (((γ θ).1 - x₀) / a_x) ^ 2 + (((γ θ).2 - h (γ θ).1) / a_y) ^ 2 < R ^ 2
    have h1 : ((γ θ).1 - x₀) / a_x = r_fn θ * Real.cos θ := by
      dsimp only [γ, Ψ]; field_simp [ne_of_gt hax]; ring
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
    let u : ℝ := (p.1 - x₀) / a_x
    let v : ℝ := (p.2 - h p.1) / a_y
    let r : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hr_lt_R : r < R := by
      have hsq : r ^ 2 < R ^ 2 := by rw [hr_sq]; exact hpW
      nlinarith [lt_trans hr_min hR]
    by_cases hr_le : r ≤ r_min
    · exfalso
      by_cases hr0 : r = 0
      · have hu0 : u = 0 := by nlinarith [hr_sq, hr0]
        have hv0 : v = 0 := by nlinarith [hr_sq, hr0]
        have hp1 : p.1 = x₀ := by
          have : (p.1 - x₀) / a_x = 0 := hu0
          have := (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hax); linarith
        have hp2 : p.2 = h x₀ := by
          have : (p.2 - h p.1) / a_y = 0 := hv0
          have := (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hay); rw [hp1] at this; linarith
        have hlt := hneg 0 0 ⟨le_rfl, le_of_lt hr_min⟩
        simp only [zero_mul, add_zero] at hlt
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
        have hp_eq : p = Ψ θ r := by
          apply Prod.ext
          · dsimp only [Ψ]; rw [hcos]; dsimp only [u]; field_simp [ne_of_gt hr_pos, ne_of_gt hax]; ring
          · have h1 : (Ψ θ r).1 = p.1 := by
              dsimp only [Ψ]; rw [hcos]; dsimp only [u]; field_simp [ne_of_gt hr_pos, ne_of_gt hax]; ring
            dsimp only [Ψ]; rw [show x₀ + r * a_x * Real.cos θ = p.1 from h1, hsin]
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
      have hp_eq : p = Ψ θ r := by
        apply Prod.ext
        · dsimp only [Ψ]; rw [hcos]; dsimp only [u]; field_simp [ne_of_gt hr_pos, ne_of_gt hax]; ring
        · have h1 : (Ψ θ r).1 = p.1 := by
            dsimp only [Ψ]; rw [hcos]; dsimp only [u]; field_simp [ne_of_gt hr_pos, ne_of_gt hax]; ring
          dsimp only [Ψ]; rw [show x₀ + r * a_x * Real.cos θ = p.1 from h1, hsin]
          dsimp only [v]; field_simp [ne_of_gt hr_pos, ne_of_gt hay]; ring
      have hφ0 : MvPolynomial.eval ![x₀ + r * a_x * Real.cos θ,
          h (x₀ + r * a_x * Real.cos θ) + r * a_y * Real.sin θ] f = 0 := by
        rw [show (x₀ + r * a_x * Real.cos θ) = p.1 from (congr_arg Prod.fst hp_eq).symm,
            show (h p.1 + r * a_y * Real.sin θ) = p.2 from by
              have h2 := congr_arg Prod.snd hp_eq; dsimp only [Ψ] at h2
              rw [show (x₀ + r * a_x * Real.cos θ) = p.1 from (congr_arg Prod.fst hp_eq).symm] at h2
              exact h2.symm]
        exact hp0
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
  }, rfl, rfl, fun θ ↦ ⟨r_fn θ, hr_mem θ, rfl⟩⟩

end LogarithmicRigidity
