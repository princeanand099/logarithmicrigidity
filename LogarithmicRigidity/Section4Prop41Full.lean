/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4PeriodAnnulus

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 4. Proposition 4.1: No Purely Real Logarithmic Limit Cycle & Degree Bound -/

/-- Cofactor identity for each factor `fR i` of a real logarithmic vector field. -/
private lemma real_log_factor_invariant {k : ℕ} (X : PlanarPolyVF)
    (hR : MvPolynomial (Fin 2) ℝ) (μ : Fin k → ℝ) (fR : Fin k → MvPolynomial (Fin 2) ℝ)
    (hQ : X.Q = hR * ∑ j : Fin k, MvPolynomial.C (μ j) *
      (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 0 (fR j))
    (hP : -X.P = hR * ∑ j : Fin k, MvPolynomial.C (μ j) *
      (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 1 (fR j))
    (i : Fin k) :
    ∃ K : MvPolynomial (Fin 2) ℝ,
      X.P * MvPolynomial.pderiv 0 (fR i) + X.Q * MvPolynomial.pderiv 1 (fR i) = K * fR i := by
  classical
  have hP' : X.P = -(hR * ∑ j : Fin k, MvPolynomial.C (μ j) *
      (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 1 (fR j)) :=
    neg_eq_iff_eq_neg.mp hP
  refine ⟨hR * ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (μ j) *
      (∏ l ∈ (Finset.univ.erase j).erase i, fR l) *
      (MvPolynomial.pderiv 0 (fR j) * MvPolynomial.pderiv 1 (fR i) -
       MvPolynomial.pderiv 1 (fR j) * MvPolynomial.pderiv 0 (fR i)), ?_⟩
  rw [hP', hQ]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hcancel :
      -(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 1 (fR i))) * MvPolynomial.pderiv 0 (fR i) +
      (hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 0 (fR i))) * MvPolynomial.pderiv 1 (fR i) = 0 := by ring
  have hsplit :
      -(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 1 (fR i) +
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (μ j) *
          (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 1 (fR j))) *
          MvPolynomial.pderiv 0 (fR i) +
      hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 0 (fR i) +
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (μ j) *
          (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 0 (fR j)) *
          MvPolynomial.pderiv 1 (fR i) =
      hR * ∑ j ∈ Finset.univ.erase i,
        MvPolynomial.C (μ j) * (∏ l ∈ Finset.univ.erase j, fR l) *
          (MvPolynomial.pderiv 0 (fR j) * MvPolynomial.pderiv 1 (fR i) -
           MvPolynomial.pderiv 1 (fR j) * MvPolynomial.pderiv 0 (fR i)) := by
    simp only [mul_add, add_mul, neg_add, neg_mul, Finset.mul_sum, Finset.sum_mul]
    have h0 : -(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 1 (fR i)) * MvPolynomial.pderiv 0 (fR i)) +
        hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 0 (fR i)) * MvPolynomial.pderiv 1 (fR i) = 0 := by ring
    calc -(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
            MvPolynomial.pderiv 1 (fR i)) * MvPolynomial.pderiv 0 (fR i)) +
          -(∑ x ∈ Finset.univ.erase i, hR * (MvPolynomial.C (μ x) *
            (∏ l ∈ Finset.univ.erase x, fR l) * MvPolynomial.pderiv 1 (fR x)) *
            MvPolynomial.pderiv 0 (fR i)) +
          (hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
            MvPolynomial.pderiv 0 (fR i)) * MvPolynomial.pderiv 1 (fR i) +
          ∑ x ∈ Finset.univ.erase i, hR * (MvPolynomial.C (μ x) *
            (∏ l ∈ Finset.univ.erase x, fR l) * MvPolynomial.pderiv 0 (fR x)) *
            MvPolynomial.pderiv 1 (fR i))
        = (-(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
            MvPolynomial.pderiv 1 (fR i)) * MvPolynomial.pderiv 0 (fR i)) +
          hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
            MvPolynomial.pderiv 0 (fR i)) * MvPolynomial.pderiv 1 (fR i)) +
          ∑ x ∈ Finset.univ.erase i,
            (-(hR * (MvPolynomial.C (μ x) * (∏ l ∈ Finset.univ.erase x, fR l) *
              MvPolynomial.pderiv 1 (fR x)) * MvPolynomial.pderiv 0 (fR i)) +
            hR * (MvPolynomial.C (μ x) * (∏ l ∈ Finset.univ.erase x, fR l) *
              MvPolynomial.pderiv 0 (fR x)) * MvPolynomial.pderiv 1 (fR i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
      _ = ∑ x ∈ Finset.univ.erase i, hR * (MvPolynomial.C (μ x) *
            (∏ l ∈ Finset.univ.erase x, fR l) *
            (MvPolynomial.pderiv 0 (fR x) * MvPolynomial.pderiv 1 (fR i) -
             MvPolynomial.pderiv 1 (fR x) * MvPolynomial.pderiv 0 (fR i))) := by
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsplit, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩
  rw [← Finset.mul_prod_erase _ _ hij]
  ring

/-- Along a `C¹` orbit `γ` of `X`, any invariant polynomial `f` (`P f_x + Q f_y = K f`)
that vanishes at one point `γ t₀` vanishes identically along `γ`. -/
private lemma invariant_poly_zero_along_orbit (X : PlanarPolyVF) {γ : ℝ → ℝ × ℝ}
    (hdx : ∀ t, HasDerivAt (fun s ↦ (γ s).1) (X.evalAt (γ t)).1 t)
    (hdy : ∀ t, HasDerivAt (fun s ↦ (γ s).2) (X.evalAt (γ t)).2 t)
    (f K : MvPolynomial (Fin 2) ℝ)
    (hcof : X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f = K * f)
    {t₀ : ℝ} (h0 : MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] f = 0) :
    ∀ t : ℝ, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0 := by
  have hcont_γ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((hdx t).prodMk (hdy t)).continuousAt
  let k : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(γ t).1, (γ t).2] K
  have hk_cont : Continuous k := (continuous_mvPoly_eval K).comp hcont_γ
  let g : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(γ t).1, (γ t).2] f
  let F : ℝ → ℝ := fun t ↦ g t * Real.exp (-(∫ s in t₀..t, k s))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hg : HasDerivAt g (k t * g t) t := by
      have hd := hasDerivAt_mvPoly_comp f (hdx t) (hdy t)
      have hev := congr_arg (MvPolynomial.eval ![(γ t).1, (γ t).2]) hcof
      simp only [map_add, map_mul] at hev
      convert hd using 1
      dsimp [k, g, PlanarPolyVF.evalAt]
      exact hev.symm
    have hint : HasDerivAt (fun τ ↦ ∫ s in t₀..τ, k s) (k t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hk_cont.intervalIntegrable _ _)
        (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-(∫ s in t₀..τ, k s)))
        (Real.exp (-(∫ s in t₀..t, k s)) * (-k t)) t :=
      (hint.neg).exp
    convert hg.mul hexp using 1; ring
  intro t
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hF_deriv τ).differentiableAt)
    (fun τ ↦ (hF_deriv τ).deriv) t t₀
  dsimp [F, g] at hconst
  rw [h0, zero_mul] at hconst
  exact (mul_eq_zero.mp hconst).resolve_right (ne_of_gt (Real.exp_pos _))

/-- **Proposition 4.1 (Core Obstruction)**: If a real planar polynomial vector field `X`
induces a saturated logarithmic foliation `ω` with respect to a reduced curve `F = ∏ F_i`
whose irreducible factors `F_i` are all real up to scalar, then `X` has NO limit cycle. -/
theorem prop_4_1_no_purely_real_logarithmic_limit_cycle {m m' k : ℕ}
    (X : PlanarPolyVF) (ω : HomogOneForm m')
    (hind : X.InducesSaturatedFoliation m m' ω)
    (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_sqf : Squarefree (∏ i : Fin k, F_i i))
    (h_log : ω.IsLogarithmic k F_i d_i)
    (h_all_real : ∀ i, IsRealUpToScalar (F_i i))
    (T : ℝ) (γ : ℝ → ℝ × ℝ) (hlim : X.IsLimitCycle T γ) : False := by
  classical
  -- Rescale each `F_i` by its nonzero scalar `c_i` so `conjPoly3 (F'_i) = F'_i`.
  choose c hc_ne hc_real using h_all_real
  let F' : Fin k → MvPolynomial (Fin 3) ℂ := fun i ↦ MvPolynomial.C (c i) * F_i i
  have hF'_irred : ∀ i, Irreducible (F' i) := fun i ↦ by
    have hu : IsUnit (MvPolynomial.C (c i) : MvPolynomial (Fin 3) ℂ) :=
      (isUnit_iff_ne_zero.mpr (hc_ne i)).map MvPolynomial.C
    exact Associated.irreducible ⟨hu.unit, by simp [F', mul_comm]⟩ (h_irred i)
  have hF'_hom : ∀ i, (F' i).IsHomogeneous (d_i i) := fun i ↦ by
    simpa [F'] using (MvPolynomial.isHomogeneous_C (Fin 3) (c i)).mul (h_hom i)
  have hF'_sqf : Squarefree (∏ i : Fin k, F' i) := by
    have hprod : ∏ i : Fin k, F' i =
        MvPolynomial.C (∏ i : Fin k, c i) * ∏ i : Fin k, F_i i := by
      simp only [F', Finset.prod_mul_distrib, map_prod]
    rw [hprod]
    have hu : IsUnit (MvPolynomial.C (∏ i : Fin k, c i) : MvPolynomial (Fin 3) ℂ) :=
      (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc_ne i)).map MvPolynomial.C
    intro x hx
    exact h_sqf x (hu.dvd_mul_left.mp hx)
  have hF'_log : ω.IsLogarithmic k F' d_i := by
    rcases h_log with ⟨lam, hlam_ne, hsum, hA, hB, hC⟩
    set Cprod : ℂ := ∏ i : Fin k, c i
    have hCprod_ne : Cprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc_ne i
    refine ⟨fun i ↦ Cprod⁻¹ * lam i, fun i ↦ mul_ne_zero (inv_ne_zero hCprod_ne) (hlam_ne i),
      ?_, ?_, ?_, ?_⟩
    · simp_rw [mul_assoc, ← Finset.mul_sum, hsum, mul_zero]
    · rw [hA]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpd : MvPolynomial.pderiv 0 (F' i) = MvPolynomial.C (c i) * MvPolynomial.pderiv 0 (F_i i) := by
        dsimp [F']; rw [MvPolynomial.pderiv_C_mul]
      have hpr : ∏ j ∈ Finset.univ.erase i, F' j =
          MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j := by
        simp only [F', Finset.prod_mul_distrib, map_prod]
      rw [hpd, hpr]
      have hc_eq : Cprod⁻¹ * (∏ j ∈ Finset.univ.erase i, c j) * c i = 1 := by
        rw [mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, c j),
          Finset.mul_prod_erase _ _ (Finset.mem_univ i), inv_mul_cancel₀ hCprod_ne]
      calc MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) * MvPolynomial.pderiv 0 (F_i i)
          = MvPolynomial.C (1 : ℂ) * MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) *
              MvPolynomial.pderiv 0 (F_i i) := by rw [map_one, one_mul]
        _ = MvPolynomial.C (Cprod⁻¹ * lam i) *
              (MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j) *
              (MvPolynomial.C (c i) * MvPolynomial.pderiv 0 (F_i i)) := by
            rw [← hc_eq, map_mul, map_mul, map_mul]; ring
    · rw [hB]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpd : MvPolynomial.pderiv 1 (F' i) = MvPolynomial.C (c i) * MvPolynomial.pderiv 1 (F_i i) := by
        dsimp [F']; rw [MvPolynomial.pderiv_C_mul]
      have hpr : ∏ j ∈ Finset.univ.erase i, F' j =
          MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j := by
        simp only [F', Finset.prod_mul_distrib, map_prod]
      rw [hpd, hpr]
      have hc_eq : Cprod⁻¹ * (∏ j ∈ Finset.univ.erase i, c j) * c i = 1 := by
        rw [mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, c j),
          Finset.mul_prod_erase _ _ (Finset.mem_univ i), inv_mul_cancel₀ hCprod_ne]
      calc MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) * MvPolynomial.pderiv 1 (F_i i)
          = MvPolynomial.C (1 : ℂ) * MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) *
              MvPolynomial.pderiv 1 (F_i i) := by rw [map_one, one_mul]
        _ = MvPolynomial.C (Cprod⁻¹ * lam i) *
              (MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j) *
              (MvPolynomial.C (c i) * MvPolynomial.pderiv 1 (F_i i)) := by
            rw [← hc_eq, map_mul, map_mul, map_mul]; ring
    · rw [hC]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpd : MvPolynomial.pderiv 2 (F' i) = MvPolynomial.C (c i) * MvPolynomial.pderiv 2 (F_i i) := by
        dsimp [F']; rw [MvPolynomial.pderiv_C_mul]
      have hpr : ∏ j ∈ Finset.univ.erase i, F' j =
          MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j := by
        simp only [F', Finset.prod_mul_distrib, map_prod]
      rw [hpd, hpr]
      have hc_eq : Cprod⁻¹ * (∏ j ∈ Finset.univ.erase i, c j) * c i = 1 := by
        rw [mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, c j),
          Finset.mul_prod_erase _ _ (Finset.mem_univ i), inv_mul_cancel₀ hCprod_ne]
      calc MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) * MvPolynomial.pderiv 2 (F_i i)
          = MvPolynomial.C (1 : ℂ) * MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) *
              MvPolynomial.pderiv 2 (F_i i) := by rw [map_one, one_mul]
        _ = MvPolynomial.C (Cprod⁻¹ * lam i) *
              (MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j) *
              (MvPolynomial.C (c i) * MvPolynomial.pderiv 2 (F_i i)) := by
            rw [← hc_eq, map_mul, map_mul, map_mul]; ring
  obtain ⟨hR, μ, fR, hμ_ne, _, hQ_eq, hP_eq⟩ :=
    real_logarithmic_affine_identity X ω hind F' d_i hF'_irred hF'_hom h_deg_pos hF'_sqf hF'_log
      hc_real
  -- Along `γ`, `(X.evalAt (γ t)) ≠ (0, 0)`, so `hR (γ t) ≠ 0` and at most one `fR i` vanishes on `γ`.
  have hper := hlim.1
  have hX_ne : ∀ t, X.evalAt (γ t) ≠ (0, 0) := periodicOrbit_evalAt_ne_zero X hper
  have hhR_ne : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] hR ≠ 0 := by
    intro t h0
    apply hX_ne t
    ext
    · dsimp [PlanarPolyVF.evalAt]
      have h1 := congr_arg (MvPolynomial.eval ![(γ t).1, (γ t).2]) hP_eq
      simp only [map_neg, map_mul, h0, zero_mul, neg_eq_zero] at h1
      exact h1
    · dsimp [PlanarPolyVF.evalAt]
      have h1 := congr_arg (MvPolynomial.eval ![(γ t).1, (γ t).2]) hQ_eq
      simp only [map_mul, h0, zero_mul] at h1
      exact h1
  have hfR_inv : ∀ i : Fin k, (∃ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (fR i) = 0) →
      ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (fR i) = 0 := by
    rintro i ⟨t₀, ht₀⟩
    obtain ⟨Ki, hKi⟩ := real_log_factor_invariant X hR μ fR hQ_eq hP_eq i
    exact invariant_poly_zero_along_orbit X hper.2.1 hper.2.2.1 (fR i) Ki hKi ht₀
  by_cases hex : ∃ i : Fin k, ∃ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (fR i) = 0
  · -- Case 2: Some `fR i₀` vanishes identically along `γ`, and all `fR j` (`j ≠ i₀`) are nonzero on `γ`.
    obtain ⟨i₀, hi₀_ex⟩ := hex
    have hi₀_zero : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (fR i₀) = 0 := hfR_inv i₀ hi₀_ex
    have hother_ne : ∀ j ∈ Finset.univ.erase i₀, ∀ t,
        MvPolynomial.eval ![(γ t).1, (γ t).2] (fR j) ≠ 0 := by
      intro j hj t h0
      have hj_zero := hfR_inv j ⟨t, h0⟩ 0
      have hi₀_0 := hi₀_zero 0
      have hne_ji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      apply hX_ne 0
      have hterm0 : ∀ (r : Fin 2) (l : Fin k),
          MvPolynomial.eval ![(γ 0).1, (γ 0).2]
            (MvPolynomial.C (μ l) * (∏ m ∈ Finset.univ.erase l, fR m) *
              MvPolynomial.pderiv r (fR l)) = 0 := by
        intro r l
        simp only [map_mul, map_prod]
        by_cases hli : l = i₀
        · have hj_mem : j ∈ Finset.univ.erase l :=
            Finset.mem_erase.mpr ⟨hli ▸ hne_ji, Finset.mem_univ j⟩
          rw [Finset.prod_eq_zero hj_mem hj_zero, mul_zero, zero_mul]
        · have hi_mem : i₀ ∈ Finset.univ.erase l :=
            Finset.mem_erase.mpr ⟨Ne.symm hli, Finset.mem_univ i₀⟩
          rw [Finset.prod_eq_zero hi_mem hi₀_0, mul_zero, zero_mul]
      ext
      · dsimp [PlanarPolyVF.evalAt]
        have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hP_eq
        rw [map_neg, map_mul, map_sum, Finset.sum_eq_zero (fun l _ ↦ hterm0 1 l), mul_zero, neg_eq_zero] at h1
        exact h1
      · dsimp [PlanarPolyVF.evalAt]
        have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hQ_eq
        rw [map_mul, map_sum, Finset.sum_eq_zero (fun l _ ↦ hterm0 0 l), mul_zero] at h1
        exact h1
    -- Open neighborhood `U = {p | ∀ j ≠ i₀, fR j p ≠ 0}`.
    let s := Finset.univ.erase i₀
    let U : Set (ℝ × ℝ) := ⋂ j ∈ s, {p : ℝ × ℝ | MvPolynomial.eval ![p.1, p.2] (fR j) ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun j _ ↦ isOpen_ne.preimage (continuous_mvPoly_eval (fR j))
    have hγU : Set.range γ ⊆ U := by
      rintro _ ⟨t, rfl⟩
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
      exact fun j hj ↦ hother_ne j hj t
    -- Define `u(p) = fR i₀(p) * ∏_{j ≠ i₀} |fR j(p)|^{μ j / μ i₀}` on `U`!
    let P_prod : ℝ × ℝ → ℝ := fun p ↦
      ∏ j ∈ s, |MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀)
    let u : ℝ × ℝ → ℝ := fun p ↦ MvPolynomial.eval ![p.1, p.2] (fR i₀) * P_prod p
    let ux : ℝ × ℝ → ℝ := fun p ↦
      P_prod p * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i₀)) +
        MvPolynomial.eval ![p.1, p.2] (fR i₀) *
          ∑ j ∈ s, (μ j / μ i₀) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j))
    let uy : ℝ × ℝ → ℝ := fun p ↦
      P_prod p * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i₀)) +
        MvPolynomial.eval ![p.1, p.2] (fR i₀) *
          ∑ j ∈ s, (μ j / μ i₀) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j))
    have hP_pos : ∀ p ∈ U, 0 < P_prod p := fun p hp ↦
      Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos (abs_pos.mpr (by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj)) _
    have hP_cont : ContinuousOn P_prod U := by
      refine continuousOn_finsetProd s fun j hj ↦ ?_
      refine ContinuousOn.rpow_const ((continuous_mvPoly_eval (fR j)).abs.continuousOn) fun p hp ↦ ?_
      left; exact ne_of_gt (abs_pos.mpr (by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj))
    have hux_cont : ContinuousOn ux U := by
      refine hP_cont.mul ((continuous_mvPoly_eval _).continuousOn.add
        ((continuous_mvPoly_eval _).continuousOn.mul (continuousOn_finsetSum s fun j hj ↦ ?_)))
      exact (continuousOn_const.mul (continuous_mvPoly_eval _).continuousOn).div
        (continuous_mvPoly_eval _).continuousOn (fun p hp ↦ by
          simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj)
    have huy_cont : ContinuousOn uy U := by
      refine hP_cont.mul ((continuous_mvPoly_eval _).continuousOn.add
        ((continuous_mvPoly_eval _).continuousOn.mul (continuousOn_finsetSum s fun j hj ↦ ?_)))
      exact (continuousOn_const.mul (continuous_mvPoly_eval _).continuousOn).div
        (continuous_mvPoly_eval _).continuousOn (fun p hp ↦ by
          simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj)
    -- Compute `HasFDerivAt u` on `U` using logarithmic differentiation of each `|fR j|^{μ j / μ i₀}`!
    have hpow_fderiv : ∀ j ∈ s, ∀ p ∈ U,
        HasFDerivAt (fun q : ℝ × ℝ ↦ |MvPolynomial.eval ![q.1, q.2] (fR j)| ^ (μ j / μ i₀))
          (((|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀)) * (μ j / μ i₀) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) •
            (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
             MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) •
              ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      intro j hj p hp
      have hne : MvPolynomial.eval ![p.1, p.2] (fR j) ≠ 0 := by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj
      have hfd_f := hasFDerivAt_mvPoly_eval (fR j) p
      have hhd_rpow : HasDerivAt (fun x : ℝ ↦ |x| ^ (μ j / μ i₀))
          (|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀) * (μ j / μ i₀) /
            MvPolynomial.eval ![p.1, p.2] (fR j))
          (MvPolynomial.eval ![p.1, p.2] (fR j)) := by
        have hpos : 0 < |MvPolynomial.eval ![p.1, p.2] (fR j)| := abs_pos.mpr hne
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp ((μ j / μ i₀) * Real.log |x|))
            (Real.exp ((μ j / μ i₀) * Real.log |MvPolynomial.eval ![p.1, p.2] (fR j)|) *
              ((μ j / μ i₀) * (MvPolynomial.eval ![p.1, p.2] (fR j))⁻¹))
            (MvPolynomial.eval ![p.1, p.2] (fR j)) :=
          ((hasDerivAt_log_abs_ne hne).const_mul (μ j / μ i₀)).exp
        have hev : (fun x : ℝ ↦ |x| ^ (μ j / μ i₀)) =ᶠ[nhds (MvPolynomial.eval ![p.1, p.2] (fR j))]
            (fun x : ℝ ↦ Real.exp ((μ j / μ i₀) * Real.log |x|)) := by
          filter_upwards [isOpen_ne.mem_nhds hne] with x hx
          rw [Real.rpow_def_of_pos (abs_pos.mpr hx), mul_comm]
        have h2 := h1.congr_of_eventuallyEq hev
        convert h2 using 1
        rw [mul_comm (μ j / μ i₀), ← Real.rpow_def_of_pos hpos]
        ring
      have hcomp := hhd_rpow.comp_hasFDerivAt p hfd_f
      exact hcomp
    have hu_fderiv : ∀ p ∈ U, HasFDerivAt u
        (ux p • ContinuousLinearMap.fst ℝ ℝ ℝ + uy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      intro p hp
      have hP_fd : HasFDerivAt P_prod
          (∑ j ∈ s, (∏ l ∈ s.erase j, |MvPolynomial.eval ![p.1, p.2] (fR l)| ^ (μ l / μ i₀)) •
            (((|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀)) * (μ j / μ i₀) /
                MvPolynomial.eval ![p.1, p.2] (fR j)) •
              (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) •
                ContinuousLinearMap.fst ℝ ℝ ℝ +
               MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) •
                ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
        HasFDerivAt.finsetProd fun j hj ↦ hpow_fderiv j hj p hp
      have hmul := (hasFDerivAt_mvPoly_eval (fR i₀) p).mul hP_fd
      convert hmul using 1
      apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.sum_apply, smul_eq_mul, ux, uy]
      have hprod_split : ∀ j ∈ s,
          (∏ l ∈ s.erase j, |MvPolynomial.eval ![p.1, p.2] (fR l)| ^ (μ l / μ i₀)) *
            (|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀)) = P_prod p := fun j hj ↦ by
        dsimp [P_prod]; rw [mul_comm, Finset.mul_prod_erase s (fun l ↦ |MvPolynomial.eval ![p.1, p.2] (fR l)| ^ (μ l / μ i₀)) hj]
      have hsum_eq :
          ∑ j ∈ s, (∏ l ∈ s.erase j, |MvPolynomial.eval ![p.1, p.2] (fR l)| ^ (μ l / μ i₀)) *
            (|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀) * (μ j / μ i₀) /
              MvPolynomial.eval ![p.1, p.2] (fR j) *
              (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) * dx +
               MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) * dy)) =
          P_prod p * ((∑ j ∈ s, (μ j / μ i₀) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) * dx +
            (∑ j ∈ s, (μ j / μ i₀) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) * dy) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← hprod_split j hj]; ring
      rw [hsum_eq]; ring
    have hfirst : ∀ p ∈ U, (X.evalAt p).1 * ux p + (X.evalAt p).2 * uy p = 0 := by
      intro p hp
      have hne_s : ∀ j ∈ s, MvPolynomial.eval ![p.1, p.2] (fR j) ≠ 0 := fun j hj ↦ by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj
      set F_s : ℝ := ∏ j ∈ s, MvPolynomial.eval ![p.1, p.2] (fR j)
      have hFs_ne : F_s ≠ 0 := Finset.prod_ne_zero_iff.mpr hne_s
      have hQ_p := congr_arg (MvPolynomial.eval ![p.1, p.2]) hQ_eq
      have hP_p := congr_arg (MvPolynomial.eval ![p.1, p.2]) hP_eq
      simp only [map_neg, map_mul, map_sum, map_prod, MvPolynomial.eval_C] at hQ_p hP_p
      have hux_eq : ux p = P_prod p / (μ i₀ * F_s) *
          (∑ j : Fin k, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        dsimp [ux]
        have hμ0 : μ i₀ ≠ 0 := hμ_ne i₀
        have hsum_s : F_s * ∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j) =
            ∑ j ∈ s, μ j * (∏ l ∈ s.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hfj := hne_s j hj
          dsimp [F_s]
          rw [← Finset.mul_prod_erase _ _ hj]
          field_simp [hfj]
        have hsum_fR : ∑ j ∈ s, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) =
            MvPolynomial.eval ![p.1, p.2] (fR i₀) *
              ∑ j ∈ s, μ j * (∏ l ∈ s.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
                MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i₀ ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i₀⟩
          rw [← Finset.mul_prod_erase _ _ hij]
          have herase : (Finset.univ.erase j).erase i₀ = s.erase j := by
            ext l; simp [s, and_comm]
          rw [herase]; ring
        have hsum_div : ∑ j ∈ s, μ j / μ i₀ *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j) =
            (∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) / μ i₀ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_div, hsum_fR, ← hsum_s]
        change P_prod p * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i₀)) +
          MvPolynomial.eval ![p.1, p.2] (fR i₀) *
            ((∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) / μ i₀)) =
          P_prod p / (μ i₀ * F_s) * (μ i₀ * F_s * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i₀)) +
            MvPolynomial.eval ![p.1, p.2] (fR i₀) *
              (F_s * ∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
                MvPolynomial.eval ![p.1, p.2] (fR j)))
        field_simp [hμ0, hFs_ne]
      have huy_eq : uy p = P_prod p / (μ i₀ * F_s) *
          (∑ j : Fin k, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        dsimp [uy]
        have hμ0 : μ i₀ ≠ 0 := hμ_ne i₀
        have hsum_s : F_s * ∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j) =
            ∑ j ∈ s, μ j * (∏ l ∈ s.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hfj := hne_s j hj
          dsimp [F_s]
          rw [← Finset.mul_prod_erase _ _ hj]
          field_simp [hfj]
        have hsum_fR : ∑ j ∈ s, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) =
            MvPolynomial.eval ![p.1, p.2] (fR i₀) *
              ∑ j ∈ s, μ j * (∏ l ∈ s.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
                MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i₀ ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i₀⟩
          rw [← Finset.mul_prod_erase _ _ hij]
          have herase : (Finset.univ.erase j).erase i₀ = s.erase j := by
            ext l; simp [s, and_comm]
          rw [herase]; ring
        have hsum_div : ∑ j ∈ s, μ j / μ i₀ *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j) =
            (∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) / μ i₀ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_div, hsum_fR, ← hsum_s]
        change P_prod p * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i₀)) +
          MvPolynomial.eval ![p.1, p.2] (fR i₀) *
            ((∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) / μ i₀)) =
          P_prod p / (μ i₀ * F_s) * (μ i₀ * F_s * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i₀)) +
            MvPolynomial.eval ![p.1, p.2] (fR i₀) *
              (F_s * ∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
                MvPolynomial.eval ![p.1, p.2] (fR j)))
        field_simp [hμ0, hFs_ne]
      dsimp [PlanarPolyVF.evalAt]
      rw [hux_eq, huy_eq]
      have hP_val : MvPolynomial.eval ![p.1, p.2] X.P =
          -(MvPolynomial.eval ![p.1, p.2] hR *
            ∑ j : Fin k, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j))) :=
        neg_eq_iff_eq_neg.mp hP_p
      rw [hP_val, hQ_p]; ring
    have hgrad0 : ux (γ 0) ≠ 0 ∨ uy (γ 0) ≠ 0 := by
      by_contra hnot
      push Not at hnot
      have hP0 := ne_of_gt (hP_pos (γ 0) (hγU ⟨0, rfl⟩))
      have hdx0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] (MvPolynomial.pderiv 0 (fR i₀)) = 0 := by
        have h1 := hnot.1
        dsimp [ux] at h1
        rw [hi₀_zero 0, zero_mul, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hP0
      have hdy0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] (MvPolynomial.pderiv 1 (fR i₀)) = 0 := by
        have h1 := hnot.2
        dsimp [uy] at h1
        rw [hi₀_zero 0, zero_mul, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hP0
      -- Then `X.evalAt (γ 0) = (0, 0)`, contradicting `hX_ne 0`!
      apply hX_ne 0
      have hterm0 : ∀ (r : Fin 2) (l : Fin k),
          MvPolynomial.eval ![(γ 0).1, (γ 0).2]
            (MvPolynomial.C (μ l) * (∏ m ∈ Finset.univ.erase l, fR m) *
              MvPolynomial.pderiv r (fR l)) = 0 := by
        intro r l
        simp only [map_mul, map_prod]
        by_cases hli : l = i₀
        · subst hli; fin_cases r <;> simp [hdx0, hdy0]
        · have hi_mem : i₀ ∈ Finset.univ.erase l :=
            Finset.mem_erase.mpr ⟨Ne.symm hli, Finset.mem_univ i₀⟩
          rw [Finset.prod_eq_zero hi_mem (hi₀_zero 0), mul_zero, zero_mul]
      ext
      · dsimp [PlanarPolyVF.evalAt]
        have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hP_eq
        rw [map_neg, map_mul, map_sum, Finset.sum_eq_zero (fun l _ ↦ hterm0 1 l), mul_zero, neg_eq_zero] at h1
        exact h1
      · dsimp [PlanarPolyVF.evalAt]
        have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hQ_eq
        rw [map_mul, map_sum, Finset.sum_eq_zero (fun l _ ↦ hterm0 0 l), mul_zero] at h1
        exact h1
    exact not_isLimitCycle_of_local_first_integral X hlim U hU_open hγU u ux uy
      hu_fderiv hux_cont huy_cont hfirst hgrad0
  · -- Case 1: No `fR i` vanishes anywhere on `γ`. Use `u(p) = ∑ μ i * log |fR i(p)|`!
    push Not at hex
    let U : Set (ℝ × ℝ) :=
      (⋂ i : Fin k, {p : ℝ × ℝ | MvPolynomial.eval ![p.1, p.2] (fR i) ≠ 0}) ∩
      {p : ℝ × ℝ | MvPolynomial.eval ![p.1, p.2] hR ≠ 0}
    have hU_open : IsOpen U :=
      (isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_mvPoly_eval (fR i))).inter
        (isOpen_ne.preimage (continuous_mvPoly_eval hR))
    have hγU : Set.range γ ⊆ U := by
      rintro _ ⟨t, rfl⟩
      exact ⟨Set.mem_iInter.mpr fun i ↦ hex i t, hhR_ne t⟩
    let u : ℝ × ℝ → ℝ := fun p ↦ ∑ i : Fin k, μ i * Real.log |MvPolynomial.eval ![p.1, p.2] (fR i)|
    let ux : ℝ × ℝ → ℝ := fun p ↦
      ∑ i : Fin k, μ i * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i)) /
        MvPolynomial.eval ![p.1, p.2] (fR i)
    let uy : ℝ × ℝ → ℝ := fun p ↦
      ∑ i : Fin k, μ i * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i)) /
        MvPolynomial.eval ![p.1, p.2] (fR i)
    have hux_cont : ContinuousOn ux U :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        (continuousOn_const.mul (continuous_mvPoly_eval _).continuousOn).div
          (continuous_mvPoly_eval _).continuousOn (fun p hp ↦ Set.mem_iInter.mp hp.1 i)
    have huy_cont : ContinuousOn uy U :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        (continuousOn_const.mul (continuous_mvPoly_eval _).continuousOn).div
          (continuous_mvPoly_eval _).continuousOn (fun p hp ↦ Set.mem_iInter.mp hp.1 i)
    have hu_fderiv : ∀ p ∈ U, HasFDerivAt u
        (ux p • ContinuousLinearMap.fst ℝ ℝ ℝ + uy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      intro p hp
      have hterm : ∀ i : Fin k,
          HasFDerivAt (fun q : ℝ × ℝ ↦ μ i * Real.log |MvPolynomial.eval ![q.1, q.2] (fR i)|)
            ((μ i / MvPolynomial.eval ![p.1, p.2] (fR i)) •
              (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i)) •
                ContinuousLinearMap.fst ℝ ℝ ℝ +
               MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i)) •
                ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
        intro i
        have hne := Set.mem_iInter.mp hp.1 i
        have h1 : HasDerivAt (fun x : ℝ ↦ μ i * Real.log |x|)
            (μ i / MvPolynomial.eval ![p.1, p.2] (fR i)) (MvPolynomial.eval ![p.1, p.2] (fR i)) := by
          simpa [div_eq_mul_inv] using (hasDerivAt_log_abs_ne hne).const_mul (μ i)
        have hc := h1.comp_hasFDerivAt p (hasFDerivAt_mvPoly_eval (fR i) p)
        exact hc
      have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      convert hsum using 1
      apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.sum_apply, smul_eq_mul, ux, uy]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hgrad_rel : ∀ p ∈ U,
        ux p * (MvPolynomial.eval ![p.1, p.2] hR * ∏ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i)) =
          (X.evalAt p).2 ∧
        uy p * (MvPolynomial.eval ![p.1, p.2] hR * ∏ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i)) =
          -(X.evalAt p).1 := by
      intro p hp
      have hne_i : ∀ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i) ≠ 0 :=
        fun i ↦ Set.mem_iInter.mp hp.1 i
      have hQ_p := congr_arg (MvPolynomial.eval ![p.1, p.2]) hQ_eq
      have hP_p := congr_arg (MvPolynomial.eval ![p.1, p.2]) hP_eq
      simp only [map_neg, map_mul, map_sum, map_prod, MvPolynomial.eval_C] at hQ_p hP_p
      constructor
      · dsimp [PlanarPolyVF.evalAt, ux]
        rw [hQ_p, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        field_simp [hne_i i]
      · dsimp [PlanarPolyVF.evalAt, uy]
        rw [hP_p, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        field_simp [hne_i i]
    have hfirst : ∀ p ∈ U, (X.evalAt p).1 * ux p + (X.evalAt p).2 * uy p = 0 := by
      intro p hp
      have hden_ne : MvPolynomial.eval ![p.1, p.2] hR *
          ∏ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i) ≠ 0 :=
        mul_ne_zero hp.2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Set.mem_iInter.mp hp.1 i)
      obtain ⟨h1, h2⟩ := hgrad_rel p hp
      have hmul : ((X.evalAt p).1 * ux p + (X.evalAt p).2 * uy p) *
          (MvPolynomial.eval ![p.1, p.2] hR * ∏ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i)) = 0 := by
        linear_combination (X.evalAt p).1 * h1 + (X.evalAt p).2 * h2
      exact (mul_eq_zero.mp hmul).resolve_right hden_ne
    have hgrad0 : ux (γ 0) ≠ 0 ∨ uy (γ 0) ≠ 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨h1, h2⟩ := hgrad_rel (γ 0) (hγU ⟨0, rfl⟩)
      rw [hnot.1, zero_mul] at h1
      rw [hnot.2, zero_mul] at h2
      exact hX_ne 0 (Prod.ext (neg_eq_zero.mp h2.symm) h1.symm)
    exact not_isLimitCycle_of_local_first_integral X hlim U hU_open hγU u ux uy
      hu_fderiv hux_cont huy_cont hfirst hgrad0

/-- **Proposition 4.1 (Complex Conjugate Pair & Real Affine Degree Bound)**:
Under the hypotheses of Proposition 4.1, if `F = ∏_{i : Fin k} F_i` is real up to scalar and
`X` possesses a limit cycle, then there exists a distinct complex-conjugate pair `{i₀, j₀}` of
non-real irreducible factors (`i₀ ≠ j₀`, `Associated (conjPoly3 (F_i i₀)) (F_i j₀)`,
`d_i j₀ = d_i i₀`). Consequently, the sum of degrees of all real affine irreducible components
is at most `(∑ i, d_i i) - 2`, and at most `(∑ i, d_i i) - 3` if some `F_i` is associated to `X 2`. -/
theorem prop_4_1_real_affine_degree_bound {m m' k : ℕ}
    (X : PlanarPolyVF) (ω : HomogOneForm m')
    (hind : X.InducesSaturatedFoliation m m' ω)
    (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_sqf : Squarefree (∏ i : Fin k, F_i i))
    (h_log : ω.IsLogarithmic k F_i d_i)
    (hF_real : IsRealUpToScalar (∏ i : Fin k, F_i i))
    (T : ℝ) (γ : ℝ → ℝ × ℝ) (hlim : X.IsLimitCycle T γ) :
    (∃ i₀ j₀ : Fin k, i₀ ≠ j₀ ∧ ¬ IsRealUpToScalar (F_i i₀) ∧ ¬ IsRealUpToScalar (F_i j₀) ∧
      Associated (conjPoly3 (F_i i₀)) (F_i j₀) ∧ d_i j₀ = d_i i₀) ∧
    (∀ (S_real : Finset (Fin k)),
      (∀ i ∈ S_real, IsRealUpToScalar (F_i i) ∧ ¬ Associated (F_i i) (MvPolynomial.X 2)) →
      (∑ i ∈ S_real, d_i i) + 2 ≤ ∑ i : Fin k, d_i i ∧
      ((∃ i_inf : Fin k, Associated (F_i i_inf) (MvPolynomial.X 2)) →
        (∑ i ∈ S_real, d_i i) + 3 ≤ ∑ i : Fin k, d_i i)) := by
  classical
  have hnot_all : ¬ ∀ i : Fin k, IsRealUpToScalar (F_i i) := fun hall ↦
    prop_4_1_no_purely_real_logarithmic_limit_cycle X ω hind F_i d_i h_irred h_hom h_deg_pos
      h_sqf h_log hall T γ hlim
  push Not at hnot_all
  obtain ⟨i₀, hi₀_not_real⟩ := hnot_all
  -- Since `∏ F_i` is real up to scalar, `conjPoly3 (F_i i₀)` divides `∏ F_i`.
  obtain ⟨cF, hcF_ne, hcF_real⟩ := hF_real
  have hconj_dvd : conjPoly3 (F_i i₀) ∣ ∏ i : Fin k, F_i i := by
    have hd1 : F_i i₀ ∣ ∏ i : Fin k, F_i i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    rcases hd1 with ⟨Q, hQ⟩
    have hd2 : conjPoly3 (F_i i₀) ∣ conjPoly3 (MvPolynomial.C cF * ∏ i : Fin k, F_i i) := by
      rw [map_mul, hQ, map_mul]
      exact ⟨conjPoly3 (MvPolynomial.C cF) * conjPoly3 Q, by ring⟩
    rw [hcF_real] at hd2
    have hu : IsUnit (MvPolynomial.C cF : MvPolynomial (Fin 3) ℂ) :=
      (isUnit_iff_ne_zero.mpr hcF_ne).map MvPolynomial.C
    exact hu.dvd_mul_left.mp hd2
  -- `conjPoly3 (F_i i₀)` is prime, hence divides some `F_i j₀`.
  have hconj_irred : Irreducible (conjPoly3 (F_i i₀)) := by
    let e : MvPolynomial (Fin 3) ℂ ≃+* MvPolynomial (Fin 3) ℂ :=
      { toFun := conjPoly3
        invFun := conjPoly3
        left_inv := conjPoly3_involutive
        right_inv := conjPoly3_involutive
        map_mul' := map_mul conjPoly3
        map_add' := map_add conjPoly3 }
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr (h_irred i₀)
  obtain ⟨j₀, _, hj₀_dvd⟩ := (hconj_irred.prime.dvd_finsetProd_iff F_i).mp hconj_dvd
  have hassoc : Associated (conjPoly3 (F_i i₀)) (F_i j₀) := by
    rcases hj₀_dvd with ⟨u, hu⟩
    have hu' : IsUnit u := ((h_irred j₀).isUnit_or_isUnit hu).resolve_left hconj_irred.not_isUnit
    exact ⟨hu'.unit, hu.symm⟩
  have hne_ij : i₀ ≠ j₀ := by
    intro hEq
    subst hEq
    -- If `Associated (conjPoly3 (F_i i₀)) (F_i i₀)`, then `F_i i₀ ∣ conjPoly3 (F_i i₀)`,
    -- so `IsRealUpToScalar (F_i i₀)`, contradiction!
    have hdvd_self : F_i i₀ ∣ conjPoly3 (F_i i₀) := hassoc.symm.dvd
    exact hi₀_not_real (exists_scalar_real_of_dvd_conj (h_irred i₀).ne_zero (h_hom i₀) hdvd_self)
  have hj₀_not_real : ¬ IsRealUpToScalar (F_i j₀) := by
    rintro ⟨cj, hcj_ne, hcj_real⟩
    -- Then `conjPoly3 (F_i j₀)` is associated to `F_i j₀`, hence `F_i i₀` is associated to `F_i j₀`!
    rcases hassoc with ⟨u, hu⟩
    have hconj_eq : conjPoly3 (F_i j₀) = MvPolynomial.C (cj / starRingEnd ℂ cj) * F_i j₀ := by
      have h1 : MvPolynomial.C (starRingEnd ℂ cj) * conjPoly3 (F_i j₀) = MvPolynomial.C cj * F_i j₀ := by
        simpa [map_mul, conjPoly3_C] using hcj_real
      have hcs_ne : starRingEnd ℂ cj ≠ 0 := (map_ne_zero _).mpr hcj_ne
      apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hcs_ne)
      rw [h1, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hcs_ne]
    have hFi_dvd_Fj : F_i i₀ ∣ F_i j₀ := by
      have h1 := congr_arg conjPoly3 hu
      rw [map_mul, conjPoly3_involutive, hconj_eq] at h1
      have hdiv_ne : cj / starRingEnd ℂ cj ≠ 0 :=
        div_ne_zero hcj_ne ((map_ne_zero _).mpr hcj_ne)
      have hu_inv : IsUnit (MvPolynomial.C (cj / starRingEnd ℂ cj) : MvPolynomial (Fin 3) ℂ) :=
        (isUnit_iff_ne_zero.mpr hdiv_ne).map MvPolynomial.C
      have hd : F_i i₀ ∣ MvPolynomial.C (cj / starRingEnd ℂ cj) * F_i j₀ :=
        ⟨conjPoly3 (↑u), h1.symm⟩
      exact hu_inv.dvd_mul_left.mp hd
    have hsq : F_i i₀ * F_i i₀ ∣ ∏ i : Fin k, F_i i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      refine mul_dvd_mul_left (F_i i₀) ?_
      exact dvd_trans hFi_dvd_Fj (Finset.dvd_prod_of_mem _
        (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j₀⟩))
    exact (h_irred i₀).not_isUnit (h_sqf (F_i i₀) hsq)
  have hdeg_eq : d_i j₀ = d_i i₀ := by
    rcases hassoc with ⟨u, hu⟩
    have hu_eq : (↑u : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C ((↑u : MvPolynomial (Fin 3) ℂ).coeff 0) := by
      have h := MvPolynomial.isUnit_iff.mp u.isUnit
      ext e
      rw [MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · simp only [Ne.symm he, ↓reduceIte]
        exact IsNilpotent.eq_zero (h.2 e he)
    have hFj_hom1 : (F_i j₀).IsHomogeneous (d_i i₀) := by
      rw [← hu, hu_eq]
      simpa [add_zero] using (conjPoly3_isHomogeneous (h_hom i₀)).mul
        (MvPolynomial.isHomogeneous_C (Fin 3) ((↑u : MvPolynomial (Fin 3) ℂ).coeff 0))
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr (h_irred j₀).ne_zero
    have h1 := (h_hom j₀) (MvPolynomial.mem_support_iff.mp he)
    have h2 := hFj_hom1 (MvPolynomial.mem_support_iff.mp he)
    omega
  refine ⟨⟨i₀, j₀, hne_ij, hi₀_not_real, hj₀_not_real, hassoc, hdeg_eq⟩, fun S_real hS_real ↦ ?_⟩
  have hi₀_not : i₀ ∉ S_real := fun h ↦ hi₀_not_real (hS_real i₀ h).1
  have hj₀_not : j₀ ∉ S_real := fun h ↦ hj₀_not_real (hS_real j₀ h).1
  have hpair_disj : Disjoint S_real ({i₀, j₀} : Finset (Fin k)) := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  constructor
  · have hsub : S_real ∪ {i₀, j₀} ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset hsub (f := d_i)
    rw [Finset.sum_union hpair_disj, Finset.sum_pair hne_ij] at hsum_le
    have h1 := h_deg_pos i₀
    have h2 := h_deg_pos j₀
    omega
  · rintro ⟨i_inf, hi_inf⟩
    have hi_inf_notS : i_inf ∉ S_real := fun h ↦ (hS_real i_inf h).2 hi_inf
    have hX2_real : IsRealUpToScalar (F_i i_inf) := by
      rcases hi_inf with ⟨u, hu⟩
      -- `F_i i_inf * u = X 2`, so `F_i i_inf = C c * X 2`
      have hX2_ne : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ≠ 0 := MvPolynomial.X_ne_zero 2
      have hdvd_c : F_i i_inf ∣ conjPoly3 (F_i i_inf) := by
        have h1 : conjPoly3 (F_i i_inf) * conjPoly3 (↑u) = MvPolynomial.X 2 := by
          rw [← map_mul, hu, conjPoly3_X]
        refine ⟨↑u * conjPoly3 (↑u⁻¹), ?_⟩
        calc conjPoly3 (F_i i_inf)
            = conjPoly3 (F_i i_inf) * (conjPoly3 (↑u) * conjPoly3 (↑u⁻¹)) := by
              rw [← map_mul, Units.mul_inv, map_one, mul_one]
          _ = MvPolynomial.X 2 * conjPoly3 (↑u⁻¹) := by rw [← mul_assoc, h1]
          _ = F_i i_inf * (↑u * conjPoly3 (↑u⁻¹)) := by rw [← hu, mul_assoc]
      exact exists_scalar_real_of_dvd_conj (h_irred i_inf).ne_zero (h_hom i_inf) hdvd_c
    have hne_i0 : i_inf ≠ i₀ := fun h ↦ hi₀_not_real (h ▸ hX2_real)
    have hne_j0 : i_inf ≠ j₀ := fun h ↦ hj₀_not_real (h ▸ hX2_real)
    have hdisj3 : Disjoint S_real ({i_inf, i₀, j₀} : Finset (Fin k)) := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsum_le := Finset.sum_le_sum_of_subset (Finset.subset_univ (S_real ∪ {i_inf, i₀, j₀})) (f := d_i)
    rw [Finset.sum_union hdisj3,
      Finset.sum_insert (by simp [hne_i0, hne_j0]),
      Finset.sum_pair hne_ij] at hsum_le
    have h1 := h_deg_pos i_inf
    have h2 := h_deg_pos i₀
    have h3 := h_deg_pos j₀
    omega

end LogarithmicRigidity
