/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4UpperBoundCore

/-!
# Section 4: Sharp Upper Bound for Standard Planar Systems (`r ≡ 0`)
-/

namespace LogarithmicRigidity

/-! ## 4. Irreducible Real Invariant Factors & Complex Irreducibility on Periodic Orbits -/

/-- If `f` is an irreducible factor of an `X`-invariant polynomial `g ∈ ℝ[x, y]`, then `f` is
itself `X`-invariant. -/
lemma irreducible_factor_isInvariant (X : PlanarPolyVF) {f g K : MvPolynomial (Fin 2) ℝ}
    (hf_irr : Irreducible f) (hg_ne : g ≠ 0) (hf_dvd : f ∣ g)
    (hinv : X.P * MvPolynomial.pderiv 0 g + X.Q * MvPolynomial.pderiv 1 g = K * g) :
    ∃ Kf : MvPolynomial (Fin 2) ℝ,
      X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f = Kf * f := by
  -- Extract the exact multiplicity `e ≥ 1` of `f` dividing `g`, so `g = f ^ e * h` with `¬ (f ∣ h)`.
  have hex : ∃ (e : ℕ) (h : MvPolynomial (Fin 2) ℝ), 1 ≤ e ∧ g = f ^ e * h ∧ ¬ (f ∣ h) := by
    have hwf : ∀ (n : ℕ) (g₀ : MvPolynomial (Fin 2) ℝ), g₀.totalDegree ≤ n →
        g₀ ≠ 0 → f ∣ g₀ →
        ∃ (e : ℕ) (h : MvPolynomial (Fin 2) ℝ), 1 ≤ e ∧ g₀ = f ^ e * h ∧ ¬ (f ∣ h) := by
      intro n
      induction n with
      | zero =>
        intro g₀ hdeg hg0_ne ⟨q, hq⟩
        exfalso
        have hf_deg : 1 ≤ f.totalDegree := by
          by_contra h0
          have hf0 : f.totalDegree = 0 := by omega
          have hfc : f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
            ext m; rw [MvPolynomial.coeff_C]
            by_cases hm : m = 0
            · subst hm; simp [← MvPolynomial.constantCoeff_eq]
            · rw [if_neg (Ne.symm hm)]
              by_contra hc
              have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
              rw [hf0, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
              apply hm; ext i; fin_cases i <;> simp <;> omega
          have hne : MvPolynomial.constantCoeff f ≠ 0 := fun h0 ↦ hf_irr.ne_zero (by rw [hfc, h0, map_zero])
          exact hf_irr.not_isUnit (by rw [hfc]; exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C)
        have hq_ne : q ≠ 0 := fun h0 ↦ hg0_ne (by rw [hq, h0, mul_zero])
        -- `g₀ = f * q` has `totalDegree = 0`, so `g₀` is a unit, contradicting `¬ IsUnit f`!
        have hg_unit : IsUnit g₀ := by
          have hg0 : g₀.totalDegree = 0 := by omega
          have hgc : g₀ = MvPolynomial.C (MvPolynomial.constantCoeff g₀) := by
            ext m; rw [MvPolynomial.coeff_C]
            by_cases hm : m = 0
            · subst hm; simp [← MvPolynomial.constantCoeff_eq]
            · rw [if_neg (Ne.symm hm)]
              by_contra hc
              have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
              rw [hg0, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
              apply hm; ext i; fin_cases i <;> simp <;> omega
          have hne : MvPolynomial.constantCoeff g₀ ≠ 0 := fun h0 ↦ hg0_ne (by rw [hgc, h0, map_zero])
          rw [hgc]; exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
        exact hf_irr.not_isUnit (isUnit_of_mul_isUnit_left (hq ▸ hg_unit))
      | succ n ih =>
        intro g₀ hdeg hg0_ne ⟨q, hq⟩
        by_cases hfq : f ∣ q
        · have hq_ne : q ≠ 0 := fun h0 ↦ hg0_ne (by rw [hq, h0, mul_zero])
          have hq_deg : q.totalDegree ≤ n := by
            obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
              ((topHomPoly f f.totalDegree).roots.toFinset ∪ (topHomPoly q q.totalDegree).roots.toFinset)
            have hcf : (topHomPoly f f.totalDegree).eval c ≠ 0 := fun h0 ↦ hc (Finset.mem_union_left _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (topHomPoly_ne_zero hf_irr.ne_zero)).mpr h0)))
            have hcq : (topHomPoly q q.totalDegree).eval c ≠ 0 := fun h0 ↦ hc (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (topHomPoly_ne_zero hq_ne)).mpr h0)))
            have hf_deg_pos : 1 ≤ f.totalDegree := by
              by_contra h0; have hf0 : f.totalDegree = 0 := by omega
              have hfc : f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
                ext m; rw [MvPolynomial.coeff_C]
                by_cases hm : m = 0
                · subst hm; simp [← MvPolynomial.constantCoeff_eq]
                · rw [if_neg (Ne.symm hm)]
                  by_contra hc'
                  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc')
                  rw [hf0, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
                  apply hm; ext i; fin_cases i <;> simp <;> omega
              have hne : MvPolynomial.constantCoeff f ≠ 0 := fun h0 ↦ hf_irr.ne_zero (by rw [hfc, h0, map_zero])
              exact hf_irr.not_isUnit (by rw [hfc]; exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C)
            have h1 := mv2RealToPolyY_shearMv2_coeff_top (F := f) (le_refl f.totalDegree) c
            have h2 := mv2RealToPolyY_shearMv2_coeff_top (F := q) (le_refl q.totalDegree) c
            have hpf_deg : (mv2RealToPolyY (shearMv2 c f)).natDegree = f.totalDegree := by
              apply le_antisymm
              · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
                rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c f) k with h | h
                · omega
                · exact h
              · exact Polynomial.le_natDegree_of_ne_zero (by rw [h1]; exact Polynomial.C_ne_zero.mpr hcf)
            have hpq_deg : (mv2RealToPolyY (shearMv2 c q)).natDegree = q.totalDegree := by
              apply le_antisymm
              · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
                rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c q) k with h | h
                · omega
                · exact h
              · exact Polynomial.le_natDegree_of_ne_zero (by rw [h2]; exact Polynomial.C_ne_zero.mpr hcq)
            have hpf_ne : mv2RealToPolyY (shearMv2 c f) ≠ 0 := fun h0 ↦ by
              rw [h0, Polynomial.natDegree_zero] at hpf_deg; omega
            have hpq_ne : mv2RealToPolyY (shearMv2 c q) ≠ 0 := fun h0 ↦ by
              have hc0 := congr_arg (fun p ↦ Polynomial.coeff p q.totalDegree) h0
              rw [Polynomial.coeff_zero, h2] at hc0
              exact Polynomial.C_ne_zero.mpr hcq hc0.symm
            have hprod_deg : (mv2RealToPolyY (shearMv2 c g₀)).natDegree ≤ g₀.totalDegree := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
              rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c g₀) k with h | h
              · omega
              · exact h
            have hmul : mv2RealToPolyY (shearMv2 c g₀) =
                mv2RealToPolyY (shearMv2 c f) * mv2RealToPolyY (shearMv2 c q) := by
              rw [hq, map_mul, map_mul]
            rw [hmul, Polynomial.natDegree_mul hpf_ne hpq_ne, hpf_deg, hpq_deg] at hprod_deg
            omega
          obtain ⟨e, h, he, hq_eq, hnd⟩ := ih q hq_deg hq_ne hfq
          exact ⟨e + 1, h, by omega, by rw [hq, hq_eq, pow_succ']; ring, hnd⟩
        · exact ⟨1, q, le_rfl, by rw [hq, pow_one], hfq⟩
    exact hwf g.totalDegree g le_rfl hg_ne hf_dvd
  obtain ⟨e, h, he, hgh, hnd⟩ := hex
  -- Differentiate `g = f ^ e * h`:
  have hder : X.P * MvPolynomial.pderiv 0 g + X.Q * MvPolynomial.pderiv 1 g =
      f ^ (e - 1) * (MvPolynomial.C (e : ℝ) * (X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f) * h +
        f * (X.P * MvPolynomial.pderiv 0 h + X.Q * MvPolynomial.pderiv 1 h)) := by
    rw [hgh, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
    have hpow : f ^ (e - 1) * f = f ^ e := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    simp only [smul_eq_mul, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast]
    linear_combination (X.P * MvPolynomial.pderiv 0 h + X.Q * MvPolynomial.pderiv 1 h) * hpow
  rw [hder, hgh] at hinv
  have hpow : f ^ e = f ^ (e - 1) * f := by rw [← pow_succ, Nat.sub_add_cancel he]
  rw [hpow] at hinv
  have hfe_ne : f ^ (e - 1) ≠ 0 := pow_ne_zero _ hf_irr.ne_zero
  have hcancel : MvPolynomial.C (e : ℝ) * (X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f) * h +
      f * (X.P * MvPolynomial.pderiv 0 h + X.Q * MvPolynomial.pderiv 1 h) = f * (K * h) :=
    mul_left_cancel₀ hfe_ne (by linear_combination hinv)
  have hdvd_mul : f ∣ MvPolynomial.C (e : ℝ) * (X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f) * h :=
    ⟨K * h - (X.P * MvPolynomial.pderiv 0 h + X.Q * MvPolynomial.pderiv 1 h), by linear_combination hcancel⟩
  have hfp : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
  rcases hfp.dvd_or_dvd hdvd_mul with h1 | h2
  · rcases hfp.dvd_or_dvd h1 with hC | hD
    · exfalso
      have hu : IsUnit (MvPolynomial.C (e : ℝ) : MvPolynomial (Fin 2) ℝ) :=
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map MvPolynomial.C
      exact hf_irr.not_isUnit (isUnit_of_dvd_unit hC hu)
    · rcases hD with ⟨Kf, hKf⟩
      exact ⟨Kf, by rw [hKf, mul_comm]⟩
  · exact absurd h2 hnd

/-- Every algebraic limit cycle `(T, γ)` of `X` lies on an irreducible real invariant polynomial
`f ∈ ℝ[x, y]` of degree `≥ 1`. -/
lemma exists_irred_invariant_on_periodicOrbit (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (halc : X.IsAlgebraicLimitCycle T γ) :
    ∃ (f Kf : MvPolynomial (Fin 2) ℝ),
      Irreducible f ∧ 1 ≤ f.totalDegree ∧
      X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f = Kf * f ∧
      ∀ t : ℝ, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0 := by
  rcases halc with ⟨hlc, g, K, hg_ne, hginv, hgon⟩
  -- Factor `g` into irreducible factors in the UFD `ℝ[x, y]`; at least one vanishes at `γ 0`.
  have hg_nu : ¬ IsUnit g := fun hu ↦ by
    rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, hc, rfl⟩
    have h0 := hgon 0
    rw [MvPolynomial.eval_C] at h0
    exact hc.ne_zero h0
  obtain ⟨s, hs_irr, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors g hg_ne
  obtain ⟨u, hu⟩ := hs_assoc
  have hex_f : ∃ f ∈ s, MvPolynomial.eval ![(γ 0).1, (γ 0).2] f = 0 := by
    have h0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] (s.prod * (u : MvPolynomial (Fin 2) ℝ)) = 0 := by
      rw [hu]; exact hgon 0
    rw [map_mul] at h0
    have hu_ne : MvPolynomial.eval ![(γ 0).1, (γ 0).2] (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
      rcases mvPoly_isUnit_iff_C.mp u.isUnit with ⟨c, hc, hce⟩
      rw [← hce, MvPolynomial.eval_C]; exact hc.ne_zero
    have hprod0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] s.prod = 0 :=
      (mul_eq_zero.mp h0).resolve_right hu_ne
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
    rcases Multiset.mem_map.mp hprod0 with ⟨f, hf_mem, hf0⟩
    exact ⟨f, hf_mem, hf0⟩
  obtain ⟨f, hf_mem, hf0⟩ := hex_f
  have hf_irr : Irreducible f := hs_irr f hf_mem
  have hf_dvd : f ∣ g := by
    rw [← hu]
    exact dvd_mul_of_dvd_left (Multiset.dvd_prod hf_mem) _
  obtain ⟨Kf, hKfinv⟩ := irreducible_factor_isInvariant X hf_irr hg_ne hf_dvd hginv
  have hf_deg : 1 ≤ f.totalDegree := by
    by_contra h0
    have hf0_deg : f.totalDegree = 0 := by omega
    have hfc : f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
      ext m; rw [MvPolynomial.coeff_C]
      by_cases hm : m = 0
      · subst hm; simp [← MvPolynomial.constantCoeff_eq]
      · rw [if_neg (Ne.symm hm)]
        by_contra hc
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
        rw [hf0_deg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
        apply hm; ext i; fin_cases i <;> simp <;> omega
    rw [hfc, MvPolynomial.eval_C] at hf0
    exact hf_irr.ne_zero (by rw [hfc, hf0, map_zero])
  -- By ODE integrating factor, `f(γ(t)) = 0` for ALL `t : ℝ`!
  have hfon : ∀ t : ℝ, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0 := by
    let φ : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(γ t).1, (γ t).2] f
    let k : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(γ t).1, (γ t).2] Kf
    have hk_cont : Continuous k := by
      have hγ_cont : Continuous γ :=
        (continuous_iff_continuousAt.mpr fun t ↦ (hlc.1.2.1 t).continuousAt).prodMk
          (continuous_iff_continuousAt.mpr fun t ↦ (hlc.1.2.2.1 t).continuousAt)
      exact (continuous_mvPoly_eval Kf).comp hγ_cont
    let ψ : ℝ → ℝ := fun t ↦ φ t * Real.exp (-(∫ s in (0 : ℝ)..t, k s))
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := by
      intro t
      have hφd : HasDerivAt φ (k t * φ t) t := by
        have h1 := hasDerivAt_mvPoly_comp f (hlc.1.2.1 t) (hlc.1.2.2.1 t)
        have h2 := congr_arg (MvPolynomial.eval ![(γ t).1, (γ t).2]) hKfinv
        simp only [map_add, map_mul] at h2
        dsimp only [PlanarPolyVF.evalAt] at h1
        dsimp only [φ, k]
        convert h1 using 1
        linarith
      have hint_d : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, k s) (k t) t :=
        intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 t)
          (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt
      have hexp_d : HasDerivAt (fun x ↦ Real.exp (-(∫ s in (0 : ℝ)..x, k s)))
          (Real.exp (-(∫ s in (0 : ℝ)..t, k s)) * (-k t)) t :=
        hint_d.neg.exp
      convert hφd.mul hexp_d using 1
      ring
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
      (fun s ↦ (hψ_deriv s).deriv) t 0
    have hψ0 : ψ 0 = 0 := by simp [ψ, φ, hf0]
    rw [hψ0] at hconst
    exact (mul_eq_zero.mp hconst).resolve_right (Real.exp_ne_zero _)
  exact ⟨f, Kf, hf_irr, hf_deg, hKfinv, hfon⟩

/-- If `f ∈ ℝ[x, y]` is irreducible over `ℝ` and vanishes on a periodic orbit `γ` of `X`, then its
homogenization `F = homogenizeC f.totalDegree f ∈ ℂ[X, Y, Z]` is **irreducible over `ℂ`**. -/
lemma homogenizeC_irreducible_of_periodicOrbit (X : PlanarPolyVF) {f : MvPolynomial (Fin 2) ℝ}
    (hf_irr : Irreducible f) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ)
    (hfon : ∀ t : ℝ, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0) :
    Irreducible (homogenizeC f.totalDegree f) := by
  set d := f.totalDegree
  set F : MvPolynomial (Fin 3) ℂ := homogenizeC d f
  have hF_hom : F.IsHomogeneous d := homogenizeC_isHomogeneous le_rfl
  have hF_ne : F ≠ 0 := homogenizeC_ne_zero hf_irr.ne_zero
  have hF_notX2 : ¬ ((MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ F) :=
    homogenizeC_not_dvd_X2 hf_irr.ne_zero
  have hF_conj : conjPoly3 F = F := conjPoly3_homogenizeC d f
  have hF_nu : ¬ IsUnit F := fun hu ↦ by
    rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, hc, hce⟩
    have h0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2, 1] F = 0 := by
      rw [homogenizeC_eval_one, hfon 0, Complex.ofReal_zero]
    rw [← hce, MvPolynomial.eval_C] at h0
    exact hc.ne_zero h0
  -- Suppose `F` is not irreducible; pick an irreducible factor `G ∣ F` with `¬ Associated G F`.
  by_contra hnot_irr
  obtain ⟨G, hG_irr, hG_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hF_nu hF_ne
  rcases hG_dvd with ⟨H, hFH⟩
  have hH_nu : ¬ IsUnit H := fun hu ↦
    hnot_irr (Associated.irreducible ⟨hu.unit, by rw [hFH]⟩ hG_irr)
  have hH_ne : H ≠ 0 := fun h0 ↦ hF_ne (by rw [hFH, h0, mul_zero])
  obtain ⟨dG, dH, hG_hom, hH_hom, hd_sum⟩ :=
    isHomogeneous_of_mul_homog hG_irr.ne_zero hH_ne (hFH ▸ hF_hom)
  have hdG_pos : 1 ≤ dG := by
    by_contra h0; have h0' : dG = 0 := by omega
    rw [h0'] at hG_hom
    have hGc : G = MvPolynomial.C (MvPolynomial.constantCoeff G) := by
      ext e; rw [MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp [← MvPolynomial.constantCoeff_eq]
      · rw [if_neg (Ne.symm he)]
        by_contra hc
        have h1 := hG_hom hc
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h1
        simp only [smul_eq_mul, mul_one] at h1
        apply he; ext i; fin_cases i <;> simp <;> omega
    exact hG_irr.not_isUnit (by rw [hGc]; exact (isUnit_iff_ne_zero.mpr fun h0 ↦
      hG_irr.ne_zero (by rw [hGc, h0, map_zero])).map MvPolynomial.C)
  have hdH_pos : 1 ≤ dH := by
    by_contra h0; have h0' : dH = 0 := by omega
    rw [h0'] at hH_hom
    have hHc : H = MvPolynomial.C (MvPolynomial.constantCoeff H) := by
      ext e; rw [MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp [← MvPolynomial.constantCoeff_eq]
      · rw [if_neg (Ne.symm he)]
        by_contra hc
        have h1 := hH_hom hc
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h1
        simp only [smul_eq_mul, mul_one] at h1
        apply he; ext i; fin_cases i <;> simp <;> omega
    exact hH_nu (by rw [hHc]; exact (isUnit_iff_ne_zero.mpr fun h0 ↦
      hH_ne (by rw [hHc, h0, map_zero])).map MvPolynomial.C)
  -- Helper: any real homogeneous divisor `R ∣ F` with `1 ≤ dR < d` contradicts `Irreducible f`!
  have hno_real_div : ∀ (R : MvPolynomial (Fin 3) ℂ) (dR : ℕ),
      R.IsHomogeneous dR → 1 ≤ dR → dR < d → conjPoly3 R = R → R ∣ F → False := by
    intro R dR hR_hom hdR_pos hdR_lt hR_conj ⟨Q, hRQ⟩
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hF_ne (by rw [hRQ, h0, mul_zero])
    have hR_ne : R ≠ 0 := fun h0 ↦ hF_ne (by rw [hRQ, h0, zero_mul])
    have hQ_conj : conjPoly3 Q = Q := by
      have h1 : R * conjPoly3 Q = R * Q := by
        rw [← hR_conj, ← map_mul, ← hRQ, hF_conj, hRQ]
      exact mul_left_cancel₀ hR_ne h1
    let r : MvPolynomial (Fin 2) ℝ := polyRe2 (dehomogC R)
    let q : MvPolynomial (Fin 2) ℝ := polyRe2 (dehomogC Q)
    have hr_map : MvPolynomial.map (algebraMap ℝ ℂ) r = dehomogC R :=
      map_polyRe2_of_real (dehomogC_real_of_conj hR_conj)
    have hq_map : MvPolynomial.map (algebraMap ℝ ℂ) q = dehomogC Q :=
      map_polyRe2_of_real (dehomogC_real_of_conj hQ_conj)
    have hfq : f = r * q := by
      have hmap : MvPolynomial.map (algebraMap ℝ ℂ) f =
          MvPolynomial.map (algebraMap ℝ ℂ) (r * q) := by
        rw [map_mul, hr_map, hq_map, ← map_mul, ← hRQ, dehomogC_homogenizeC]
      ext e
      have hc := congr_arg (fun q ↦ q.coeff e) hmap
      simpa [MvPolynomial.coeff_map] using hc
    have hr_nu : ¬ IsUnit r := fun hu ↦ by
      rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, hc, hce⟩
      have hdeR : dehomogC R = MvPolynomial.C (c : ℂ) := by
        rw [← hr_map, ← hce, MvPolynomial.map_C]; rfl
      have hR_eq : R = MvPolynomial.C (c : ℂ) * MvPolynomial.X 2 ^ dR := by
        apply eq_of_isHomogeneous_dehomogC_eq hR_hom
        · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (c : ℂ)).mul
            ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow dR)
        · rw [hdeR, map_mul, map_pow, show dehomogC (MvPolynomial.C (c : ℂ)) = MvPolynomial.C (c : ℂ) by
              simp [dehomogC],
            show dehomogC (MvPolynomial.X 2) = 1 by simp [dehomogC], one_pow, mul_one]
      have hX2_dvd_R : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ R := by
        rw [hR_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      exact hF_notX2 (dvd_trans hX2_dvd_R ⟨Q, hRQ⟩)
    have hq_nu : ¬ IsUnit q := fun hu ↦ by
      rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, hc, hce⟩
      have hdeQ : dehomogC Q = MvPolynomial.C (c : ℂ) := by
        rw [← hq_map, ← hce, MvPolynomial.map_C]; rfl
      have hQ_hom : Q.IsHomogeneous (d - dR) := by
        obtain ⟨a, b, ha, hb, hab⟩ := isHomogeneous_of_mul_homog hR_ne hQ_ne (hRQ ▸ hF_hom)
        have ha_eq : a = dR := by
          have h1 := ha.totalDegree hR_ne
          have h2 := hR_hom.totalDegree hR_ne
          omega
        rwa [show d - dR = b by omega]
      have hQ_eq : Q = MvPolynomial.C (c : ℂ) * MvPolynomial.X 2 ^ (d - dR) := by
        apply eq_of_isHomogeneous_dehomogC_eq hQ_hom
        · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (c : ℂ)).mul
            ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow (d - dR))
        · rw [hdeQ, map_mul, map_pow, show dehomogC (MvPolynomial.C (c : ℂ)) = MvPolynomial.C (c : ℂ) by
              simp [dehomogC],
            show dehomogC (MvPolynomial.X 2) = 1 by simp [dehomogC], one_pow, mul_one]
      have hX2_dvd_Q : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ Q := by
        rw [hQ_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      exact hF_notX2 (dvd_trans hX2_dvd_Q ⟨R, by rw [hRQ, mul_comm]⟩)
    rcases hf_irr.isUnit_or_isUnit hfq with h1 | h2
    · exact hr_nu h1
    · exact hq_nu h2
  -- Consider `G' := conjPoly3 G`.
  let G' : MvPolynomial (Fin 3) ℂ := conjPoly3 G
  have hG'_hom : G'.IsHomogeneous dG := conjPoly3_isHomogeneous hG_hom
  have hG'_dvd : G' ∣ F := by
    rw [← hF_conj, hFH, map_mul]; exact dvd_mul_right _ _
  by_cases hassoc : Associated G G'
  · -- `G` is real up to scalar!
    obtain ⟨c, hc_ne, hc_real⟩ := exists_scalar_real_of_dvd_conj hG_hom hG_irr.ne_zero
      (by rcases hassoc with ⟨u, hu⟩; exact ⟨u, hu.symm⟩)
    have hR_hom : (MvPolynomial.C c * G).IsHomogeneous dG := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul hG_hom
    have hR_dvd : MvPolynomial.C c * G ∣ F := by
      refine ⟨MvPolynomial.C c⁻¹ * H, ?_⟩
      rw [hFH]; ring_nf; rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
    exact hno_real_div (MvPolynomial.C c * G) dG hR_hom hdG_pos (by omega) hc_real hR_dvd
  · -- `G` and `G'` are coprime irreducible divisors of `F`, so `G * G' ∣ F` and `G * G'` is real!
    have hGp : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hG_irr
    have hG'_dvd_H : G' ∣ H := by
      have hG'_irr : Irreducible G' := by
        have h1 : ∀ a b, G' = a * b → IsUnit a ∨ IsUnit b := by
          intro a b hab
          have h2 : G = conjPoly3 a * conjPoly3 b := by
            rw [← conjPoly3_involutive G, hab, map_mul]
          rcases hG_irr.isUnit_or_isUnit h2 with ha | hb
          · left; rw [← conjPoly3_involutive a]; exact ha.map conjPoly3
          · right; rw [← conjPoly3_involutive b]; exact hb.map conjPoly3
        exact ⟨fun hu ↦ hG_irr.not_isUnit (by rw [← conjPoly3_involutive G]; exact hu.map conjPoly3), h1⟩
      have hG'p : Prime G' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hG'_irr
      rcases hG'p.dvd_or_dvd (hFH ▸ hG'_dvd) with h1 | h2
      · exfalso
        exact hassoc (associated_of_dvd_dvd
          (by rcases h1 with ⟨q, hq⟩
              rcases hG_irr.isUnit_or_isUnit hq with hu | hu
              · exact absurd hu hG'_irr.not_isUnit
              · exact ⟨hu.unit⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩) h1)
      · exact h2
    have hGG'_dvd : G * G' ∣ F := by
      rcases hG'_dvd_H with ⟨Q, hQ⟩
      exact ⟨Q, by rw [hFH, hQ]; ring⟩
    have hGG'_conj : conjPoly3 (G * G') = G * G' := by
      rw [map_mul, show conjPoly3 G' = G from conjPoly3_involutive G, mul_comm]
    have hGG'_hom : (G * G').IsHomogeneous (dG + dG) := hG_hom.mul hG'_hom
    by_cases hlt : dG + dG < d
    · exact hno_real_div (G * G') (dG + dG) hGG'_hom (by omega) hlt hGG'_conj hGG'_dvd
    · -- `dG + dG = d`, so `F = C c * (G * G')`! Then `G` and `G'` BOTH vanish on the infinite orbit `γ`!
      rcases hGG'_dvd with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hF_ne (by rw [hQ, h0, mul_zero])
      have hQ_deg0 : Q.totalDegree = 0 := by
        obtain ⟨a, b, ha, hb, hab⟩ := isHomogeneous_of_mul_homog
          (mul_ne_zero hG_irr.ne_zero (fun h0 ↦ hG_irr.ne_zero (by rw [← conjPoly3_involutive G, h0, map_zero])))
          hQ_ne (hQ ▸ hF_hom)
        have ha_eq : a = dG + dG := by
          have h1 := ha.totalDegree (mul_ne_zero hG_irr.ne_zero
            (fun h0 ↦ hG_irr.ne_zero (by rw [← conjPoly3_involutive G, h0, map_zero])))
          have h2 := hGG'_hom.totalDegree (mul_ne_zero hG_irr.ne_zero
            (fun h0 ↦ hG_irr.ne_zero (by rw [← conjPoly3_involutive G, h0, map_zero])))
          omega
        rw [hb.totalDegree hQ_ne]; omega
      have hQc : ∃ c : ℂ, c ≠ 0 ∧ Q = MvPolynomial.C c := by
        refine ⟨MvPolynomial.constantCoeff Q, fun h0 ↦ hQ_ne ?_, ?_⟩
        · ext e; rw [MvPolynomial.coeff_zero]
          by_cases he : e = 0
          · subst he; rwa [← MvPolynomial.constantCoeff_eq]
          · by_contra hc
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
            rw [hQ_deg0, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hle
            apply he; ext i; fin_cases i <;> simp <;> omega
        · ext e; rw [MvPolynomial.coeff_C]
          by_cases he : e = 0
          · subst he; simp [← MvPolynomial.constantCoeff_eq]
          · rw [if_neg (Ne.symm he)]
            by_contra hc
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
            rw [hQ_deg0, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hle
            apply he; ext i; fin_cases i <;> simp <;> omega
      obtain ⟨c, hc_ne, hQ_eq⟩ := hQc
      -- For every `t`, `G(γ t, 1) = 0` and `G'(γ t, 1) = 0`!
      have hG_on : ∀ t : ℝ, MvPolynomial.eval ![(γ t).1, (γ t).2, 1] G = 0 := by
        intro t
        have hF0 : MvPolynomial.eval ![(γ t).1, (γ t).2, 1] F = 0 := by
          rw [homogenizeC_eval_one, hfon t, Complex.ofReal_zero]
        rw [hQ, hQ_eq, map_mul, map_mul, MvPolynomial.eval_C] at hF0
        have hmul0 := (mul_eq_zero.mp hF0).resolve_right hc_ne
        have hG'_val : MvPolynomial.eval ![(γ t).1, (γ t).2, 1] G' =
            starRingEnd ℂ (MvPolynomial.eval ![(γ t).1, (γ t).2, 1] G) := by
          dsimp [G', conjPoly3]
          rw [MvPolynomial.eval_map]
          have : ∀ P : MvPolynomial (Fin 3) ℂ,
              MvPolynomial.eval₂ (starRingEnd ℂ) ![(γ t).1, (γ t).2, 1] P =
                starRingEnd ℂ (MvPolynomial.eval ![(γ t).1, (γ t).2, 1] P) := fun P ↦ by
            induction P using MvPolynomial.induction_on with
            | C z => simp
            | add p q hp hq => simp [map_add, hp, hq]
            | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; fin_cases i <;> simp
          exact this G
        rw [hG'_val] at hmul0
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact h1
        · exact (map_eq_zero (starRingEnd ℂ)).mp h2
      let g_re : MvPolynomial (Fin 2) ℝ := polyRe2 (dehomogC G)
      let g_im : MvPolynomial (Fin 2) ℝ := polyRe2 (MvPolynomial.C (-Complex.I) * dehomogC G)
      have hdeG_ne : dehomogC G ≠ 0 := fun h0 ↦ by
        have hG0 := eq_of_isHomogeneous_dehomogC_eq hG_hom (MvPolynomial.isHomogeneous_zero _ _ _) (by simpa using h0)
        exact hG_irr.ne_zero hG0
      have hre_or_im : g_re ≠ 0 ∨ g_im ≠ 0 := by
        by_contra h0; push Not at h0
        apply hdeG_ne; ext e; rw [MvPolynomial.coeff_zero]
        have h1 : ((dehomogC G).coeff e).re = 0 := by
          have := congr_arg (fun q ↦ q.coeff e) h0.1
          simpa [g_re, polyRe2] using this
        have h2 : ((dehomogC G).coeff e).im = 0 := by
          have := congr_arg (fun q ↦ q.coeff e) h0.2
          simpa [g_im, polyRe2, MvPolynomial.coeff_C_mul] using this
        exact Complex.ext h1 h2
      have hdeg_deG : ∀ R : MvPolynomial (Fin 3) ℂ, R.IsHomogeneous dG →
          (polyRe2 (dehomogC R)).totalDegree ≤ dG := by
        intro R hR
        rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro e he
        rw [MvPolynomial.mem_support_iff] at he
        have hce : (dehomogC R).coeff e ≠ 0 := fun h0 ↦ by
          apply he; simp [polyRe2, h0]
        rw [R.as_sum, map_sum, MvPolynomial.coeff_sum] at hce
        obtain ⟨m, hm, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hce
        simp only [dehomogC, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one] at hm_ne
        rw [MvPolynomial.coeff_C_mul] at hm_ne
        have hmon : MvPolynomial.X (0 : Fin 2) ^ m 0 * MvPolynomial.X 1 ^ m 1 =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1)) (1 : ℂ) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial] at hm_ne
        split_ifs at hm_ne with hEq
        · have hm_deg := hR (MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hm_deg
          simp only [smul_eq_mul, mul_one] at hm_deg
          rw [← hEq, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          simp; omega
        · exact absurd (mul_zero _) hm_ne
      -- Pick whichever of `g_re`, `g_im` is nonzero: it vanishes on `γ` and has degree `≤ dG < d`!
      have hcontra_small : ∀ g0 : MvPolynomial (Fin 2) ℝ, g0 ≠ 0 → g0.totalDegree ≤ dG →
          (∀ t : ℝ, MvPolynomial.eval ![(γ t).1, (γ t).2] g0 = 0) → False := by
        intro g0 hg0_ne hg0_deg hg0_on
        by_cases hdeg0 : g0.totalDegree = 0
        · have hg0c : g0 = MvPolynomial.C (MvPolynomial.constantCoeff g0) := by
            ext e; rw [MvPolynomial.coeff_C]
            by_cases he : e = 0
            · subst he; simp [← MvPolynomial.constantCoeff_eq]
            · rw [if_neg (Ne.symm he)]
              by_contra hc
              have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
              rw [hdeg0, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
              apply he; ext i; fin_cases i <;> simp <;> omega
          have h0 := hg0_on 0
          rw [hg0c, MvPolynomial.eval_C] at h0
          exact hg0_ne (by rw [hg0c, h0, map_zero])
        · have hnot_dvd : ¬ (f ∣ g0) := fun ⟨q, hq⟩ ↦ by
            have hq_ne : q ≠ 0 := fun h0 ↦ hg0_ne (by rw [hq, h0, mul_zero])
            obtain ⟨c0, hc0⟩ := Infinite.exists_notMem_finset
              ((topHomPoly f f.totalDegree).roots.toFinset ∪ (topHomPoly q q.totalDegree).roots.toFinset)
            have hcf : (topHomPoly f f.totalDegree).eval c0 ≠ 0 := fun h0 ↦ hc0 (Finset.mem_union_left _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (topHomPoly_ne_zero hf_irr.ne_zero)).mpr h0)))
            have hcq : (topHomPoly q q.totalDegree).eval c0 ≠ 0 := fun h0 ↦ hc0 (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (topHomPoly_ne_zero hq_ne)).mpr h0)))
            have hpf_deg : (mv2RealToPolyY (shearMv2 c0 f)).natDegree = d := by
              apply le_antisymm
              · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
                rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c0 f) k with h | h
                · omega
                · exact h
              · exact Polynomial.le_natDegree_of_ne_zero (by
                  rw [mv2RealToPolyY_shearMv2_coeff_top (le_refl d) c0]; exact Polynomial.C_ne_zero.mpr hcf)
            have hpq_deg : (mv2RealToPolyY (shearMv2 c0 q)).natDegree = q.totalDegree := by
              apply le_antisymm
              · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
                rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c0 q) k with h | h
                · omega
                · exact h
              · exact Polynomial.le_natDegree_of_ne_zero (by
                  rw [mv2RealToPolyY_shearMv2_coeff_top (le_refl q.totalDegree) c0]; exact Polynomial.C_ne_zero.mpr hcq)
            have hpf_ne : mv2RealToPolyY (shearMv2 c0 f) ≠ 0 := fun h0 ↦ by
              rw [h0, Polynomial.natDegree_zero] at hpf_deg; omega
            have hpq_ne : mv2RealToPolyY (shearMv2 c0 q) ≠ 0 := fun h0 ↦ by
              have hc' := congr_arg (fun p ↦ Polynomial.coeff p q.totalDegree) h0
              rw [Polynomial.coeff_zero, mv2RealToPolyY_shearMv2_coeff_top (le_refl q.totalDegree) c0] at hc'
              exact Polynomial.C_ne_zero.mpr hcq hc'.symm
            have hpg_deg : (mv2RealToPolyY (shearMv2 c0 g0)).natDegree ≤ g0.totalDegree := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
              rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c0 g0) k with h | h
              · omega
              · exact h
            have hmul : mv2RealToPolyY (shearMv2 c0 g0) =
                mv2RealToPolyY (shearMv2 c0 f) * mv2RealToPolyY (shearMv2 c0 q) := by
              rw [hq, map_mul, map_mul]
            rw [hmul, Polynomial.natDegree_mul hpf_ne hpq_ne, hpf_deg, hpq_deg] at hpg_deg
            omega
          exact not_eval_eq_zero_on_periodicOrbit hper hf_irr (by omega) hg0_ne (by omega)
            hnot_dvd hfon hg0_on
      have hre_eval : ∀ (P : MvPolynomial (Fin 2) ℂ) (x y : ℝ),
          MvPolynomial.eval ![x, y] (polyRe2 P) = (MvPolynomial.eval ![(x : ℂ), (y : ℂ)] P).re := by
        intro P x y
        rw [P.as_sum]
        have hre_sum : polyRe2 (∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e)) =
            ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e).re := by
          ext m; simp [polyRe2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Complex.re_sum]
        rw [hre_sum, map_sum, map_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      rcases hre_or_im with hre | him
      · exact hcontra_small g_re hre (hdeg_deG G hG_hom) (fun t ↦ by
          rw [hre_eval, eval_dehomogC, hG_on t, Complex.zero_re])
      · have hCG_hom : (MvPolynomial.C (-Complex.I) * G).IsHomogeneous dG := by
          simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (-Complex.I)).mul hG_hom
        have hde_eq : dehomogC (MvPolynomial.C (-Complex.I) * G) =
            MvPolynomial.C (-Complex.I) * dehomogC G := by simp [dehomogC]
        exact hcontra_small g_im him (by rw [show g_im = polyRe2 (dehomogC (MvPolynomial.C (-Complex.I) * G)) by
            simp [g_im, hde_eq]]; exact hdeg_deG _ hCG_hom) (fun t ↦ by
          rw [hre_eval, map_mul, MvPolynomial.eval_C, eval_dehomogC, hG_on t, mul_zero, Complex.zero_re])

/-- If `f ∈ ℝ[x, y]` is irreducible, `X`-invariant, and vanishes on a periodic orbit `γ`, then
`F = homogenizeC f.totalDegree f` is `ω`-invariant for any saturated foliation `ω` induced by `X`. -/
lemma homogenizeC_isInvariantCurve {m m' : ℕ} (X : PlanarPolyVF) (ω : HomogOneForm m')
    (hind : X.InducesSaturatedFoliation m m' ω)
    {f K : MvPolynomial (Fin 2) ℝ} (hf_irr : Irreducible f)
    (hinv : X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f = K * f)
    {T : ℝ} {γ : ℝ → ℝ × ℝ} (hper : X.IsPeriodicOrbit T γ)
    (hfon : ∀ t : ℝ, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0) :
    ω.IsInvariantCurve (homogenizeC f.totalDegree f) := by
  set d := f.totalDegree
  set F : MvPolynomial (Fin 3) ℂ := homogenizeC d f
  have hF_irr : Irreducible F := homogenizeC_irreducible_of_periodicOrbit X hf_irr hper hfon
  have hF_hom : F.IsHomogeneous d := homogenizeC_isHomogeneous le_rfl
  have hF_notX2 : ¬ ((MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ F) :=
    homogenizeC_not_dvd_X2 hf_irr.ne_zero
  rcases hind with ⟨_, H, hH_ne, hH_hom, hbr⟩
  have hde_HA : dehomogC (H * ω.A) = MvPolynomial.map (algebraMap ℝ ℂ) X.Q := by
    rcases hbr with ⟨h1, _, _⟩ | ⟨p, q, r, _, _, _, _, hQ, h1, _, _⟩
    · have := congr_arg dehomogC h1
      simp only [map_mul, show dehomogC (MvPolynomial.X 2) = 1 by simp [dehomogC], one_mul,
        dehomogC_homogenizeC] at this
      exact this
    · have := congr_arg dehomogC h1
      simp only [map_add, map_mul, show dehomogC (MvPolynomial.X 2) = 1 by simp [dehomogC],
        show dehomogC (MvPolynomial.X 1) = MvPolynomial.X 1 by simp [dehomogC],
        one_mul, dehomogC_homogenizeC] at this
      rw [this, hQ]; simp
  have hde_HB : dehomogC (H * ω.B) = -(MvPolynomial.map (algebraMap ℝ ℂ) X.P) := by
    rcases hbr with ⟨_, h2, _⟩ | ⟨p, q, r, _, _, _, hP, _, _, h2, _⟩
    · have := congr_arg dehomogC h2
      simp only [map_neg, map_mul, show dehomogC (MvPolynomial.X 2) = 1 by simp [dehomogC],
        one_mul, dehomogC_homogenizeC] at this
      exact this
    · have := congr_arg dehomogC h2
      simp only [map_neg, map_add, map_mul, show dehomogC (MvPolynomial.X 2) = 1 by simp [dehomogC],
        show dehomogC (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [dehomogC],
        one_mul, dehomogC_homogenizeC] at this
      rw [this, hP]; simp
  -- Step 1: `F ∣ H * (ω.A * F_Y - ω.B * F_X)` by `dvd_homog_of_dehomogC_dvd`.
  have hdvd_H : F ∣ H * (ω.A * MvPolynomial.pderiv 1 F - ω.B * MvPolynomial.pderiv 0 F) := by
    have hP_hom : (H * (ω.A * MvPolynomial.pderiv 1 F - ω.B * MvPolynomial.pderiv 0 F)).IsHomogeneous
        ((m - m') + ((m' + 1) + (d - 1))) :=
      hH_hom.mul ((ω.homA.mul (isHomogeneous_pderiv_fin3 hF_hom 1)).sub
        (ω.homB.mul (isHomogeneous_pderiv_fin3 hF_hom 0)))
    refine dvd_homog_of_dehomogC_dvd hF_irr hF_hom hP_hom hF_notX2 ?_
    refine ⟨MvPolynomial.map (algebraMap ℝ ℂ) K, ?_⟩
    have h1 : dehomogC (H * (ω.A * MvPolynomial.pderiv 1 F - ω.B * MvPolynomial.pderiv 0 F)) =
        dehomogC (H * ω.A) * dehomogC (MvPolynomial.pderiv 1 F) -
          dehomogC (H * ω.B) * dehomogC (MvPolynomial.pderiv 0 F) := by
      have : H * (ω.A * MvPolynomial.pderiv 1 F - ω.B * MvPolynomial.pderiv 0 F) =
          (H * ω.A) * MvPolynomial.pderiv 1 F - (H * ω.B) * MvPolynomial.pderiv 0 F := by ring
      rw [this, map_sub, map_mul, map_mul]
    rw [h1, hde_HA, hde_HB, dehomogC_pderiv_zero, dehomogC_pderiv_one, dehomogC_homogenizeC]
    have hpd0 : MvPolynomial.pderiv 0 (MvPolynomial.map (algebraMap ℝ ℂ) f) =
        MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.pderiv 0 f) := by
      ext e; simp [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
    have hpd1 : MvPolynomial.pderiv 1 (MvPolynomial.map (algebraMap ℝ ℂ) f) =
        MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.pderiv 1 f) := by
      ext e; simp [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
    rw [hpd0, hpd1]
    have hmap := congr_arg (MvPolynomial.map (algebraMap ℝ ℂ)) hinv
    simp only [map_add, map_mul] at hmap
    linear_combination hmap
  -- Step 2: `¬ (F ∣ H)`, since otherwise `H` vanishes on `γ`, forcing `X.evalAt (γ 0) = 0`!
  have hF_notH : ¬ (F ∣ H) := by
    intro ⟨Q, hQ⟩
    have hH0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2, 1] H = 0 := by
      rw [hQ, map_mul, homogenizeC_eval_one, hfon 0, Complex.ofReal_zero, zero_mul]
    have hQ0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] X.Q = 0 := by
      have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hde_HA
      rw [eval_dehomogC, map_mul, hH0, zero_mul] at h1
      have h2 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] (MvPolynomial.map (algebraMap ℝ ℂ) X.Q) =
          ((MvPolynomial.eval ![(γ 0).1, (γ 0).2] X.Q : ℝ) : ℂ) := by
        rw [MvPolynomial.eval_map]; exact (MvPolynomial.eval_eq_eval₂ _ _ _).symm ▸ by
          induction X.Q using MvPolynomial.induction_on with
          | C r => simp
          | add a b ha hb => simp [map_add, ha, hb]
          | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha]; fin_cases i <;> simp
      rw [h2] at h1
      exact Complex.ofReal_eq_zero.mp h1.symm
    have hP0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] X.P = 0 := by
      have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hde_HB
      rw [eval_dehomogC, map_mul, hH0, zero_mul] at h1
      have h2 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] (MvPolynomial.map (algebraMap ℝ ℂ) X.P) =
          ((MvPolynomial.eval ![(γ 0).1, (γ 0).2] X.P : ℝ) : ℂ) := by
        rw [MvPolynomial.eval_map]; induction X.P using MvPolynomial.induction_on with
        | C r => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha]; fin_cases i <;> simp
      rw [map_neg, h2] at h1
      exact Complex.ofReal_eq_zero.mp (neg_eq_zero.mp h1.symm)
    exact periodicOrbit_evalAt_ne_zero X hper 0 (Prod.ext hP0 hQ0)
  have hFp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr
  have hAB : F ∣ (ω.A * MvPolynomial.pderiv 1 F - ω.B * MvPolynomial.pderiv 0 F) :=
    (hFp.dvd_or_dvd hdvd_H).resolve_left hF_notH
  -- Step 3: Deduce the other two `IsInvariantCurve` divisibilities from Euler's identities!
  have heulF : MvPolynomial.X 0 * MvPolynomial.pderiv 0 F +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 F +
      MvPolynomial.X 2 * MvPolynomial.pderiv 2 F = (d : MvPolynomial (Fin 3) ℂ) * F := by
    have := prop_5_1_euler_homogeneous F d hF_hom
    rwa [Fin.sum_univ_three] at this
  have hBC : F ∣ (ω.B * MvPolynomial.pderiv 2 F - ω.C * MvPolynomial.pderiv 1 F) := by
    have hid : MvPolynomial.X 2 * (ω.B * MvPolynomial.pderiv 2 F - ω.C * MvPolynomial.pderiv 1 F) =
        (d : MvPolynomial (Fin 3) ℂ) * ω.B * F +
        MvPolynomial.X 0 * (ω.A * MvPolynomial.pderiv 1 F - ω.B * MvPolynomial.pderiv 0 F) := by
      linear_combination ω.B * heulF - MvPolynomial.pderiv 1 F * ω.euler
    have hdvd : F ∣ MvPolynomial.X 2 * (ω.B * MvPolynomial.pderiv 2 F - ω.C * MvPolynomial.pderiv 1 F) := by
      rw [hid]
      exact dvd_add (dvd_mul_left F _) (dvd_mul_of_dvd_right hAB _)
    exact (hFp.dvd_or_dvd hdvd).resolve_left hF_notX2
  have hCA : F ∣ (ω.C * MvPolynomial.pderiv 0 F - ω.A * MvPolynomial.pderiv 2 F) := by
    have hid : MvPolynomial.X 2 * (ω.C * MvPolynomial.pderiv 0 F - ω.A * MvPolynomial.pderiv 2 F) =
        -((d : MvPolynomial (Fin 3) ℂ) * ω.A * F) +
        MvPolynomial.X 1 * (ω.A * MvPolynomial.pderiv 1 F - ω.B * MvPolynomial.pderiv 0 F) := by
      linear_combination -ω.A * heulF + MvPolynomial.pderiv 0 F * ω.euler
    have hdvd : F ∣ MvPolynomial.X 2 * (ω.C * MvPolynomial.pderiv 0 F - ω.A * MvPolynomial.pderiv 2 F) := by
      rw [hid]
      exact dvd_add (dvd_neg.mpr (dvd_mul_left F _)) (dvd_mul_of_dvd_right hAB _)
    exact (hFp.dvd_or_dvd hdvd).resolve_left hF_notX2
  exact ⟨hBC, hCA, hAB⟩

/-! ## 5. Line at Infinity `L_∞` Invariance When `m' = m` and `X.IsStandardDeg m` -/

lemma X2_dvd_homogenizeC_succ {m : ℕ} {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ m) :
    (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ homogenizeC (m + 1) f := by
  unfold homogenizeC
  refine Finset.dvd_sum fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ m := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    omega
  refine ⟨MvPolynomial.monomial
    (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (m - (e 0 + e 1)))
    ((f.coeff e : ℝ) : ℂ), ?_⟩
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  congr 1
  ext i; fin_cases i <;> simp <;> omega

lemma isInvariantCurve_X2_of_standard_eq_deg {m : ℕ}
    (X : PlanarPolyVF) (ω : HomogOneForm m)
    (hstd : X.IsStandardDeg m)
    (hind : X.InducesSaturatedFoliation m m ω) :
    ω.IsInvariantCurve (MvPolynomial.X 2) := by
  rcases hind with ⟨_, H, hH_ne, hH_hom, hbr⟩
  rw [Nat.sub_self] at hH_hom
  -- `H` is homogeneous of degree 0 and nonzero, hence a unit `C c`!
  have hH_unit : IsUnit H := by
    have hHc : H = MvPolynomial.C (MvPolynomial.constantCoeff H) := by
      ext e; rw [MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp [← MvPolynomial.constantCoeff_eq]
      · rw [if_neg (Ne.symm he)]
        by_contra hc
        have h1 := hH_hom hc
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h1
        simp only [smul_eq_mul, mul_one] at h1
        apply he; ext i; fin_cases i <;> simp <;> omega
    have hc_ne : MvPolynomial.constantCoeff H ≠ 0 := fun h0 ↦ hH_ne (by rw [hHc, h0, map_zero])
    rw [hHc]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
  have hP_deg : X.P.totalDegree ≤ m := by rw [← hstd]; exact le_max_left _ _
  have hQ_deg : X.Q.totalDegree ≤ m := by rw [← hstd]; exact le_max_right _ _
  have hX2_A : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ ω.A := by
    rcases hbr with ⟨h1, _, _⟩ | ⟨p, q, r, hp_deg, hq_deg, hr, hP, _, h1, _, _⟩
    · have hX2_ne : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ≠ 0 := MvPolynomial.X_ne_zero 2
      have hHA : H * ω.A = homogenizeC (m + 1) X.Q := mul_left_cancel₀ hX2_ne h1
      have hdvd : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ H * ω.A := by
        rw [hHA]; exact X2_dvd_homogenizeC_succ hQ_deg
      exact (IsUnit.dvd_mul_left hH_unit).mp hdvd
    · have hr0 : r = 0 := by
        rcases hr with rfl | hr_hom
        · rfl
        · by_contra hr_ne
          have hsupp := MvPolynomial.support_nonempty.mpr hr_ne
          obtain ⟨e, he⟩ := hsupp
          have he_deg := hr_hom (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at he_deg
          simp only [smul_eq_mul, mul_one] at he_deg
          let e' : Fin 2 →₀ ℕ := e + Finsupp.single 0 1
          have hcP : X.P.coeff e' = r.coeff e := by
            rw [hP, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul]
            have hle : Finsupp.single (0 : Fin 2) 1 ≤ e' := by intro i; fin_cases i <;> simp [e']
            have hsub : e' - Finsupp.single 0 1 = e := by ext i; fin_cases i <;> simp [e']
            have hp0 : p.coeff e' = 0 := by
              by_contra hpc
              have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hpc)
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
              simp [e'] at h1; omega
            rw [hp0, zero_add, if_pos hle, hsub]
          have hmem : e' ∈ X.P.support := by
            rw [MvPolynomial.mem_support_iff, hcP]; exact MvPolynomial.mem_support_iff.mp he
          have h1 := MvPolynomial.le_totalDegree hmem
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
          simp [e'] at h1; omega
      have hhom0 : homogenizeC m r = 0 := by rw [hr0]; simp [homogenizeC]
      rw [hhom0, mul_zero, add_zero] at h1
      exact (IsUnit.dvd_mul_left hH_unit).mp ⟨homogenizeC m q, h1⟩
  have hX2_B : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ ω.B := by
    rcases hbr with ⟨_, h2, _⟩ | ⟨p, q, r, hp_deg, hq_deg, hr, hP, _, _, h2, _⟩
    · have hX2_ne : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ≠ 0 := MvPolynomial.X_ne_zero 2
      have hHB : H * ω.B = -homogenizeC (m + 1) X.P := by
        apply mul_left_cancel₀ hX2_ne; rw [h2, mul_neg]
      have hdvd : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ H * ω.B := by
        rw [hHB]; exact dvd_neg.mpr (X2_dvd_homogenizeC_succ hP_deg)
      exact (IsUnit.dvd_mul_left hH_unit).mp hdvd
    · have hr0 : r = 0 := by
        rcases hr with rfl | hr_hom
        · rfl
        · by_contra hr_ne
          obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hr_ne
          have he_deg := hr_hom (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at he_deg
          simp only [smul_eq_mul, mul_one] at he_deg
          let e' : Fin 2 →₀ ℕ := e + Finsupp.single 0 1
          have hcP : X.P.coeff e' = r.coeff e := by
            rw [hP, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul]
            have hle : Finsupp.single (0 : Fin 2) 1 ≤ e' := by intro i; fin_cases i <;> simp [e']
            have hsub : e' - Finsupp.single 0 1 = e := by ext i; fin_cases i <;> simp [e']
            have hp0 : p.coeff e' = 0 := by
              by_contra hpc
              have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hpc)
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
              simp [e'] at h1; omega
            rw [hp0, zero_add, if_pos hle, hsub]
          have hmem : e' ∈ X.P.support := by
            rw [MvPolynomial.mem_support_iff, hcP]; exact MvPolynomial.mem_support_iff.mp he
          have h1 := MvPolynomial.le_totalDegree hmem
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
          simp [e'] at h1; omega
      have hhom0 : homogenizeC m r = 0 := by rw [hr0]; simp [homogenizeC]
      rw [hhom0, mul_zero, add_zero] at h2
      exact (IsUnit.dvd_mul_left hH_unit).mp ⟨-homogenizeC m p, by rw [h2]; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
      mul_one, mul_zero, sub_zero]
    exact hX2_B
  · simp only [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      mul_one, mul_zero, zero_sub]
    exact dvd_neg.mpr hX2_A
  · simp only [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
      mul_zero, sub_zero]
    exact dvd_zero _

/-! ## 6. Product Invariance and Squarefreeness -/

lemma isInvariantCurve_mul {m' : ℕ} (ω : HomogOneForm m')
    {F G : MvPolynomial (Fin 3) ℂ}
    (hF : ω.IsInvariantCurve F) (hG : ω.IsInvariantCurve G)
    (hcop : ∀ H : MvPolynomial (Fin 3) ℂ, H ∣ F → H ∣ G → IsUnit H) :
    ω.IsInvariantCurve (F * G) := by
  have hstep : ∀ s t : Fin 3,
      F ∣ (ω.comp s * MvPolynomial.pderiv t F - ω.comp t * MvPolynomial.pderiv s F) →
      G ∣ (ω.comp s * MvPolynomial.pderiv t G - ω.comp t * MvPolynomial.pderiv s G) →
      F * G ∣ (ω.comp s * MvPolynomial.pderiv t (F * G) - ω.comp t * MvPolynomial.pderiv s (F * G)) := by
    intro s t hFs hGs
    have hid : ω.comp s * MvPolynomial.pderiv t (F * G) - ω.comp t * MvPolynomial.pderiv s (F * G) =
        G * (ω.comp s * MvPolynomial.pderiv t F - ω.comp t * MvPolynomial.pderiv s F) +
        F * (ω.comp s * MvPolynomial.pderiv t G - ω.comp t * MvPolynomial.pderiv s G) := by
      rw [Derivation.leibniz, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [hid]
    exact dvd_add (mul_dvd_mul_left G hFs |> fun h ↦ by rwa [mul_comm G F] at h)
      (mul_dvd_mul_left F hGs)
  exact ⟨hstep 1 2 hF.1 hG.1, hstep 2 0 hF.2.1 hG.2.1, hstep 0 1 hF.2.2 hG.2.2⟩

lemma isInvariantCurve_finset_prod {m' : ℕ} {ι : Type*} [DecidableEq ι]
    (ω : HomogOneForm m') (s : Finset ι) (F : ι → MvPolynomial (Fin 3) ℂ)
    (hinv : ∀ i ∈ s, ω.IsInvariantCurve (F i)) :
    ω.IsInvariantCurve (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨one_dvd _, one_dvd _, one_dvd _⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hFa := hinv a (Finset.mem_insert_self a s)
    have hFs := ih (fun i hi ↦ hinv i (Finset.mem_insert_of_mem hi))
    have hstep : ∀ (u v : Fin 3),
        F a ∣ (ω.comp u * MvPolynomial.pderiv v (F a) - ω.comp v * MvPolynomial.pderiv u (F a)) →
        (∏ i ∈ s, F i) ∣ (ω.comp u * MvPolynomial.pderiv v (∏ i ∈ s, F i) -
          ω.comp v * MvPolynomial.pderiv u (∏ i ∈ s, F i)) →
        F a * (∏ i ∈ s, F i) ∣ (ω.comp u * MvPolynomial.pderiv v (F a * ∏ i ∈ s, F i) -
          ω.comp v * MvPolynomial.pderiv u (F a * ∏ i ∈ s, F i)) := by
      intro u v h1 h2
      have hid : ω.comp u * MvPolynomial.pderiv v (F a * ∏ i ∈ s, F i) -
          ω.comp v * MvPolynomial.pderiv u (F a * ∏ i ∈ s, F i) =
          (∏ i ∈ s, F i) * (ω.comp u * MvPolynomial.pderiv v (F a) - ω.comp v * MvPolynomial.pderiv u (F a)) +
          F a * (ω.comp u * MvPolynomial.pderiv v (∏ i ∈ s, F i) -
            ω.comp v * MvPolynomial.pderiv u (∏ i ∈ s, F i)) := by
        rw [Derivation.leibniz, Derivation.leibniz]; simp only [smul_eq_mul]; ring
      rw [hid]
      exact dvd_add (by rw [mul_comm (F a)]; exact mul_dvd_mul_left _ h1) (mul_dvd_mul_left _ h2)
    exact ⟨hstep 1 2 hFa.1 hFs.1, hstep 2 0 hFa.2.1 hFs.2.1, hstep 0 1 hFa.2.2 hFs.2.2⟩

lemma squarefree_finset_prod_of_irred {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → MvPolynomial (Fin 3) ℂ)
    (hirr : ∀ i ∈ s, Irreducible (F i))
    (hna : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (F i) (F j)) :
    Squarefree (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using squarefree_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hFa : Irreducible (F a) := hirr a (Finset.mem_insert_self a s)
    have hFs : Squarefree (∏ i ∈ s, F i) :=
      ih (fun i hi ↦ hirr i (Finset.mem_insert_of_mem hi))
         (fun i hi j hj hij ↦ hna i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hFa_sq : Squarefree (F a) := hFa.squarefree
    have hcop : IsRelPrime (F a) (∏ i ∈ s, F i) := by
      intro d hd1 hd2
      by_contra hnu
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu
        (fun h0 ↦ hFa.ne_zero (zero_dvd_iff.mp (h0 ▸ hd1)))
      have hp_p : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hp_Fa : Associated p (F a) := by
        rcases dvd_trans hp_dvd hd1 with ⟨q, hq⟩
        rcases hFa.isUnit_or_isUnit hq with hu | hu
        · exact absurd hu hp_irr.not_isUnit
        · exact ⟨hu.unit, hq.symm⟩
      have hp_prod : p ∣ ∏ i ∈ s, F i := dvd_trans hp_dvd hd2
      obtain ⟨i, hi, hpi⟩ := hp_p.dvd_finset_prod_iff.mp hp_prod
      have hFi : Irreducible (F i) := hirr i (Finset.mem_insert_of_mem hi)
      have hp_Fi : Associated p (F i) := by
        rcases hpi with ⟨q, hq⟩
        rcases hFi.isUnit_or_isUnit hq with hu | hu
        · exact absurd hu hp_irr.not_isUnit
        · exact ⟨hu.unit, hq.symm⟩
      exact hna a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi)) (hp_Fa.symm.trans hp_Fi)
    exact Squarefree.mul hcop hFa_sq hFs

/-! ## 7. Theorem 1.2 (Part 1): Sharp Upper Bound for Standard Planar Systems (`r ≡ 0`) -/

/-- **Theorem 1.2 (Upper Bound)**: Every standard real planar polynomial vector field `X` of
affine degree `m ≥ 1` whose saturated projective foliation `ω` of degree `m' ≤ m` has only
non-dicritical invariant algebraic curves has finitely many algebraic limit cycles, and at most
`Hnodal m` of them. -/
theorem theorem_1_2_standard_upper_bound {m : ℕ} (hm : 1 ≤ m)
    (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m')
    (hstd : X.IsStandardDeg m) (hm' : m' ≤ m)
    (hind : X.InducesSaturatedFoliation m m' ω)
    (hnd_all : ∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
      ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) :
    X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard ≤ Hnodal m := by
  classical
  refine finite_and_ncard_le_of_inj_bound fun N Γ hΓ_mem hΓ_inj ↦ ?_
  by_cases hN0 : N = 0
  · omega
  have hN_pos : 0 < N := by omega
  -- Extract `(T_a, γ_a)` for each `a : Fin N`.
  have hex_orb : ∀ a : Fin N, ∃ T γ, X.IsAlgebraicLimitCycle T γ ∧ Γ a = Set.range γ := fun a ↦
    hΓ_mem a
  choose T γ halc hΓ_eq using hex_orb
  -- Case 1: `m' = 0` (radial foliation admits no periodic orbits).
  by_cases hm'0 : m' = 0
  · subst hm'0
    exact absurd (halc ⟨0, hN_pos⟩).1.1 (not_isPeriodicOrbit_of_foliationDeg_zero X ω hind)
  have hm'_pos : 1 ≤ m' := by omega
  -- For each `a : Fin N`, pick an irreducible real invariant `f_a` vanishing on `γ a`.
  have hex_f : ∀ a : Fin N, ∃ f Kf : MvPolynomial (Fin 2) ℝ,
      Irreducible f ∧ 1 ≤ f.totalDegree ∧
      X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f = Kf * f ∧
      ∀ t : ℝ, MvPolynomial.eval ![(γ a t).1, (γ a t).2] f = 0 :=
    fun a ↦ exists_irred_invariant_on_periodicOrbit X (halc a)
  choose f Kf hf_irr hf_deg hf_inv hf_on using hex_f
  -- Group `Fin N` by the equivalence relation `Associated (f a) (f b)`.
  let rep : Fin N → Fin N := fun a ↦
    Finset.min' (Finset.univ.filter (fun b : Fin N ↦ Associated (f a) (f b)))
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Associated.refl _⟩⟩
  have hrep_assoc : ∀ a : Fin N, Associated (f a) (f (rep a)) := fun a ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hrep_eq : ∀ a b : Fin N, Associated (f a) (f b) ↔ rep a = rep b := by
    intro a b
    constructor
    · intro hab
      have hfilt : Finset.univ.filter (fun c : Fin N ↦ Associated (f a) (f c)) =
          Finset.univ.filter (fun c : Fin N ↦ Associated (f b) (f c)) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hac ↦ hab.symm.trans hac, fun hbc ↦ hab.trans hbc⟩
      dsimp [rep]; congr 1
    · intro heq
      have h1 := hrep_assoc a
      have h2 := hrep_assoc b
      rw [heq] at h1
      exact h1.trans h2.symm
  let R : Finset (Fin N) := Finset.univ.image rep
  -- Pairwise non-associated on `R`:
  have hR_na : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ¬ Associated (f a) (f b) := by
    intro a ha b hb hab hassoc
    rcases Finset.mem_image.mp ha with ⟨a₀, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b₀, _, rfl⟩
    have h1 : Associated (f a₀) (f b₀) :=
      (hrep_assoc a₀).trans (hassoc.trans (hrep_assoc b₀).symm)
    exact hab ((hrep_eq a₀ b₀).mp h1)
  -- Harnack bound on each fiber `{b : Fin N | rep b = a}` for `a ∈ R`:
  have hfiber_le : ∀ a ∈ R, (Finset.univ.filter (fun b : Fin N ↦ rep b = a)).card ≤
      hBound (f a).totalDegree := by
    intro a ha
    let S_a := Finset.univ.filter (fun b : Fin N ↦ rep b = a)
    let e : Fin S_a.card ≃ S_a := S_a.equivFin.symm
    have hon_a : ∀ i : Fin S_a.card, ∀ t : ℝ,
        MvPolynomial.eval ![(γ (e i).1 t).1, (γ (e i).1 t).2] (f a) = 0 := by
      intro i t
      have hmem := (Finset.mem_filter.mp (e i).2).2
      have hassoc : Associated (f (e i).1) (f a) := by
        rw [← hmem]; exact hrep_assoc (e i).1
      rcases hassoc with ⟨u, hu⟩
      have h0 := hf_on (e i).1 t
      rw [← hu, map_mul, h0, zero_mul]
    have hdist_a : ∀ i j : Fin S_a.card, i ≠ j →
        Set.range (γ (e i).1) ≠ Set.range (γ (e j).1) := by
      intro i j hij hEq
      have h1 : Γ (e i).1 = Γ (e j).1 := by rw [hΓ_eq, hΓ_eq, hEq]
      exact hij (e.injective (Subtype.ext (hΓ_inj h1)))
    exact harnack_periodicOrbits_on_irred X (hf_irr a) (hf_deg a)
      (fun i ↦ T (e i).1) (fun i ↦ γ (e i).1)
      (fun i ↦ (halc (e i).1).1.1) hon_a hdist_a
  -- Sum over `R` and apply Lemma 2.4 (`lemma_2_4_hBound_mono_superadd`):
  set D : ℕ := ∑ a ∈ R, (f a).totalDegree
  have hN_le_hD : N ≤ hBound D := by
    have hpart : N = ∑ a ∈ R, (Finset.univ.filter (fun b : Fin N ↦ rep b = a)).card := by
      rw [← Finset.card_biUnion]
      · have hunion : R.biUnion (fun a ↦ Finset.univ.filter (fun b : Fin N ↦ rep b = a)) =
            Finset.univ := by
          ext b; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact ⟨rep b, Finset.mem_image_of_mem rep (Finset.mem_univ b), rfl⟩
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      · intro a _ b _ hab
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_filter] at hx1 hx2
        exact hab (hx1.2.symm.trans hx2.2)
    have hsum_le : N ≤ ∑ a ∈ R, hBound (f a).totalDegree := by
      rw [hpart]; exact Finset.sum_le_sum hfiber_le
    have hsup : ∑ a ∈ R, hBound (f a).totalDegree ≤ hBound D := by
      let l : List ℕ := R.toList.map (fun a ↦ (f a).totalDegree)
      have h1 : (l.map hBound).sum = ∑ a ∈ R, hBound (f a).totalDegree := by
        simp only [l, List.map_map]
        rw [← Finset.sum_toList R (fun a ↦ hBound (f a).totalDegree)]
        rfl
      have h2 : l.sum = D := by
        simp only [l, D]
        rw [← Finset.sum_toList R (fun a ↦ (f a).totalDegree)]
      rw [← h1, ← h2]
      exact lemma_2_4_hBound_mono_superadd.2.2 l
    exact le_trans hsum_le hsup
  -- Helper: `D ≤ m → N ≤ Hnodal m`.
  have hdone_of_le_m : D ≤ m → N ≤ Hnodal m := fun hDm ↦ by
    have hmono : ∀ a b : ℕ, a ≤ b → hBound a ≤ hBound b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step k _ ih => exact le_trans ih (lemma_2_4_hBound_mono_superadd.1 k)
    have hHm : hBound m ≤ Hnodal m := by
      cases hm_eq : m with
      | zero => omega
      | succ k =>
        simp only [hBound, aVal, Hnodal]
        split_ifs <;> omega
    exact le_trans (le_trans hN_le_hD (hmono D m hDm)) hHm
  -- Homogenize `{f a | a ∈ R}` into pairwise non-associated complex irreducibles `F_a`.
  let F_fam : Fin N → MvPolynomial (Fin 3) ℂ := fun a ↦ homogenizeC (f a).totalDegree (f a)
  have hF_irr : ∀ a ∈ R, Irreducible (F_fam a) := fun a _ ↦
    homogenizeC_irreducible_of_periodicOrbit X (hf_irr a) (halc a).1.1 (hf_on a)
  have hF_hom : ∀ a ∈ R, (F_fam a).IsHomogeneous (f a).totalDegree := fun a _ ↦
    homogenizeC_isHomogeneous le_rfl
  have hF_inv : ∀ a ∈ R, ω.IsInvariantCurve (F_fam a) := fun a _ ↦
    homogenizeC_isInvariantCurve X ω hind (hf_irr a) (hf_inv a) (halc a).1.1 (hf_on a)
  have hF_notX2 : ∀ a ∈ R, ¬ Associated (F_fam a) (MvPolynomial.X 2) := fun a _ hassoc ↦
    homogenizeC_not_dvd_X2 (hf_irr a).ne_zero hassoc.symm.dvd
  have hF_na : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ¬ Associated (F_fam a) (F_fam b) := by
    intro a ha b hb hab hassoc
    rcases hassoc with ⟨u, hu⟩
    rcases mvPoly_isUnit_iff_C.mp u.isUnit with ⟨c, hc, hce⟩
    have hde := congr_arg dehomogC hu
    rw [map_mul, ← hce, dehomogC_homogenizeC, dehomogC_homogenizeC,
      show dehomogC (MvPolynomial.C c) = MvPolynomial.C c by simp [dehomogC]] at hde
    -- `c` must be real (compare a nonzero coefficient of `f a` and `f b`), so `Associated (f a) (f b)`.
    have hsupp := MvPolynomial.support_nonempty.mpr (hf_irr a).ne_zero
    obtain ⟨e0, he0⟩ := hsupp
    have hce0 := congr_arg (fun q ↦ q.coeff e0) hde
    simp only [MvPolynomial.coeff_mul_C, MvPolynomial.coeff_map, Algebra.algebraMap_eq_smul_one] at hce0
    have hc_real : c.im = 0 := by
      have ha0 : (f a).coeff e0 ≠ 0 := MvPolynomial.mem_support_iff.mp he0
      have him := congr_arg Complex.im hce0
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
      exact (mul_eq_zero.mp him).resolve_left ha0
    have hfa_fb : f a * MvPolynomial.C c.re = f b := by
      ext e
      have hce' := congr_arg (fun q ↦ q.coeff e) hde
      have hre := congr_arg Complex.re hce'
      simpa [MvPolynomial.coeff_mul_C, MvPolynomial.coeff_map, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, hc_real] using hre
    have hcre_ne : c.re ≠ 0 := fun h0 ↦ hc.ne_zero (Complex.ext h0 hc_real)
    exact hR_na a ha b hb hab ⟨((isUnit_iff_ne_zero.mpr hcre_ne).map MvPolynomial.C).unit, hfa_fb⟩
  have hF_real : ∀ a ∈ R, IsRealUpToScalar (F_fam a) := fun a _ ↦
    ⟨1, one_ne_zero, by simp [F_fam, conjPoly3_homogenizeC]⟩
  -- Product `F_aff := ∏ a ∈ R, F_fam a` of degree `D`.
  let F_aff : MvPolynomial (Fin 3) ℂ := ∏ a ∈ R, F_fam a
  have hFaff_hom : F_aff.IsHomogeneous D := by
    have hgen : ∀ s : Finset (Fin N),
        (∏ a ∈ s, F_fam a).IsHomogeneous (∑ a ∈ s, (f a).totalDegree) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 3) ℂ
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (homogenizeC_isHomogeneous le_rfl).mul ih
    exact hgen R
  have hFaff_ne : F_aff ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha ↦ (hF_irr a ha).ne_zero
  have hFaff_sqf : Squarefree F_aff := squarefree_finset_prod_of_irred R F_fam hF_irr hF_na
  have hFaff_inv : ω.IsInvariantCurve F_aff := isInvariantCurve_finset_prod ω R F_fam hF_inv
  have hFaff_nd : ω.IsNonDicriticalCurve F_aff := hnd_all F_aff D hFaff_hom hFaff_ne hFaff_sqf hFaff_inv
  -- Split into `m' = m` vs `1 ≤ m' ≤ m - 1`.
  by_cases hm'_eq : m' = m
  · subst hm'_eq
    -- `L_∞ = {X 2 = 0}` is `ω`-invariant!
    have hX2_inv : ω.IsInvariantCurve (MvPolynomial.X 2) :=
      isInvariantCurve_X2_of_standard_eq_deg X ω hstd hind
    let F_full : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2 * F_aff
    have hFfull_hom : F_full.IsHomogeneous (D + 1) := by
      have := (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).mul hFaff_hom
      rwa [add_comm 1 D] at this
    have hFfull_ne : F_full ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero 2) hFaff_ne
    have hX2_irr : Irreducible (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mpr (prime_mvPoly_X 2)
    have hFfull_sqf : Squarefree F_full := by
      have hcop : IsRelPrime (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) F_aff := by
        intro d hd1 hd2
        by_contra hnu
        obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu
          (fun h0 ↦ (MvPolynomial.X_ne_zero 2) (zero_dvd_iff.mp (h0 ▸ hd1)))
        have hp_X2 : Associated p (MvPolynomial.X 2) := by
          rcases dvd_trans hp_dvd hd1 with ⟨q, hq⟩
          rcases hX2_irr.isUnit_or_isUnit hq with hu | hu
          · exact absurd hu hp_irr.not_isUnit
          · exact ⟨hu.unit, hq.symm⟩
        have hp_p : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
        obtain ⟨a, ha, hpa⟩ := hp_p.dvd_finset_prod_iff.mp (dvd_trans hp_dvd hd2)
        have hX2_dvd_Fa : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ F_fam a :=
          dvd_trans hp_X2.symm.dvd hpa
        exact homogenizeC_not_dvd_X2 (hf_irr a).ne_zero hX2_dvd_Fa
      exact Squarefree.mul hcop hX2_irr.squarefree hFaff_sqf
    have hFfull_inv : ω.IsInvariantCurve F_full :=
      isInvariantCurve_mul ω hX2_inv hFaff_inv (fun H h1 h2 ↦ by
        by_contra hnu
        obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu
          (fun h0 ↦ (MvPolynomial.X_ne_zero 2) (zero_dvd_iff.mp (h0 ▸ h1)))
        exact hp_irr.not_isUnit (hFfull_sqf p (mul_dvd_mul (dvd_trans hp_dvd h1) (dvd_trans hp_dvd h2))))
    have hFfull_nd : ω.IsNonDicriticalCurve F_full :=
      hnd_all F_full (D + 1) hFfull_hom hFfull_ne hFfull_sqf hFfull_inv
    -- By Carnicer's degree bound, `D + 1 ≤ m + 2`, i.e., `D ≤ m + 1`.
    have hD1_le : D + 1 ≤ m + 2 := carnicer_degree_bound ω hind.1 F_full hFfull_hom hFfull_nd
    by_cases hDm : D ≤ m
    · exact hdone_of_le_m hDm
    · -- `D = m + 1`, so `D + 1 = m + 2`! Apply Theorem 1.1 + Proposition 4.1 for contradiction!
      exfalso
      have hD_eq : D + 1 = m + 2 := by omega
      let eR : Fin R.card ≃ R := R.equivFin.symm
      let k := R.card + 1
      let F_i : Fin k → MvPolynomial (Fin 3) ℂ := fun i ↦
        if hi : i.1 < R.card then F_fam (eR ⟨i.1, hi⟩).1 else MvPolynomial.X 2
      let d_i : Fin k → ℕ := fun i ↦
        if hi : i.1 < R.card then (f (eR ⟨i.1, hi⟩).1).totalDegree else 1
      have hprod_eq : F_full = ∏ i : Fin k, F_i i := by
        rw [Fin.prod_univ_castSucc]
        have hlast : F_i (Fin.last R.card) = MvPolynomial.X 2 := by simp [F_i]
        rw [hlast, mul_comm]
        congr 1
        have h1 : ∏ i : Fin R.card, F_i i.castSucc = ∏ i : Fin R.card, F_fam (eR i).1 := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [F_i, i.2]
        rw [h1]
        exact (Finset.prod_coe_sort R F_fam).symm.trans (Fintype.prod_equiv eR _ _ fun _ ↦ rfl).symm
      have hsum_eq : ∑ i : Fin k, d_i i = D + 1 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : d_i (Fin.last R.card) = 1 := by simp [d_i]
        rw [hlast]
        congr 1
        have h1 : ∑ i : Fin R.card, d_i i.castSucc = ∑ i : Fin R.card, (f (eR i).1).totalDegree := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [d_i, i.2]
        rw [h1]
        exact (Finset.sum_coe_sort R (fun a ↦ (f a).totalDegree)).symm.trans
          (Fintype.sum_equiv eR _ _ fun _ ↦ rfl).symm
      have hi_irr : ∀ i : Fin k, Irreducible (F_i i) := fun i ↦ by
        dsimp [F_i]; split_ifs with hi
        · exact hF_irr _ (eR ⟨i.1, hi⟩).2
        · exact hX2_irr
      have hi_hom : ∀ i : Fin k, (F_i i).IsHomogeneous (d_i i) := fun i ↦ by
        dsimp [F_i, d_i]; split_ifs with hi
        · exact hF_hom _ (eR ⟨i.1, hi⟩).2
        · exact MvPolynomial.isHomogeneous_X ℂ 2
      have hi_pos : ∀ i : Fin k, 0 < d_i i := fun i ↦ by
        dsimp [d_i]; split_ifs with hi
        · exact hf_deg _
        · exact Nat.one_pos
      have hlog : ω.IsLogarithmic k F_i d_i :=
        (theorem_1_1_logarithmic_rigidity_full hm ω hind.1 F_full (hD_eq ▸ hFfull_hom) hFfull_nd
          k F_i d_i hi_irr hi_hom hi_pos hprod_eq).1
      have hprod_real : IsRealUpToScalar (∏ i : Fin k, F_i i) := by
        rw [← hprod_eq]
        refine ⟨1, one_ne_zero, ?_⟩
        simp only [F_full, F_aff, map_one, one_mul, map_mul, conjPoly3_X, map_prod]
        congr 1
        exact Finset.prod_congr rfl fun a _ ↦ conjPoly3_homogenizeC _ _
      have hprop := prop_4_1_real_affine_degree_bound X ω hind F_i d_i hi_irr hi_hom hi_pos
        (hprod_eq ▸ hFfull_sqf) hlog hprod_real (T ⟨0, hN_pos⟩) (γ ⟨0, hN_pos⟩) (halc ⟨0, hN_pos⟩).1
      let S_real : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.1 < R.card)
      have hS_real : ∀ i ∈ S_real, IsRealUpToScalar (F_i i) ∧ ¬ Associated (F_i i) (MvPolynomial.X 2) := by
        intro i hi
        have hlt : i.1 < R.card := (Finset.mem_filter.mp hi).2
        simp only [F_i, hlt, ↓reduceDIte]
        exact ⟨hF_real _ (eR ⟨i.1, hlt⟩).2, hF_notX2 _ (eR ⟨i.1, hlt⟩).2⟩
      have hbd := (hprop.2 S_real hS_real).2 ⟨Fin.last R.card, by simp [F_i]⟩
      have hS_sum : ∑ i ∈ S_real, d_i i = D := by
        have h1 : S_real = Finset.univ.image Fin.castSucc := by
          ext i; simp only [S_real, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
          · rintro ⟨j, rfl⟩; exact j.2
        rw [h1, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
        have h2 : ∑ j : Fin R.card, d_i j.castSucc = ∑ j : Fin R.card, (f (eR j).1).totalDegree := by
          refine Finset.sum_congr rfl fun j _ ↦ by simp [d_i, j.2]
        rw [h2]
        exact (Finset.sum_coe_sort R (fun a ↦ (f a).totalDegree)).symm.trans
          (Fintype.sum_equiv eR _ _ fun _ ↦ rfl).symm
      rw [hS_sum, hsum_eq] at hbd
      omega
  · -- Case 2: `1 ≤ m' ≤ m - 1`.
    have hD_le : D ≤ m' + 2 := carnicer_degree_bound ω hind.1 F_aff hFaff_hom hFaff_nd
    by_cases hDm : D ≤ m
    · exact hdone_of_le_m hDm
    · -- Necessarily `m' = m - 1` and `D = m + 1 = m' + 2`! Apply Theorem 1.1 + Proposition 4.1!
      exfalso
      have hD_eq : D = m' + 2 := by omega
      let eR : Fin R.card ≃ R := R.equivFin.symm
      let F_i : Fin R.card → MvPolynomial (Fin 3) ℂ := fun i ↦ F_fam (eR i).1
      let d_i : Fin R.card → ℕ := fun i ↦ (f (eR i).1).totalDegree
      have hprod_eq : F_aff = ∏ i : Fin R.card, F_i i :=
        (Finset.prod_coe_sort R F_fam).symm.trans (Fintype.prod_equiv eR _ _ fun _ ↦ rfl).symm
      have hsum_eq : ∑ i : Fin R.card, d_i i = D :=
        (Finset.sum_coe_sort R (fun a ↦ (f a).totalDegree)).symm.trans
          (Fintype.sum_equiv eR _ _ fun _ ↦ rfl).symm
      have hi_irr : ∀ i, Irreducible (F_i i) := fun i ↦ hF_irr _ (eR i).2
      have hi_hom : ∀ i, (F_i i).IsHomogeneous (d_i i) := fun i ↦ hF_hom _ (eR i).2
      have hi_pos : ∀ i, 0 < d_i i := fun i ↦ hf_deg _
      have hlog : ω.IsLogarithmic R.card F_i d_i :=
        (theorem_1_1_logarithmic_rigidity_full hm'_pos ω hind.1 F_aff (hD_eq ▸ hFaff_hom) hFaff_nd
          R.card F_i d_i hi_irr hi_hom hi_pos hprod_eq).1
      have hprod_real : IsRealUpToScalar (∏ i : Fin R.card, F_i i) := by
        rw [← hprod_eq]
        refine ⟨1, one_ne_zero, ?_⟩
        simp only [F_aff, map_one, one_mul, map_prod]
        exact Finset.prod_congr rfl fun a _ ↦ conjPoly3_homogenizeC _ _
      have hprop := prop_4_1_real_affine_degree_bound X ω hind F_i d_i hi_irr hi_hom hi_pos
        (hprod_eq ▸ hFaff_sqf) hlog hprod_real (T ⟨0, hN_pos⟩) (γ ⟨0, hN_pos⟩) (halc ⟨0, hN_pos⟩).1
      have hbd := (hprop.2 Finset.univ (fun i _ ↦ ⟨hF_real _ (eR i).2, hF_notX2 _ (eR i).2⟩)).1
      omega

end LogarithmicRigidity
