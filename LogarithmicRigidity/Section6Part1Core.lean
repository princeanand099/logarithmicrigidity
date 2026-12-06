/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section6Part1Base

/-!
# Section6Part1Core

Supporting lemmas for `Section6Part1Core`.
-/

namespace LogarithmicRigidity

private lemma totalDegree_map_ofReal_eq (f : MvPolynomial (Fin 2) ℝ) :
    (f.map (algebraMap ℝ ℂ)).totalDegree = f.totalDegree := by
  have hsupp : (f.map (algebraMap ℝ ℂ)).support = f.support := by
    ext e; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  simp only [MvPolynomial.totalDegree, hsupp]

private lemma pderiv_map_ofReal (i : Fin 2) (f : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv i (f.map (algebraMap ℝ ℂ)) =
      (MvPolynomial.pderiv i f).map (algebraMap ℝ ℂ) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    fin_cases i <;> fin_cases j <;> simp

private lemma eval_map_ofReal (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![(x : ℂ), (y : ℂ)] (f.map (algebraMap ℝ ℂ)) =
      ((MvPolynomial.eval ![x, y] f : ℝ) : ℂ) := by
  rw [MvPolynomial.eval_map]
  have hcomp : MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) ![(x : ℂ), (y : ℂ)] =
      (algebraMap ℝ ℂ).comp (MvPolynomial.eval ![x, y]) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hcomp f

private lemma exists_real_root_of_odd_natDegree (P : Polynomial ℝ) (hodd : Odd P.natDegree) :
    ∃ y : ℝ, P.eval y = 0 := by
  have hdeg_pos : 0 < P.natDegree := by rcases hodd with ⟨k, hk⟩; omega
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_pos
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  suffices hpos_case : ∀ Q : Polynomial ℝ, Odd Q.natDegree → 0 < Q.leadingCoeff → ∃ y, Q.eval y = 0 by
    rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
    · obtain ⟨y, hy⟩ := hpos_case (-P) (by rwa [Polynomial.natDegree_neg])
        (by rw [Polynomial.leadingCoeff_neg]; linarith)
      exact ⟨y, by simpa using hy⟩
    · exact hpos_case P hodd hpos
  intro Q hQ_odd hQ_lc
  have hQ_pos : 0 < Q.natDegree := by rcases hQ_odd with ⟨k, hk⟩; omega
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_pos
  have hQ_deg_pos : 0 < Q.degree := by
    rw [Polynomial.degree_eq_natDegree hQ_ne]; exact_mod_cast hQ_pos
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Q.eval x) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg Q hQ_deg_pos (le_of_lt hQ_lc)
  have h2 : Filter.Tendsto (fun x : ℝ ↦ Q.eval x) Filter.atBot Filter.atBot := by
    have hcomp_natDeg : ((-Q).comp (-Polynomial.X)).natDegree = Q.natDegree := by
      rw [Polynomial.natDegree_comp]; simp [Polynomial.natDegree_neg]
    have hcomp_ne : (-Q).comp (-Polynomial.X) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hcomp_natDeg; omega
    have hcomp_deg_pos : 0 < ((-Q).comp (-Polynomial.X)).degree := by
      rw [Polynomial.degree_eq_natDegree hcomp_ne, hcomp_natDeg]; exact_mod_cast hQ_pos
    have hcomp_lc : 0 ≤ ((-Q).comp (-Polynomial.X)).leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by simp [Polynomial.natDegree_neg, Polynomial.natDegree_X])]
      simp only [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X, Polynomial.natDegree_neg,
        hQ_odd.neg_one_pow]
      linarith
    have hcomp : Filter.Tendsto (fun x : ℝ ↦ ((-Q).comp (-Polynomial.X)).eval x)
        Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg ((-Q).comp (-Polynomial.X))
        hcomp_deg_pos hcomp_lc
    have heq : (fun x : ℝ ↦ Q.eval x) = fun x ↦ -(((-Q).comp (-Polynomial.X)).eval (-x)) := by
      ext x; simp [Polynomial.eval_comp]
    rw [heq]
    exact Filter.tendsto_neg_atTop_atBot.comp (hcomp.comp Filter.tendsto_neg_atBot_atTop)
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp h1 1
  obtain ⟨A, hA⟩ := Filter.tendsto_atBot_atBot.mp h2 (-1)
  let lo := min A B
  let hi := max A B
  have hlo : Q.eval lo ≤ -1 := hA lo (min_le_left _ _)
  have hhi : 1 ≤ Q.eval hi := hB hi (le_max_right _ _)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (Q.eval lo) (Q.eval hi) := ⟨by linarith, by linarith⟩
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc
    (le_trans (min_le_left A B) (le_max_left A B)) Q.continuous.continuousOn h0_mem
  exact ⟨y, hy⟩


/-! ## 3. Regularity on Periodic Orbits, Complex Irreducibility, and Odd-Degree Extra Points -/

/-- If `f ∈ ℝ[x, y]` is irreducible over `ℝ` and vanishes on a periodic orbit `γ` of `X`,
then `f_ℂ := f.map (algebraMap ℝ ℂ)` is irreducible over `ℂ`. -/
lemma irreducible_map_complex_of_periodicOrbit (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) {f : MvPolynomial (Fin 2) ℝ}
    (hf_irr : Irreducible f) (hf_deg : 1 ≤ f.totalDegree)
    (hf_van : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0) :
    Irreducible (f.map (algebraMap ℝ ℂ)) := by
  have hhom_irr : Irreducible (homogenizeC f.totalDegree f) :=
    homogenizeC_irreducible_of_periodicOrbit X hf_irr hper hf_van
  have hfC_eq : f.map (algebraMap ℝ ℂ) = dehomogC (homogenizeC f.totalDegree f) :=
    (dehomogC_homogenizeC f.totalDegree f).symm
  refine ⟨fun hu ↦ hf_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · have hdeg0 : (f.map (algebraMap ℝ ℂ)).totalDegree = 0 :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mpr (eq_C_of_isUnit_mvPoly hu).2
    have hdeg_eq : (f.map (algebraMap ℝ ℂ)).totalDegree = f.totalDegree :=
      totalDegree_map_ofReal_eq f
    omega
  · by_cases ha0 : a = 0
    · exfalso; rw [ha0, zero_mul] at hab
      exact hf_irr.ne_zero (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        (by rw [hab, map_zero]))
    by_cases hb0 : b = 0
    · exfalso; rw [hb0, mul_zero] at hab
      exact hf_irr.ne_zero (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        (by rw [hab, map_zero]))
    set da := a.totalDegree
    set db := b.totalDegree
    have hfC_deg : (f.map (algebraMap ℝ ℂ)).totalDegree = f.totalDegree :=
      totalDegree_map_ofReal_eq f
    have hdeg_sum : da + db = f.totalDegree := by
      rw [← hfC_deg, hab]
      exact (MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0).symm
    have hA_hom : (homogenizeCC da a).IsHomogeneous da := homogenizeCC_isHomogeneous (le_refl da)
    have hB_hom : (homogenizeCC db b).IsHomogeneous db := homogenizeCC_isHomogeneous (le_refl db)
    have hAB_hom : (homogenizeCC da a * homogenizeCC db b).IsHomogeneous f.totalDegree := by
      rw [← hdeg_sum]; exact hA_hom.mul hB_hom
    have hF_hom : (homogenizeC f.totalDegree f).IsHomogeneous f.totalDegree :=
      homogenizeC_isHomogeneous (le_refl f.totalDegree)
    have hdehom_eq : dehomogC (homogenizeC f.totalDegree f) =
        dehomogC (homogenizeCC da a * homogenizeCC db b) := by
      rw [map_mul, dehomogC_homogenizeCC da a, dehomogC_homogenizeCC db b,
        ← hab, ← hfC_eq]
    have hhom_eq : homogenizeC f.totalDegree f = homogenizeCC da a * homogenizeCC db b :=
      eq_of_isHomogeneous_dehomogC_eq hF_hom hAB_hom hdehom_eq
    rcases hhom_irr.isUnit_or_isUnit hhom_eq with huA | huB
    · left
      rcases eq_C_of_isUnit_mvPoly huA with ⟨hne, hc⟩
      have h1 := congr_arg dehomogC hc
      rw [dehomogC_homogenizeCC da a] at h1
      rw [h1]; simp only [dehomogC, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
    · right
      rcases eq_C_of_isUnit_mvPoly huB with ⟨hne, hc⟩
      have h1 := congr_arg dehomogC hc
      rw [dehomogC_homogenizeCC db b] at h1
      rw [h1]; simp only [dehomogC, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C

/-- Every point on a periodic orbit `γ` of `X` lying on an irreducible invariant curve `f = 0`
is a **regular** point of `f` (`f_x(γ t) ≠ 0 ∨ f_y(γ t) ≠ 0`).
Proved via `local_carnicer_order_le` at order `ν = 0` using `isNonDicriticalGerm_of_constantCoeff_ne_zero`. -/
lemma periodicOrbit_avoids_singular_point (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) {f : MvPolynomial (Fin 2) ℝ}
    (hf_irr : Irreducible f) (hf_deg : 1 ≤ f.totalDegree)
    (hf_van : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0)
    (hf_inv : f ∣ X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f) (t₀ : ℝ) :
    MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 0 f) ≠ 0 ∨
    MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] (MvPolynomial.pderiv 1 f) ≠ 0 := by
  set x₀ : ℝ := (γ t₀).1
  set y₀ : ℝ := (γ t₀).2
  have hX_ne : (X.evalAt (x₀, y₀)).1 ≠ 0 ∨ (X.evalAt (x₀, y₀)).2 ≠ 0 := by
    by_contra h0; push Not at h0
    exact periodicOrbit_evalAt_ne_zero X hper t₀ (Prod.ext h0.1 h0.2)
  -- Shift `f_ℂ`, `Q_ℂ`, `-P_ℂ` to the origin `(0, 0)` corresponding to `(x₀, y₀)`.
  let shHom : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C (x₀ : ℂ),
      MvPolynomial.X 1 + MvPolynomial.C (y₀ : ℂ)]
  let shInv : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C (x₀ : ℂ),
      MvPolynomial.X 1 - MvPolynomial.C (y₀ : ℂ)]
  have hsh_inv : ∀ P, shInv (shHom P) = P := fun P ↦ by
    have hcomp : shInv.comp shHom = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [shHom, shInv]
    exact AlgHom.congr_fun hcomp P
  have hsh_inv' : ∀ P, shHom (shInv P) = P := fun P ↦ by
    have hcomp : shHom.comp shInv = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [shHom, shInv]
    exact AlgHom.congr_fun hcomp P
  let shEquiv : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    AlgEquiv.ofAlgHom shHom shInv (MvPolynomial.algHom_ext fun j ↦ by fin_cases j <;> simp [shHom, shInv]) (MvPolynomial.algHom_ext fun j ↦ by fin_cases j <;> simp [shHom, shInv])
  have hsh_coeff0 : ∀ P : MvPolynomial (Fin 2) ℝ,
      (shHom (P.map (algebraMap ℝ ℂ))).coeff 0 = (MvPolynomial.eval ![x₀, y₀] P : ℂ) := by
    intro P
    have h1 : MvPolynomial.eval ![0, 0] (shHom (P.map (algebraMap ℝ ℂ))) =
        (shHom (P.map (algebraMap ℝ ℂ))).coeff 0 := by
      have h0 : (![(0 : ℂ), 0] : Fin 2 → ℂ) = 0 := by ext j; fin_cases j <;> rfl
      rw [h0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    rw [← h1]
    have hcomp : (MvPolynomial.eval ![0, 0]).comp (shHom.toRingHom.comp (MvPolynomial.map (algebraMap ℝ ℂ))) =
        (algebraMap ℝ ℂ).comp (MvPolynomial.eval ![x₀, y₀]) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [shHom]
      · intro j; fin_cases j <;> simp [shHom]
    exact RingHom.congr_fun hcomp P
  have hsh_pderiv : ∀ (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.pderiv i (shHom P) = shHom (MvPolynomial.pderiv i P) := by
    intro i P
    induction P using MvPolynomial.induction_on with
    | C r => simp [shHom]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
      fin_cases i <;> fin_cases j <;> simp [shHom]
  set fC : MvPolynomial (Fin 2) ℂ := shHom (f.map (algebraMap ℝ ℂ))
  set A : MvPolynomial (Fin 2) ℂ := shHom (X.Q.map (algebraMap ℝ ℂ))
  set B : MvPolynomial (Fin 2) ℂ := -shHom (X.P.map (algebraMap ℝ ℂ))
  have hfC_irr : Irreducible fC :=
    (MulEquiv.irreducible_iff shEquiv.toMulEquiv).mpr
      (irreducible_map_complex_of_periodicOrbit X hper hf_irr hf_deg hf_van)
  have hAB_reg : MvPowerSeries.constantCoeff (mvPolyToPowerSeries A) ≠ 0 ∨
      MvPowerSeries.constantCoeff (mvPolyToPowerSeries B) ≠ 0 := by
    rcases hX_ne with hP | hQ
    · right
      change B.coeff 0 ≠ 0
      dsimp only [B]; rw [MvPolynomial.coeff_neg, hsh_coeff0]
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hP)
    · left
      change A.coeff 0 ≠ 0
      rw [hsh_coeff0]
      exact Complex.ofReal_ne_zero.mpr hQ
  have hnd : IsNonDicriticalGerm (mvPolyToPowerSeries A) (mvPolyToPowerSeries B) :=
    isNonDicriticalGerm_of_constantCoeff_ne_zero hAB_reg
  have htc_ne : tangentCone (mvPolyToPowerSeries A) (mvPolyToPowerSeries B) 0 ≠ 0 := by
    apply tangentCone_ne_zero_of_isNonDicriticalGerm hnd (fun _ he ↦ by omega) (fun _ he ↦ by omega)
    rcases hAB_reg with hA | hB
    · left; intro h0
      have hc := congr_arg (fun q ↦ q.coeff 0) h0
      rw [coeff_homogPart, ite_eq_left (by unfold totalDeg; simp), AddMonoidAlgebra.coeff_zero] at hc
      exact hA hc
    · right; intro h0
      have hc := congr_arg (fun q ↦ q.coeff 0) h0
      rw [coeff_homogPart, ite_eq_left (by unfold totalDeg; simp), AddMonoidAlgebra.coeff_zero] at hc
      exact hB hc
  have hinv_fC : mvPolyToPowerSeries fC ∣
      mvPolyToPowerSeries A * psDeriv 1 (mvPolyToPowerSeries fC) -
      mvPolyToPowerSeries B * psDeriv 0 (mvPolyToPowerSeries fC) := by
    rcases hf_inv with ⟨K, hK⟩
    refine ⟨mvPolyToPowerSeries (shHom (K.map (algebraMap ℝ ℂ))), ?_⟩
    have hK' := congr_arg (fun P ↦ shHom (P.map (algebraMap ℝ ℂ))) hK
    simp only [map_add, map_mul, ← pderiv_map_ofReal, ← hsh_pderiv] at hK'
    have hps := congr_arg mvPolyToPSAlgHom hK'
    simp only [map_add, map_mul] at hps
    have hpd0 : psDeriv 0 (mvPolyToPowerSeries fC) = mvPolyToPowerSeries (MvPolynomial.pderiv 0 fC) :=
      psDeriv_mvPolyToPowerSeries 0 fC
    have hpd1 : psDeriv 1 (mvPolyToPowerSeries fC) = mvPolyToPowerSeries (MvPolynomial.pderiv 1 fC) :=
      psDeriv_mvPolyToPowerSeries 1 fC
    have hBneg : mvPolyToPowerSeries B = -mvPolyToPowerSeries (shHom (X.P.map (algebraMap ℝ ℂ))) := by
      change mvPolyToPSAlgHom (-_) = -mvPolyToPSAlgHom _; exact map_neg _ _
    rw [hpd0, hpd1, hBneg]
    change mvPolyToPSAlgHom A * mvPolyToPSAlgHom (MvPolynomial.pderiv 1 fC) -
      -(mvPolyToPSAlgHom (shHom (X.P.map (algebraMap ℝ ℂ)))) *
        mvPolyToPSAlgHom (MvPolynomial.pderiv 0 fC) =
      mvPolyToPSAlgHom fC * mvPolyToPSAlgHom (shHom (K.map (algebraMap ℝ ℂ)))
    linear_combination hps
  -- Show `fC` is squarefree in `MvPowerSeries (Fin 2) ℂ` (via `squarefree_mvPolyToPowerSeries_of_not_dvd_X0`
  -- after a linear shear if `X 0 ∣ fC`, or directly since `fC` is irreducible!).
  -- Even simpler: if `f_x(x₀, y₀) = 0 ∧ f_y(x₀, y₀) = 0`, then `fC` vanishes to order ≥ 2,
  -- contradicting `local_carnicer_order_le` at `ν = 0`!
  -- To handle `X 0 ∣ fC`: since `fC` is irreducible, if `X 0 ∣ fC` then `fC = c * X 0`, so `f_x(x₀,y₀) ≠ 0`!
  by_cases hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ∣ fC
  · rcases hX0 with ⟨u, hu⟩
    have hX0_nu : ¬ IsUnit (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) := fun h ↦ by
      have h1 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mpr (eq_C_of_isUnit_mvPoly h).2
      simp at h1
    have hu_unit : IsUnit u := (hfC_irr.isUnit_or_isUnit hu).resolve_left hX0_nu
    obtain ⟨hc_ne0, hc⟩ := eq_C_of_isUnit_mvPoly hu_unit; set c := u.coeff 0
    have hc_ne : c ≠ 0 := fun h0 ↦ hfC_irr.ne_zero (by rw [hu, hc, h0, map_zero, mul_zero])
    left
    intro hfx0
    have hpd0_eq : (MvPolynomial.pderiv 0 fC).coeff 0 = c := by
      rw [hu, hc, Derivation.leibniz, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C]
      simp [smul_eq_mul]
    have hpd0_zero : (MvPolynomial.pderiv 0 fC).coeff 0 = 0 := by
      dsimp only [fC]
      rw [hsh_pderiv, pderiv_map_ofReal, hsh_coeff0, hfx0, Complex.ofReal_zero]
    exact hc_ne (hpd0_eq.symm.trans hpd0_zero)
  · have hX0_ps : ¬ ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries fC) := by
      rintro ⟨g, hg⟩
      apply hX0
      have hcoeff0 : ∀ e : Fin 2 →₀ ℕ, e 0 = 0 → fC.coeff e = 0 := fun e he ↦ by
        have hc := congr_arg (MvPowerSeries.coeff e) hg
        rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
          ite_eq_right (fun h ↦ by have h0 := h 0; simp at h0; omega)] at hc
        exact hc
      refine ⟨∑ e ∈ fC.support, MvPolynomial.monomial (e - Finsupp.single 0 1) (fC.coeff e), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [fC.as_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he0 : e 0 ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp he (hcoeff0 e h0)
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congr_arg (fun m ↦ MvPolynomial.monomial m (fC.coeff e)) ?_
      ext i
      by_cases hi : (0 : Fin 2) = i
      · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right hi]; omega
    have hsq : Squarefree (mvPolyToPowerSeries fC) :=
      squarefree_mvPolyToPowerSeries_of_not_dvd_X0 hfC_irr.ne_zero hfC_irr.squarefree hX0_ps
    have hfC_ne : mvPolyToPowerSeries fC ≠ 0 := hsq.ne_zero
    have hord := hasOrder_psOrder hfC_ne
    have hle1 : psOrder (mvPolyToPowerSeries fC) ≤ 1 :=
      local_carnicer_order_le hnd (fun _ he ↦ by omega) (fun _ he ↦ by omega) htc_ne hsq hord hinv_fC
    have hfC0 : fC.coeff 0 = 0 := by
      rw [hsh_coeff0, hf_van t₀, Complex.ofReal_zero]
    by_contra hboth; push Not at hboth
    have hfC10 : fC.coeff (Finsupp.single 0 1) = 0 := by
      have h1 : (MvPolynomial.pderiv 0 fC).coeff 0 = fC.coeff (Finsupp.single 0 1) := by
        rw [MvPolynomial.coeff_pderiv]; simp
      rw [← h1, hsh_pderiv, pderiv_map_ofReal, hsh_coeff0, hboth.1, Complex.ofReal_zero]
    have hfC01 : fC.coeff (Finsupp.single 1 1) = 0 := by
      have h1 : (MvPolynomial.pderiv 1 fC).coeff 0 = fC.coeff (Finsupp.single 1 1) := by
        rw [MvPolynomial.coeff_pderiv]; simp
      rw [← h1, hsh_pderiv, pderiv_map_ofReal, hsh_coeff0, hboth.2, Complex.ofReal_zero]
    obtain ⟨e, he_deg, he_ne⟩ := hord.2
    have he_le1 : e 0 + e 1 ≤ 1 := by unfold totalDeg at he_deg; omega
    have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
      by_cases h0 : e 0 = 0
      · by_cases h1 : e 1 = 0
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; right; ext i; fin_cases i <;> simp <;> omega
      · right; left; ext i; fin_cases i <;> simp <;> omega
    rcases hcases with rfl | rfl | rfl
    · exact he_ne hfC0
    · exact he_ne hfC10
    · exact he_ne hfC01

/-- For any real polynomial `F ∈ ℝ[x, y]` of **odd** total degree `d ≥ 1` and any bound `R : ℝ`,
there exist `k` distinct real points on `{F = 0}` outside the closed ball `{(x, y) | |x| ≤ R ∧ |y| ≤ R}`
(and outside any finite set `B` of forbidden points). -/
lemma odd_degree_points_outside_compact {F : MvPolynomial (Fin 2) ℝ}
    (hF_ne : F ≠ 0) (hF_odd : Odd F.totalDegree) (R : ℝ) (B : Finset (ℝ × ℝ)) (k : ℕ) :
    ∃ E : Finset (ℝ × ℝ), E.card = k ∧
      (∀ p ∈ E, MvPolynomial.eval ![p.1, p.2] F = 0) ∧
      (∀ p ∈ E, R < |p.1| ∨ R < |p.2|) ∧
      (∀ p ∈ E, p ∉ B) := by
  classical
  set d := F.totalDegree
  have hd_pos : 1 ≤ d := by rcases hF_odd with ⟨m, hm⟩; omega
  -- Pick `c : ℝ` with `(topHomPoly F d).eval c ≠ 0`, so `y ↦ F(b + c y, y)` has odd degree `d`!
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (topHomPoly F d).roots.toFinset
  have hc_ne : (topHomPoly F d).eval c ≠ 0 := fun h0 ↦ hc (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (topHomPoly_ne_zero hF_ne)).mpr h0))
  -- For any `b : ℝ`, let `P_b(y) := F(b + c y, y) ∈ ℝ[y]`. Its degree is `d` (odd), so it has a real root!
  have hroot : ∀ b : ℝ, ∃ y : ℝ, MvPolynomial.eval ![b + c * y, y] F = 0 := by
    intro b
    let F₁ := shearMv2 c F
    let f := mv2RealToPolyY F₁
    let P_b : Polynomial ℝ := f.map (Polynomial.evalRingHom b)
    have hP_eval : ∀ y : ℝ, P_b.eval y = MvPolynomial.eval ![b + c * y, y] F := fun y ↦ by
      dsimp only [P_b, f, F₁]
      rw [mv2RealToPolyY_eval, shearMv2_eval]
    have hP_top : P_b.coeff d = (topHomPoly F d).eval c := by
      dsimp only [P_b, f, F₁]
      rw [Polynomial.coeff_map, mv2RealToPolyY_shearMv2_coeff_top (le_refl d) c,
        Polynomial.coe_evalRingHom, Polynomial.eval_C]
    have hP_zero : ∀ j, d < j → P_b.coeff j = 0 := fun j hj ↦ by
      dsimp only [P_b, f, F₁]
      rw [Polynomial.coeff_map]
      rcases mv2RealToPolyY_coeff_natDegree_le (le_of_eq (shearMv2_totalDegree c F)) j with h | h
      · omega
      · rw [h, map_zero]
    have hP_deg : P_b.natDegree = d := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP_zero
      · exact Polynomial.le_natDegree_of_ne_zero (hP_top ▸ hc_ne)
    obtain ⟨y, hy⟩ := exists_real_root_of_odd_natDegree P_b (hP_deg.symm ▸ hF_odd)
    exact ⟨y, by rw [← hP_eval y]; exact hy⟩
  -- Choose `M0 > max (|R| + |c| * |R|) (max_{p ∈ B} |p.1 - c * p.2|)` and set `b_i = M0 + i + 1`.
  let M0 : ℝ := max (|R| + |c| * |R|)
    ((insert (0 : ℝ) (B.image (fun p ↦ |p.1 - c * p.2|))).max' (Finset.insert_nonempty _ _)) + 1
  have hM0_R : |R| + |c| * |R| < M0 := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hM0_B : ∀ p ∈ B, |p.1 - c * p.2| < M0 := fun p hp ↦ by
    have hle : |p.1 - c * p.2| ≤
        (insert (0 : ℝ) (B.image (fun p ↦ |p.1 - c * p.2|))).max' (Finset.insert_nonempty _ _) :=
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun p : ℝ × ℝ ↦ |p.1 - c * p.2|) hp))
    exact lt_of_le_of_lt (le_trans hle (le_max_right _ _)) (lt_add_one _)
  choose yOf hyOf using hroot
  let pt : ℕ → ℝ × ℝ := fun i ↦ (M0 + (i : ℝ) + c * yOf (M0 + (i : ℝ)), yOf (M0 + (i : ℝ)))
  have hpt_u : ∀ i : ℕ, (pt i).1 - c * (pt i).2 = M0 + (i : ℝ) := fun i ↦ by
    dsimp only [pt]; ring
  have hpt_inj : Function.Injective pt := fun i j h ↦ by
    have h1 : (pt i).1 - c * (pt i).2 = (pt j).1 - c * (pt j).2 := by rw [h]
    rw [hpt_u, hpt_u] at h1
    exact Nat.cast_injective (add_left_cancel h1)
  refine ⟨(Finset.range k).image pt, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact hyOf (M0 + (i : ℝ))
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    by_contra hle; push Not at hle
    have h1 : |(pt i).1 - c * (pt i).2| ≤ |R| + |c| * |R| := by
      have htri : |(pt i).1 - c * (pt i).2| ≤ |(pt i).1| + |c| * |(pt i).2| := by
        calc |(pt i).1 - c * (pt i).2| = |(pt i).1 + -(c * (pt i).2)| := by ring_nf
          _ ≤ |(pt i).1| + |-(c * (pt i).2)| := abs_add_le _ _
          _ = |(pt i).1| + |c| * |(pt i).2| := by rw [abs_neg, abs_mul]
      have hR1 : |(pt i).1| ≤ |R| := le_trans hle.1 (le_abs_self R)
      have hR2 : |(pt i).2| ≤ |R| := le_trans hle.2 (le_abs_self R)
      have hmul : |c| * |(pt i).2| ≤ |c| * |R| := mul_le_mul_of_nonneg_left hR2 (abs_nonneg c)
      linarith
    have h2 : M0 ≤ |(pt i).1 - c * (pt i).2| := by
      rw [hpt_u]
      have hpos : 0 ≤ M0 + (i : ℝ) := by
        have : (0 : ℝ) ≤ |R| + |c| * |R| := by positivity
        linarith [Nat.cast_nonneg (α := ℝ) i]
      rw [abs_of_nonneg hpos]; linarith [Nat.cast_nonneg (α := ℝ) i]
    linarith
  · intro p hp hpB
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    have hlt := hM0_B (pt i) hpB
    rw [hpt_u] at hlt
    have hpos : 0 ≤ M0 + (i : ℝ) := by
      have : (0 : ℝ) ≤ |R| + |c| * |R| := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [abs_of_nonneg hpos] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) i]



/-! ## 4a. Generic Linear-System Helper & Singular-Curve Bound for `d ≥ 5` (`m ≥ 4`) -/

/-- If `n < (k + 1) * (k + 2) / 2` and `L : Fin n → (MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)` are
`n` real linear constraints, then there exists a nonzero `G ∈ ℝ[x, y]` of total degree `≤ k`
annihilated by every `L i`. -/
lemma exists_nonzero_real_poly_of_constraints {k n : ℕ}
    (hn : n < (k + 1) * (k + 2) / 2)
    (L : Fin n → (MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ k ∧ ∀ i : Fin n, L i G = 0 := by
  classical
  let E : Finset (Fin 2 →₀ ℕ) :=
    ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun ab ↦ ab.1 + ab.2 ≤ k)
      |>.image fun ab ↦ Finsupp.single (0 : Fin 2) ab.1 + Finsupp.single (1 : Fin 2) ab.2
  have hE_card : E.card = (k + 1) * (k + 2) / 2 := by
    have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦
        Finsupp.single (0 : Fin 2) ab.1 + Finsupp.single (1 : Fin 2) ab.2)
        (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun ab ↦ ab.1 + ab.2 ≤ k)) := by
      intro x _ y _ hxy
      have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hxy
      have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hxy
      simp at h0 h1; exact Prod.ext h0 h1
    rw [Finset.card_image_of_injOn hinj]
    have hcount : ∀ m : ℕ,
        (((Finset.range m) ×ˢ (Finset.range m)).filter (fun ab ↦ ab.1 + ab.2 < m)).card =
          m * (m + 1) / 2 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hsplit : ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun ab ↦ ab.1 + ab.2 < m + 1)) =
            ((Finset.range m ×ˢ Finset.range m).filter (fun ab ↦ ab.1 + ab.2 < m)) ∪
            ((Finset.range (m + 1)).image (fun a ↦ (a, m - a))) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, hb⟩, hlt⟩
            by_cases hsum : a + b < m
            · left; exact ⟨⟨by omega, by omega⟩, hsum⟩
            · right; exact ⟨a, ha, Prod.ext rfl (by omega)⟩
          · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨a', ha', heq⟩)
            · exact ⟨⟨by omega, by omega⟩, by omega⟩
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact ⟨⟨ha', by omega⟩, by omega⟩
        have hdisj : Disjoint ((Finset.range m ×ˢ Finset.range m).filter (fun ab ↦ ab.1 + ab.2 < m))
            ((Finset.range (m + 1)).image (fun a ↦ (a, m - a))) := by
          rw [Finset.disjoint_left]
          intro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at h1 h2
          rcases h2 with ⟨a', _, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
        rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
          Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), Finset.card_range]
        obtain ⟨q, hq⟩ : 2 ∣ m * (m + 1) := by
          rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
          · exact ⟨q * (m + 1), by rw [hq]; ring⟩
          · exact ⟨m * (q + 1), by rw [hq]; ring⟩
        rw [hq, Nat.mul_div_right _ (by decide : 0 < 2)]
        have h3 : (m + 1) * (m + 1 + 1) = 2 * (q + (m + 1)) := by linarith
        rw [h3, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hfilt : ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun ab ↦ ab.1 + ab.2 ≤ k) =
        ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun ab ↦ ab.1 + ab.2 < k + 1) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hfilt, hcount (k + 1)]
  let toPoly : (E → ℝ) →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
    { toFun := fun v ↦ ∑ e : E, MvPolynomial.monomial e.1 (v e)
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul] }
  let Φ : (E → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v i ↦ L i (toPoly v)
      map_add' := fun v w ↦ by ext i; simp [map_add]
      map_smul' := fun r v ↦ by ext i; simp [map_smul] }
  have hrank : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (E → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hE_card]
    exact hn
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨toPoly v, ?_, ?_, fun i ↦ congr_fun (LinearMap.mem_ker.mp hv_ker) i⟩
  · intro h0
    apply hv_ne; ext e
    have hc := congr_arg (fun q ↦ q.coeff e.1) h0
    simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      AddMonoidAlgebra.coeff_zero] at hc
    rw [Finset.sum_eq_single e] at hc
    · simpa [MvPolynomial.coeff_monomial] using hc
    · intro b _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h ↦ hne (Subtype.ext h))]
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  · refine Finset.sup_le fun e he ↦ ?_
    have heE : e ∈ E := by
      by_contra hnot
      apply MvPolynomial.mem_support_iff.mp he
      simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h : b.1 = e ↦ hnot (h ▸ b.2))]
    simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at heE
    rcases heE with ⟨⟨a, b⟩, ⟨⟨_, _⟩, hle⟩, rfl⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp; omega

/-- Helper: real evaluation linear map `G ↦ G(p)` on `MvPolynomial (Fin 2) ℝ`. -/
private noncomputable def evalRealLM (p : ℝ × ℝ) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.aeval ![p.1, p.2]).toLinearMap

/-- Helper: complex real-part / imag-part evaluation linear maps `G ↦ Re(G_ℂ(p))`, `Im(G_ℂ(p))`. -/
private noncomputable def evalComplexReLM (p : ℂ × ℂ) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp
    ((MvPolynomial.aeval ![p.1, p.2]).toLinearMap.restrictScalars ℝ)

private noncomputable def evalComplexImLM (p : ℂ × ℂ) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  Complex.imCLM.toLinearMap.comp
    ((MvPolynomial.aeval ![p.1, p.2]).toLinearMap.restrictScalars ℝ)

private lemma evalComplex_eq_zero_of_re_im {p : ℂ × ℂ} {G : MvPolynomial (Fin 2) ℝ}
    (hre : evalComplexReLM p G = 0) (him : evalComplexImLM p G = 0) :
    MvPolynomial.eval ![p.1, p.2] (G.map (algebraMap ℝ ℂ)) = 0 := by
  have hev : MvPolynomial.eval ![p.1, p.2] (G.map (algebraMap ℝ ℂ)) =
      MvPolynomial.aeval ![p.1, p.2] G := by
    rw [MvPolynomial.eval_map]; rfl
  rw [hev]
  exact Complex.ext hre him

private lemma evalComplex_conj_eq_zero {p : ℂ × ℂ} {G : MvPolynomial (Fin 2) ℝ}
    (h0 : MvPolynomial.eval ![p.1, p.2] (G.map (algebraMap ℝ ℂ)) = 0) :
    MvPolynomial.eval ![starRingEnd ℂ p.1, starRingEnd ℂ p.2] (G.map (algebraMap ℝ ℂ)) = 0 := by
  have hcomp : (MvPolynomial.eval ![starRingEnd ℂ p.1, starRingEnd ℂ p.2]).comp
      (MvPolynomial.map (algebraMap ℝ ℂ)) =
      (starRingEnd ℂ).comp
        ((MvPolynomial.eval ![p.1, p.2]).comp (MvPolynomial.map (algebraMap ℝ ℂ))) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  have h1 := RingHom.congr_fun hcomp G
  simpa [h0] using h1

/-- Helper: every continuous periodic orbit `γ : ℝ → ℝ × ℝ` is bounded on `ℝ`. -/
private lemma periodicOrbit_bounded (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) :
    ∃ R : ℝ, ∀ t : ℝ, |(γ t).1| ≤ R ∧ |(γ t).2| ≤ R := by
  rcases hper with ⟨hT, hdx, hdy, hshift, _⟩
  have hcont : Continuous γ :=
    Continuous.prodMk
      (continuous_iff_continuousAt.mpr fun t ↦ (hdx t).continuousAt)
      (continuous_iff_continuousAt.mpr fun t ↦ (hdy t).continuousAt)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_refl 0, le_of_lt hT⟩
  obtain ⟨t₁, _, ht₁⟩ := hcomp.exists_isMaxOn hne (hcont.fst.abs.continuousOn)
  obtain ⟨t₂, _, ht₂⟩ := hcomp.exists_isMaxOn hne (hcont.snd.abs.continuousOn)
  refine ⟨max |(γ t₁).1| |(γ t₂).2|, fun t ↦ ?_⟩
  -- Reduce `t` modulo `T` into `[0, T]`.
  have hper_int : ∀ (k : ℤ) (s : ℝ), γ (s + k * T) = γ s := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have : s + ↑((n : ℤ) + 1) * T = (s + ↑(n : ℤ) * T) + T := by push_cast; ring
      rw [this, hshift, ih]
    | pred n ih =>
      intro s
      have : s + ↑(- (n : ℤ) - 1) * T + T = s + ↑(-(n : ℤ)) * T := by push_cast; ring
      rw [← hshift (s + ↑(-(n : ℤ) - 1) * T), this, ih]
  set k : ℤ := ⌊t / T⌋
  set s : ℝ := t - k * T
  have hs0 : 0 ≤ s := by
    dsimp only [s, k]
    have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have h2 : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp h1
    linarith
  have hsT : s ≤ T := by
    dsimp only [s, k]
    have h1 : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have h2 : t < ((⌊t / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h1
    linarith
  have hγeq : γ t = γ s := by
    have : t = s + k * T := by dsimp only [s]; ring
    rw [this, hper_int]
  rw [hγeq]
  exact ⟨le_trans (ht₁ ⟨hs0, hsT⟩) (le_max_left _ _),
    le_trans (ht₂ ⟨hs0, hsT⟩) (le_max_right _ _)⟩

/-- **Singular-Curve Harnack Sharpening for `d ≥ 5`**:
Any irreducible real polynomial `F ∈ ℝ[x, y]` of degree `d ≥ 5` invariant under `X` that has at
least one complex singular point `p₀ ∈ ℂ × ℂ` (`F_ℂ(p₀) = F_{ℂ,x}(p₀) = F_{ℂ,y}(p₀) = 0`)
carries at most `hBound d - 1 = rNonZeroBound (d - 1)` distinct periodic orbits of `X`. -/
theorem singular_curve_orbit_bound_ge_five (X : PlanarPolyVF) {F : MvPolynomial (Fin 2) ℝ}
    (hF_irr : Irreducible F) (hF_deg : 5 ≤ F.totalDegree)
    (hF_inv : F ∣ X.P * MvPolynomial.pderiv 0 F + X.Q * MvPolynomial.pderiv 1 F)
    (p₀ : ℂ × ℂ)
    (hp₀_0 : MvPolynomial.eval ![p₀.1, p₀.2] (F.map (algebraMap ℝ ℂ)) = 0)
    (hp₀_x : MvPolynomial.eval ![p₀.1, p₀.2] ((MvPolynomial.pderiv 0 F).map (algebraMap ℝ ℂ)) = 0)
    (hp₀_y : MvPolynomial.eval ![p₀.1, p₀.2] ((MvPolynomial.pderiv 1 F).map (algebraMap ℝ ℂ)) = 0)
    {N : ℕ} (T : Fin N → ℝ) (γ : Fin N → ℝ → ℝ × ℝ)
    (hper : ∀ i, X.IsPeriodicOrbit (T i) (γ i))
    (hon : ∀ i t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] F = 0)
    (hdisj : ∀ i j, i ≠ j → Set.range (γ i) ≠ Set.range (γ j)) :
    N ≤ hBound F.totalDegree - 1 := by
  classical
  set d := F.totalDegree
  have h2tri : 2 * ((d - 1) * (d - 2) / 2) = (d - 1) * (d - 2) := by
    have h2 := two_dvd_mul_pred_s6 (d - 1)
    rw [show d - 1 - 1 = d - 2 by omega] at h2
    exact Nat.mul_div_cancel' h2
  have h2triD : 2 * (d * (d - 1) / 2) = d * (d - 1) := two_mul_tri_div_two_s6 d
  by_contra hN
  have hN_ge : hBound d ≤ N := by omega
  set M : ℕ := (d - 1) * (d - 2) / 2
  have hM_ge1 : 1 ≤ M := by
    have h1 : 4 ≤ d - 1 := by omega
    have h2 : 3 ≤ d - 2 := by omega
    have : 2 * 1 ≤ (d - 1) * (d - 2) := by nlinarith
    omega
  have hM_le_N : M ≤ N := by
    have : hBound d = M + aVal d := by rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨k, hk⟩; simp [hk, hBound, M]
    omega
  -- Complex irreducibility of `F_ℂ` (using `γ 0`, since `1 ≤ M ≤ N`).
  have hFC_irr : Irreducible (F.map (algebraMap ℝ ℂ)) :=
    irreducible_map_complex_of_periodicOrbit X (hper ⟨0, by omega⟩) hF_irr (by omega) (hon ⟨0, by omega⟩)
  have hFC_deg : (F.map (algebraMap ℝ ℂ)).totalDegree = d := totalDegree_map_ofReal_eq F
  -- Helper: real/complex point avoidance of singular points on orbits.
  have hp₀_not_on_orbit : ∀ (i : Fin N) (t : ℝ),
      (((γ i t).1 : ℂ), ((γ i t).2 : ℂ)) ≠ p₀ := by
    intro i t heq
    have hreg := periodicOrbit_avoids_singular_point X (hper i) hF_irr (by omega) (hon i) hF_inv t
    have h1 : p₀.1 = ((γ i t).1 : ℂ) := (congr_arg Prod.fst heq).symm
    have h2 : p₀.2 = ((γ i t).2 : ℂ) := (congr_arg Prod.snd heq).symm
    rw [h1, h2] at hp₀_x hp₀_y
    have hx0 : MvPolynomial.eval ![(γ i t).1, (γ i t).2] (MvPolynomial.pderiv 0 F) = 0 := by
      have : ((MvPolynomial.eval ![(γ i t).1, (γ i t).2] (MvPolynomial.pderiv 0 F) : ℝ) : ℂ) = 0 := by
        rw [← eval_map_ofReal]; exact hp₀_x
      exact Complex.ofReal_eq_zero.mp this
    have hy0 : MvPolynomial.eval ![(γ i t).1, (γ i t).2] (MvPolynomial.pderiv 1 F) = 0 := by
      have : ((MvPolynomial.eval ![(γ i t).1, (γ i t).2] (MvPolynomial.pderiv 1 F) : ℝ) : ℂ) = 0 := by
        rw [← eval_map_ofReal]; exact hp₀_y
      exact Complex.ofReal_eq_zero.mp this
    exact hreg.elim (fun h ↦ h hx0) (fun h ↦ h hy0)
  -- Construct `d - 3` distinct real points `E_extra` on `{F = 0}` disjoint from all `M` orbits
  -- `γ 0, ..., γ (M-1)` AND distinct from `(p₀.1.re, p₀.2.re)`!
  have hex_extra : ∃ E_extra : Finset (ℝ × ℝ), E_extra.card = d - 3 ∧
      (∀ q ∈ E_extra, MvPolynomial.eval ![q.1, q.2] F = 0) ∧
      (∀ q ∈ E_extra, ∀ i : Fin M, q ∉ Set.range (γ ⟨i.1, by omega⟩)) ∧
      (∀ q ∈ E_extra, ((q.1 : ℂ), (q.2 : ℂ)) ≠ p₀) := by
    by_cases hpar : Even d
    · -- `d` even: `aVal d = 1`, so `M + 1 ≤ N`, take `d - 3` points on `γ M`!
      have ha1 : aVal d = 1 := by
        unfold aVal; rw [ite_eq_left hpar]
      have hM1_lt : M < N := by
        have : hBound d = M + aVal d := by rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨k, hk⟩; simp [hk, hBound, M]
        omega
      obtain ⟨E_extra, hE_sub, hE_card⟩ :=
        (periodicOrbit_infinite X (hper ⟨M, hM1_lt⟩)).exists_subset_card_eq (d - 3)
      refine ⟨E_extra, hE_card, ?_, ?_, ?_⟩
      · intro q hq; obtain ⟨t, rfl⟩ := hE_sub hq; exact hon ⟨M, hM1_lt⟩ t
      · intro q hq i hi
        have hdisj_i := periodicOrbit_disjoint_of_range_ne X
          (hper ⟨M, hM1_lt⟩) (hper ⟨i.1, by omega⟩) (hdisj ⟨M, hM1_lt⟩ ⟨i.1, by omega⟩ (by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega))
        exact Set.disjoint_left.mp hdisj_i (hE_sub hq) hi
      · intro q hq; obtain ⟨t, rfl⟩ := hE_sub hq; exact hp₀_not_on_orbit ⟨M, hM1_lt⟩ t
    · -- `d` odd: use `odd_degree_points_outside_compact`!
      have hodd : Odd d := Nat.not_even_iff_odd.mp hpar
      choose Rfn hRfn using fun i : Fin M ↦ periodicOrbit_bounded X (hper ⟨i.1, by omega⟩)
      let Rmax : ℝ := (insert (0 : ℝ) ((Finset.univ : Finset (Fin M)).image Rfn)).max'
        (Finset.insert_nonempty _ _)
      obtain ⟨E_extra, hE_card, hE_van, hE_out, hE_notB⟩ :=
        odd_degree_points_outside_compact hF_irr.ne_zero hodd Rmax {(p₀.1.re, p₀.2.re)} (d - 3)
      refine ⟨E_extra, hE_card, hE_van, ?_, ?_⟩
      · intro q hq i hi
        obtain ⟨t, rfl⟩ := hi
        have hle := hRfn i t
        have hRle : Rfn i ≤ Rmax :=
          Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Rfn (Finset.mem_univ i)))
        rcases hE_out _ hq with hx | hy <;> linarith
      · intro q hq heq
        apply hE_notB q hq
        rw [Finset.mem_singleton]
        exact Prod.ext (by simpa using (congr_arg (fun z : ℂ × ℂ ↦ z.1.re) heq))
          (by simpa using (congr_arg (fun z : ℂ × ℂ ↦ z.2.re) heq))
  obtain ⟨E_extra, hE_card, hE_van, hE_disj, hE_nep0⟩ := hex_extra
  -- Helper: any nonzero real `G` of degree `≤ d - 2` cannot be divisible by `F` (nor `F_ℂ ∣ G_ℂ`).
  have hnot_dvd_of_deg : ∀ {G : MvPolynomial (Fin 2) ℝ}, G ≠ 0 → G.totalDegree ≤ d - 2 →
      ¬ (F ∣ G) ∧ ¬ (F.map (algebraMap ℝ ℂ) ∣ G.map (algebraMap ℝ ℂ)) := by
    intro G hG_ne hG_deg
    have hGC_ne : G.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦
      hG_ne (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by rw [h0, map_zero]))
    have hGC_deg : (G.map (algebraMap ℝ ℂ)).totalDegree ≤ d - 2 :=
      (totalDegree_map_ofReal_eq G).le.trans hG_deg
    have hC_ndvd : ¬ (F.map (algebraMap ℝ ℂ) ∣ G.map (algebraMap ℝ ℂ)) := by
      rintro ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hGC_ne (by rw [hQ, h0, mul_zero])
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hFC_irr.ne_zero hQ_ne
      rw [← hQ, hFC_deg] at hsum; omega
    exact ⟨fun ⟨Q, hQ⟩ ↦ hC_ndvd ⟨Q.map (algebraMap ℝ ℂ), by rw [hQ, map_mul]⟩, hC_ndvd⟩
  -- Helper: weighted zero set `S_i, T_i` of `G` on orbit `γ i` with `S_i.card + T_i.card ≥ 2`.
  have horbit_wt : ∀ (G : MvPolynomial (Fin 2) ℝ), G ≠ 0 → G.totalDegree ≤ d - 2 →
      ∀ (i : Fin M), MvPolynomial.eval ![(γ ⟨i.1, by omega⟩ 0).1, (γ ⟨i.1, by omega⟩ 0).2] G = 0 →
      ∃ (Si Ti : Finset (ℝ × ℝ)), Ti ⊆ Si ∧
        (∀ q ∈ Si, q ∈ Set.range (γ ⟨i.1, by omega⟩)) ∧
        (∀ q ∈ Si, MvPolynomial.eval ![q.1, q.2] G = 0) ∧
        (∀ q ∈ Ti, MvPolynomial.eval ![q.1, q.2]
          (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
           MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) = 0) ∧
        2 ≤ Si.card + Ti.card := by
    intro G hG_ne hG_deg i hG0
    have hG_deg1 : 1 ≤ G.totalDegree := by
      by_contra h0
      have hGc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show G.totalDegree = 0 by omega)
      rw [hGc, MvPolynomial.eval_C] at hG0
      exact hG_ne (by rw [hGc, hG0, map_zero])
    have hG_nzero : ∃ t, MvPolynomial.eval ![(γ ⟨i.1, by omega⟩ t).1, (γ ⟨i.1, by omega⟩ t).2] G ≠ 0 := by
      by_contra hall; push Not at hall
      exact not_eval_eq_zero_on_periodicOrbit (hper ⟨i.1, by omega⟩) hF_irr (by omega)
        hG_ne hG_deg1 (hnot_dvd_of_deg hG_ne hG_deg).1 (hon ⟨i.1, by omega⟩) hall
    rcases periodicOrbit_weighted_zeros X (hper ⟨i.1, by omega⟩) F G
        (hon ⟨i.1, by omega⟩) ⟨0, hG0⟩ hG_nzero with
      ⟨p₁, p₂, hp₁, hp₂, hne, hG₁, hG₂⟩ | ⟨p, hp, hGp, hJ⟩
    · refine ⟨{p₁, p₂}, ∅, Finset.empty_subset _, ?_, ?_, by simp, ?_⟩
      · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp₁
        · rw [Finset.mem_singleton.mp hq]; exact hp₂
      · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hG₁
        · rw [Finset.mem_singleton.mp hq]; exact hG₂
      · rw [Finset.card_pair hne]; simp
    · refine ⟨{p}, {p}, subset_rfl, fun q hq ↦ by rwa [Finset.mem_singleton.mp hq], by simp [hGp], ?_, by simp⟩
      intro q hq; rw [Finset.mem_singleton.mp hq]
      simpa [MvPolynomial.eval_sub, MvPolynomial.eval_mul] using hJ
  -- Split into Subcase 1 (`p₀` real) vs Subcase 2 (`p₀` non-real)!
  by_cases hreal : p₀.1.im = 0 ∧ p₀.2.im = 0
  · -- Subcase 1: `p₀` is real! Set `pR := (p₀.1.re, p₀.2.re)`.
    set pR : ℝ × ℝ := (p₀.1.re, p₀.2.re)
    have hpR_eq : ((pR.1 : ℂ), (pR.2 : ℂ)) = p₀ :=
      Prod.ext (Complex.ext rfl (by simp [hreal.1])) (Complex.ext rfl (by simp [hreal.2]))
    have hpR_F : MvPolynomial.eval ![pR.1, pR.2] F = 0 := by
      have : ((MvPolynomial.eval ![pR.1, pR.2] F : ℝ) : ℂ) = 0 := by
        rw [← eval_map_ofReal, show ![(pR.1 : ℂ), (pR.2 : ℂ)] = ![p₀.1, p₀.2] by rw [← hpR_eq]]; exact hp₀_0
      exact Complex.ofReal_eq_zero.mp this
    have hpR_Fx : MvPolynomial.eval ![pR.1, pR.2] (MvPolynomial.pderiv 0 F) = 0 := by
      have : ((MvPolynomial.eval ![pR.1, pR.2] (MvPolynomial.pderiv 0 F) : ℝ) : ℂ) = 0 := by
        rw [← eval_map_ofReal, show ![(pR.1 : ℂ), (pR.2 : ℂ)] = ![p₀.1, p₀.2] by rw [← hpR_eq]]; exact hp₀_x
      exact Complex.ofReal_eq_zero.mp this
    have hpR_Fy : MvPolynomial.eval ![pR.1, pR.2] (MvPolynomial.pderiv 1 F) = 0 := by
      have : ((MvPolynomial.eval ![pR.1, pR.2] (MvPolynomial.pderiv 1 F) : ℝ) : ℂ) = 0 := by
        rw [← eval_map_ofReal, show ![(pR.1 : ℂ), (pR.2 : ℂ)] = ![p₀.1, p₀.2] by rw [← hpR_eq]]; exact hp₀_y
      exact Complex.ofReal_eq_zero.mp this
    -- Number of constraints: `1 + M + (d - 3) < d * (d - 1) / 2`.
    have hcount_lt : 1 + M + (d - 3) < (d - 2 + 1) * (d - 2 + 2) / 2 := by
      have h1 : (d - 2 + 1) * (d - 2 + 2) = d * (d - 1) := by
        have : d - 2 + 1 = d - 1 := by omega
        have : d - 2 + 2 = d := by omega
        rw [‹d - 2 + 1 = d - 1›, ‹d - 2 + 2 = d›]; ring
      rw [h1]
      have hring : d * (d - 1) = (d - 1) * (d - 2) + 2 * (d - 1) := by
        zify [show 2 ≤ d by omega]; ring
      omega
    let eEquiv : Fin (d - 3) ≃ E_extra := (Fintype.equivFinOfCardEq (by simp [hE_card])).symm
    let L : Fin (1 + M + (d - 3)) → (MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) := fun idx ↦
      if h0 : idx.1 = 0 then evalRealLM pR
      else if h1 : idx.1 < 1 + M then evalRealLM (γ ⟨idx.1 - 1, by omega⟩ 0)
      else evalRealLM (eEquiv ⟨idx.1 - (1 + M), by omega⟩).1
    obtain ⟨G, hG_ne, hG_deg, hGL⟩ := exists_nonzero_real_poly_of_constraints hcount_lt L
    have hGpR : MvPolynomial.eval ![pR.1, pR.2] G = 0 := by
      have h := hGL ⟨0, by omega⟩; simpa [L, evalRealLM] using h
    have hG_orb : ∀ i : Fin M,
        MvPolynomial.eval ![(γ ⟨i.1, by omega⟩ 0).1, (γ ⟨i.1, by omega⟩ 0).2] G = 0 := fun i ↦ by
      have h := hGL ⟨1 + i.1, by omega⟩
      have hne0 : ¬ (1 + i.1 = 0) := by omega
      have hlt : 1 + i.1 < 1 + M := by omega
      simpa [L, hne0, hlt, evalRealLM] using h
    have hG_ext : ∀ q ∈ E_extra, MvPolynomial.eval ![q.1, q.2] G = 0 := fun q hq ↦ by
      set j : Fin (d - 3) := eEquiv.symm ⟨q, hq⟩
      have h := hGL ⟨1 + M + j.1, by omega⟩
      have hne0 : ¬ (1 + M + j.1 = 0) := by omega
      have hnotlt : ¬ (1 + M + j.1 < 1 + M) := by omega
      have hsub : 1 + M + j.1 - (1 + M) = j.1 := by omega
      have heq : (eEquiv ⟨1 + M + j.1 - (1 + M), by omega⟩).1 = q := by
        have : (⟨1 + M + j.1 - (1 + M), by omega⟩ : Fin (d - 3)) = j := Fin.ext hsub
        rw [this]; simp [j]
      simp only [L, hne0, hnotlt, dite_false, evalRealLM, AlgHom.toLinearMap_apply, MvPolynomial.aeval_def] at h
      rwa [heq] at h
    have hG_deg1 : 1 ≤ G.totalDegree := by
      by_contra h0
      have hGc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show G.totalDegree = 0 by omega)
      rw [hGc, MvPolynomial.eval_C] at hGpR
      exact hG_ne (by rw [hGc, hGpR, map_zero])
    choose Sfn Tfn hTSfn hSorb hSG hTJ hwt using fun i : Fin M ↦ horbit_wt G hG_ne hG_deg i (hG_orb i)
    set S_orbs : Finset (ℝ × ℝ) := Finset.univ.biUnion Sfn
    set T_orbs : Finset (ℝ × ℝ) := Finset.univ.biUnion Tfn
    have hpair_S : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Sfn := by
      intro i _ j _ hij
      change Disjoint (Sfn i) (Sfn j)
      rw [Finset.disjoint_left]
      intro q hqi hqj
      have hdisj_ij := periodicOrbit_disjoint_of_range_ne X
        (hper ⟨i.1, by omega⟩) (hper ⟨j.1, by omega⟩) (hdisj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (by
          intro h; exact hij (Fin.ext (congr_arg (fun x : Fin N ↦ x.1) h))))
      exact Set.disjoint_left.mp hdisj_ij (hSorb i q hqi) (hSorb j q hqj)
    have hpair_T : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Tfn :=
      fun i hi j hj hij ↦ (hpair_S hi hj hij).mono (hTSfn i) (hTSfn j)
    have hwt_orbs : 2 * M ≤ S_orbs.card + T_orbs.card := by
      rw [Finset.card_biUnion hpair_S, Finset.card_biUnion hpair_T, ← Finset.sum_add_distrib]
      calc 2 * M = ∑ _i : Fin M, 2 := by simp [mul_comm]
        _ ≤ ∑ i : Fin M, ((Sfn i).card + (Tfn i).card) := Finset.sum_le_sum fun i _ ↦ hwt i
    have hpR_not_orbs : pR ∉ S_orbs := by
      intro hp
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
      obtain ⟨t, ht⟩ := hSorb i pR hi
      exact hp₀_not_on_orbit ⟨i.1, by omega⟩ t (by rw [ht, hpR_eq])
    have hpR_not_ext : pR ∉ E_extra := fun hp ↦ hE_nep0 pR hp hpR_eq
    have hdisj_ext_orbs : Disjoint E_extra S_orbs := by
      rw [Finset.disjoint_left]
      intro q hq hqS
      rcases Finset.mem_biUnion.mp hqS with ⟨i, _, hi⟩
      exact hE_disj q hq i (hSorb i q hi)
    set S_tot : Finset (ℝ × ℝ) := insert pR (E_extra ∪ S_orbs)
    set T_tot : Finset (ℝ × ℝ) := insert pR T_orbs
    have hTS_tot : T_tot ⊆ S_tot := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqT
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_biUnion.mp hqT with ⟨i, _, hi⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hTSfn i hi⟩))
    have hS_card : S_tot.card = 1 + (d - 3) + S_orbs.card := by
      rw [Finset.card_insert_of_notMem (by simp [hpR_not_ext, hpR_not_orbs]),
        Finset.card_union_of_disjoint hdisj_ext_orbs, hE_card]; omega
    have hT_card : T_tot.card = 1 + T_orbs.card := by
      have hpR_not_T : pR ∉ T_orbs := fun h ↦ hpR_not_orbs (by
        rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hTSfn i hi⟩)
      rw [Finset.card_insert_of_notMem hpR_not_T]; omega
    have hbez := bezout_weighted_count_le hF_irr hG_ne (hnot_dvd_of_deg hG_ne hG_deg).1
      (by omega) hG_deg1 S_tot T_tot hTS_tot
      (fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨hpR_F, hGpR⟩
        · rcases Finset.mem_union.mp hq with hqE | hqS
          · exact ⟨hE_van q hqE, hG_ext q hqE⟩
          · rcases Finset.mem_biUnion.mp hqS with ⟨i, _, hi⟩
            obtain ⟨t, rfl⟩ := hSorb i q hi
            exact ⟨hon ⟨i.1, by omega⟩ t, hSG i _ hi⟩)
      (fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hqT
        · simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul, hpR_Fx, hpR_Fy]
        · rcases Finset.mem_biUnion.mp hqT with ⟨i, _, hi⟩
          exact hTJ i q hi)
    have hprod_le : F.totalDegree * G.totalDegree ≤ d * (d - 2) := Nat.mul_le_mul_left d hG_deg
    have hring : d * (d - 2) + 1 = 2 + (d - 1) * (d - 2) + (d - 3) := by
      zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 3 ≤ d by omega]; ring
    omega
  · -- Subcase 2: `p₀` is non-real! Then `p₀ ≠ conj p₀`, both singular on `F_ℂ`!
    set p₀' : ℂ × ℂ := (starRingEnd ℂ p₀.1, starRingEnd ℂ p₀.2)
    have hp₀_ne : p₀ ≠ p₀' := by
      intro heq; apply hreal
      have h1 := congr_arg (fun z : ℂ × ℂ ↦ z.1.im) heq
      have h2 := congr_arg (fun z : ℂ × ℂ ↦ z.2.im) heq
      simp only [p₀', Complex.conj_im] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hp₀_not_real : ∀ q : ℝ × ℝ, ((q.1 : ℂ), (q.2 : ℂ)) ≠ p₀ ∧ ((q.1 : ℂ), (q.2 : ℂ)) ≠ p₀' := by
      intro q
      constructor
      · intro h; apply hreal
        have h1 := congr_arg (fun z : ℂ × ℂ ↦ z.1.im) h
        have h2 := congr_arg (fun z : ℂ × ℂ ↦ z.2.im) h
        simp at h1 h2; exact ⟨h1.symm, h2.symm⟩
      · intro h; apply hreal
        have h1 := congr_arg (fun z : ℂ × ℂ ↦ z.1.im) h
        have h2 := congr_arg (fun z : ℂ × ℂ ↦ z.2.im) h
        simp [p₀'] at h1 h2; exact ⟨by linarith, by linarith⟩
    -- Constraints: `2 + (M - 1) + (d - 3) = 1 + M + (d - 3) < d * (d - 1) / 2`.
    have hcount_lt : 2 + (M - 1) + (d - 3) < (d - 2 + 1) * (d - 2 + 2) / 2 := by
      have h1 : (d - 2 + 1) * (d - 2 + 2) = d * (d - 1) := by
        have : d - 2 + 1 = d - 1 := by omega
        have : d - 2 + 2 = d := by omega
        rw [‹d - 2 + 1 = d - 1›, ‹d - 2 + 2 = d›]; ring
      rw [h1]
      have hring : d * (d - 1) = (d - 1) * (d - 2) + 2 * (d - 1) := by
        zify [show 2 ≤ d by omega]; ring
      omega
    let eEquiv : Fin (d - 3) ≃ E_extra := (Fintype.equivFinOfCardEq (by simp [hE_card])).symm
    let L : Fin (2 + (M - 1) + (d - 3)) → (MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) := fun idx ↦
      if h0 : idx.1 = 0 then evalComplexReLM p₀
      else if h1 : idx.1 = 1 then evalComplexImLM p₀
      else if h2 : idx.1 < 2 + (M - 1) then evalRealLM (γ ⟨idx.1 - 2, by omega⟩ 0)
      else evalRealLM (eEquiv ⟨idx.1 - (2 + (M - 1)), by omega⟩).1
    obtain ⟨G, hG_ne, hG_deg, hGL⟩ := exists_nonzero_real_poly_of_constraints hcount_lt L
    have hGp0 : MvPolynomial.eval ![p₀.1, p₀.2] (G.map (algebraMap ℝ ℂ)) = 0 :=
      evalComplex_eq_zero_of_re_im
        (by have h := hGL ⟨0, by omega⟩; simp only [L, dite_true] at h; exact h)
        (by have h := hGL ⟨1, by omega⟩; simp only [L, one_ne_zero, dite_false, dite_true] at h; exact h)
    have hGp0' : MvPolynomial.eval ![p₀'.1, p₀'.2] (G.map (algebraMap ℝ ℂ)) = 0 :=
      evalComplex_conj_eq_zero hGp0
    have hG_orb : ∀ i : Fin (M - 1),
        MvPolynomial.eval ![(γ ⟨i.1, by omega⟩ 0).1, (γ ⟨i.1, by omega⟩ 0).2] G = 0 := fun i ↦ by
      have h := hGL ⟨2 + i.1, by omega⟩
      have hne0 : ¬ (2 + i.1 = 0) := by omega
      have hne1 : ¬ (2 + i.1 = 1) := by omega
      have hlt : 2 + i.1 < 2 + (M - 1) := by omega
      simpa [L, hne0, hne1, hlt, evalRealLM] using h
    have hG_ext : ∀ q ∈ E_extra, MvPolynomial.eval ![q.1, q.2] G = 0 := fun q hq ↦ by
      set j : Fin (d - 3) := eEquiv.symm ⟨q, hq⟩
      have h := hGL ⟨2 + (M - 1) + j.1, by omega⟩
      have hne0 : ¬ (2 + (M - 1) + j.1 = 0) := by omega
      have hne1 : ¬ (2 + (M - 1) + j.1 = 1) := by omega
      have hnotlt : ¬ (2 + (M - 1) + j.1 < 2 + (M - 1)) := by omega
      have hsub : 2 + (M - 1) + j.1 - (2 + (M - 1)) = j.1 := by omega
      have heq : (eEquiv ⟨2 + (M - 1) + j.1 - (2 + (M - 1)), by omega⟩).1 = q := by
        have : (⟨2 + (M - 1) + j.1 - (2 + (M - 1)), by omega⟩ : Fin (d - 3)) = j := Fin.ext hsub
        rw [this]; simp [j]
      simp only [L, hne0, hne1, hnotlt, dite_false, evalRealLM, AlgHom.toLinearMap_apply, MvPolynomial.aeval_def] at h
      rwa [heq] at h
    have hGC_ne : G.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦
      hG_ne (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by rw [h0, map_zero]))
    have hGC_deg1 : 1 ≤ (G.map (algebraMap ℝ ℂ)).totalDegree := by
      by_contra h0
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (show (G.map (algebraMap ℝ ℂ)).totalDegree = 0 by omega)
      rw [hc, MvPolynomial.eval_C] at hGp0
      exact hGC_ne (by rw [hc, hGp0, map_zero])
    choose Sfn Tfn hTSfn hSorb hSG hTJ hwt using
      fun i : Fin (M - 1) ↦ horbit_wt G hG_ne hG_deg ⟨i.1, by omega⟩ (hG_orb i)
    set S_orbs : Finset (ℝ × ℝ) := Finset.univ.biUnion Sfn
    set T_orbs : Finset (ℝ × ℝ) := Finset.univ.biUnion Tfn
    have hpair_S : ((Finset.univ : Finset (Fin (M - 1))) : Set (Fin (M - 1))).PairwiseDisjoint Sfn := by
      intro i _ j _ hij
      change Disjoint (Sfn i) (Sfn j)
      rw [Finset.disjoint_left]; intro q hqi hqj
      have hdisj_ij := periodicOrbit_disjoint_of_range_ne X
        (hper ⟨i.1, by omega⟩) (hper ⟨j.1, by omega⟩) (hdisj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (by
          intro h; exact hij (Fin.ext (congr_arg (fun x : Fin N ↦ x.1) h))))
      exact Set.disjoint_left.mp hdisj_ij (hSorb i q hqi) (hSorb j q hqj)
    have hpair_T : ((Finset.univ : Finset (Fin (M - 1))) : Set (Fin (M - 1))).PairwiseDisjoint Tfn :=
      fun i hi j hj hij ↦ (hpair_S hi hj hij).mono (hTSfn i) (hTSfn j)
    have hwt_orbs : 2 * (M - 1) ≤ S_orbs.card + T_orbs.card := by
      rw [Finset.card_biUnion hpair_S, Finset.card_biUnion hpair_T, ← Finset.sum_add_distrib]
      calc 2 * (M - 1) = ∑ _i : Fin (M - 1), 2 := by simp [mul_comm]
        _ ≤ ∑ i : Fin (M - 1), ((Sfn i).card + (Tfn i).card) := Finset.sum_le_sum fun i _ ↦ hwt i
    have hdisj_ext_orbs : Disjoint E_extra S_orbs := by
      rw [Finset.disjoint_left]; intro q hq hqS
      rcases Finset.mem_biUnion.mp hqS with ⟨i, _, hi⟩
      exact hE_disj q hq ⟨i.1, by omega⟩ (hSorb i q hi)
    let toC : ℝ × ℝ → ℂ × ℂ := fun q ↦ ((q.1 : ℂ), (q.2 : ℂ))
    have htoC_inj : Function.Injective toC := fun a b h ↦
      Prod.ext (Complex.ofReal_injective (congr_arg Prod.fst h))
        (Complex.ofReal_injective (congr_arg Prod.snd h))
    set S_realC : Finset (ℂ × ℂ) := (E_extra ∪ S_orbs).image toC
    set T_realC : Finset (ℂ × ℂ) := T_orbs.image toC
    set S_tot : Finset (ℂ × ℂ) := insert p₀ (insert p₀' S_realC)
    set T_tot : Finset (ℂ × ℂ) := insert p₀ (insert p₀' T_realC)
    have hTS_tot : T_tot ⊆ S_tot := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
          rcases Finset.mem_biUnion.mp hq with ⟨i, _, hi⟩
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨q, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hTSfn i hi⟩), rfl⟩))
    have hS_card : S_tot.card = 2 + (d - 3) + S_orbs.card := by
      have hp0_not : p₀ ∉ insert p₀' S_realC := by
        simp only [Finset.mem_insert, S_realC, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨hp₀_ne, fun q _ h ↦ (hp₀_not_real q).1 h⟩
      have hp0'_not : p₀' ∉ S_realC := by
        simp only [S_realC, Finset.mem_image, not_exists, not_and]
        exact fun q _ h ↦ (hp₀_not_real q).2 h
      rw [Finset.card_insert_of_notMem hp0_not, Finset.card_insert_of_notMem hp0'_not,
        Finset.card_image_of_injective _ htoC_inj, Finset.card_union_of_disjoint hdisj_ext_orbs,
        hE_card]; omega
    have hT_card : T_tot.card = 2 + T_orbs.card := by
      have hp0_not : p₀ ∉ insert p₀' T_realC := by
        simp only [Finset.mem_insert, T_realC, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨hp₀_ne, fun q _ h ↦ (hp₀_not_real q).1 h⟩
      have hp0'_not : p₀' ∉ T_realC := by
        simp only [T_realC, Finset.mem_image, not_exists, not_and]
        exact fun q _ h ↦ (hp₀_not_real q).2 h
      rw [Finset.card_insert_of_notMem hp0_not, Finset.card_insert_of_notMem hp0'_not,
        Finset.card_image_of_injective _ htoC_inj]; omega
    have hbez := bezout_weighted_count_le (K := ℂ) hFC_irr hGC_ne
      (hnot_dvd_of_deg hG_ne hG_deg).2 (by rw [hFC_deg]; omega) hGC_deg1 S_tot T_tot hTS_tot
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨hp₀_0, hGp0⟩
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact ⟨evalComplex_conj_eq_zero hp₀_0, hGp0'⟩
          · rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
            rcases Finset.mem_union.mp hq with hqE | hqS
            · exact ⟨by rw [show ![((toC q).1), ((toC q).2)] = ![(q.1 : ℂ), (q.2 : ℂ)] from rfl, eval_map_ofReal, hE_van q hqE, Complex.ofReal_zero],
                by rw [show ![((toC q).1), ((toC q).2)] = ![(q.1 : ℂ), (q.2 : ℂ)] from rfl, eval_map_ofReal, hG_ext q hqE, Complex.ofReal_zero]⟩
            · rcases Finset.mem_biUnion.mp hqS with ⟨i, _, hi⟩
              obtain ⟨t, rfl⟩ := hSorb i q hi
              exact ⟨by rw [show ![((toC (γ ⟨i.1, by omega⟩ t)).1), ((toC (γ ⟨i.1, by omega⟩ t)).2)] = ![((γ ⟨i.1, by omega⟩ t).1 : ℂ), ((γ ⟨i.1, by omega⟩ t).2 : ℂ)] from rfl, eval_map_ofReal, hon ⟨i.1, by omega⟩ t, Complex.ofReal_zero],
                by rw [show ![((toC (γ ⟨i.1, by omega⟩ t)).1), ((toC (γ ⟨i.1, by omega⟩ t)).2)] = ![((γ ⟨i.1, by omega⟩ t).1 : ℂ), ((γ ⟨i.1, by omega⟩ t).2 : ℂ)] from rfl, eval_map_ofReal, hSG i _ hi, Complex.ofReal_zero]⟩)
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul, pderiv_map_ofReal, hp₀_x, hp₀_y]
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, pderiv_map_ofReal,
              show ![p₀'.1, p₀'.2] = ![starRingEnd ℂ p₀.1, starRingEnd ℂ p₀.2] from rfl,
              evalComplex_conj_eq_zero hp₀_x, evalComplex_conj_eq_zero hp₀_y, zero_mul, sub_self]
          · rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
            rcases Finset.mem_biUnion.mp hq with ⟨i, _, hi⟩
            simp only [pderiv_map_ofReal, ← map_mul, ← map_sub, toC, eval_map_ofReal, hTJ i q hi, Complex.ofReal_zero])
    have hprod_le : (F.map (algebraMap ℝ ℂ)).totalDegree * (G.map (algebraMap ℝ ℂ)).totalDegree ≤
        d * (d - 2) := by
      rw [hFC_deg]
      exact Nat.mul_le_mul_left d ((totalDegree_map_ofReal_eq G).le.trans hG_deg)
    have hring : d * (d - 2) + 1 = 2 + (d - 1) * (d - 2) + (d - 3) := by
      zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 3 ≤ d by omega]; ring
    omega


end LogarithmicRigidity
