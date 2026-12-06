/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section6Part1QuarticCore

namespace LogarithmicRigidity

open MvPolynomial

set_option maxHeartbeats 800000 in
private lemma pderiv_linAlgHom3_eq_zero_of_unit
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : IsUnit M.det)
    (F : MvPolynomial (Fin 3) ℂ) (q : Fin 3 → ℂ)
    (h0 : MvPolynomial.eval q (MvPolynomial.pderiv 0 (linAlgHom3 M F)) = 0)
    (h1 : MvPolynomial.eval q (MvPolynomial.pderiv 1 (linAlgHom3 M F)) = 0)
    (h2 : MvPolynomial.eval q (MvPolynomial.pderiv 2 (linAlgHom3 M F)) = 0) :
    ∀ j : Fin 3, MvPolynomial.eval (M.mulVec q) (MvPolynomial.pderiv j F) = 0 := by
  let v : Fin 3 → ℂ := fun j ↦ MvPolynomial.eval (M.mulVec q) (MvPolynomial.pderiv j F)
  have hv_zero : M.transpose.mulVec v = 0 := by
    ext k
    have hk : MvPolynomial.eval q (MvPolynomial.pderiv k (linAlgHom3 M F)) = 0 :=
      match k with | 0 => h0 | 1 => h1 | 2 => h2
    rw [pderiv_linAlgHom3, map_sum] at hk
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, eval_linAlgHom3,
      map_mul, MvPolynomial.eval_C, Pi.zero_apply] using hk
  have hdetT : IsUnit M.transpose.det := by rwa [Matrix.det_transpose]
  have hv0 : v = 0 := by
    have := congr_arg ((M.transpose)⁻¹.mulVec) hv_zero
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  intro j; exact congr_fun hv0 j

set_option maxHeartbeats 800000 in
private lemma evalZ1_linAlgHom3_block (N : Matrix (Fin 2) (Fin 2) ℂ) (P : MvPolynomial (Fin 3) ℂ) :
    evalZ1 (linAlgHom3 ![![N 0 0, N 0 1, 0], ![N 1 0, N 1 1, 0], ![0, 0, 1]] P) =
      MvPolynomial.aeval
        ![MvPolynomial.C (N 0 0) * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (N 0 1) * MvPolynomial.X (1 : Fin 2),
          MvPolynomial.C (N 1 0) * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (N 1 1) * MvPolynomial.X (1 : Fin 2)]
        (evalZ1 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [evalZ1, linAlgHom3]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]; congr 1
    fin_cases i <;> simp [evalZ1, linAlgHom3, linSubst3, Fin.sum_univ_three]

set_option maxHeartbeats 4000000 in
private lemma singular_quartic_one_sing_contradiction (X : PlanarPolyVF)
    (ω : HomogOneForm 3) (hω_sat : ω.IsSaturated)
    {F : MvPolynomial (Fin 2) ℝ} (hF_irr : Irreducible F) (hF_deg : F.totalDegree = 4)
    (hF_inv : F ∣ X.P * MvPolynomial.pderiv 0 F + X.Q * MvPolynomial.pderiv 1 F)
    (hF_nd : ω.IsNonDicriticalCurve (homogPoly3 4 (F.map (algebraMap ℝ ℂ))))
    (T : Fin 3 → ℝ) (γ : Fin 3 → ℝ → ℝ × ℝ)
    (hper : ∀ i, X.IsPeriodicOrbit (T i) (γ i))
    (hon : ∀ i t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] F = 0)
    (hdisj : ∀ i j, i ≠ j → Set.range (γ i) ≠ Set.range (γ j))
    (p₀ : Fin 3 → ℂ) (hp₀_ne : p₀ ≠ 0)
    (hp₀_sing : ∀ j : Fin 3, MvPolynomial.eval p₀
      (MvPolynomial.pderiv j (homogPoly3 4 (F.map (algebraMap ℝ ℂ)))) = 0)
    (huniq : ∀ q : Fin 3 → ℂ, q ≠ 0 →
      (∀ j : Fin 3, MvPolynomial.eval q
        (MvPolynomial.pderiv j (homogPoly3 4 (F.map (algebraMap ℝ ℂ)))) = 0) →
      ∃ c : ℂ, q = c • p₀) : False := by
  classical
  set F_ℂ := F.map (algebraMap ℝ ℂ)
  set F_hom := homogPoly3 4 F_ℂ
  have hFC_irr : Irreducible F_ℂ :=
    irreducible_map_complex_of_periodicOrbit X (hper 0) hF_irr (by omega) (hon 0)
  have hFC_deg : F_ℂ.totalDegree = 4 := by
    rw [totalDegree_map_complex, hF_deg]
  have hF_hom_hom : F_hom.IsHomogeneous 4 := homogPoly3_isHomogeneous (le_of_eq hFC_deg)
  -- Step 1: Since `F_hom` has real coefficients, `conj p₀` is also singular, hence proportional
  -- to `p₀`. Rescaling by `(p₀ j)⁻¹` (`p₀ j ≠ 0`) produces a REAL singular vector `v₀ : Fin 3 → ℝ`.
  have hex_real_v₀ : ∃ v₀ : Fin 3 → ℝ, v₀ ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (fun i ↦ (v₀ i : ℂ)) = c • p₀ := by
    have hconj_sing : ∀ j : Fin 3, MvPolynomial.eval (fun i ↦ star (p₀ i))
        (MvPolynomial.pderiv j F_hom) = 0 := by
      intro j
      have hhom_real : F_hom = (homogReal3 4 F).map (algebraMap ℝ ℂ) := by
        dsimp only [F_hom, F_ℂ, homogPoly3, homogReal3]
        rw [map_sum]
        have hsupp : (F.map (algebraMap ℝ ℂ)).support = F.support := by
          ext e
          simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq,
            map_eq_zero_iff (algebraMap ℝ ℂ) Complex.ofReal_injective]
        rw [hsupp]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [MvPolynomial.map_monomial, MvPolynomial.coeff_map]
      have hpd_real : MvPolynomial.pderiv j F_hom =
          (MvPolynomial.pderiv j (homogReal3 4 F)).map (algebraMap ℝ ℂ) := by
        rw [hhom_real, MvPolynomial.pderiv_map]
      rw [hpd_real]
      have h1 : ∀ P : MvPolynomial (Fin 3) ℝ,
          MvPolynomial.eval (fun i ↦ star (p₀ i)) (P.map (algebraMap ℝ ℂ)) =
          star (MvPolynomial.eval p₀ (P.map (algebraMap ℝ ℂ))) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C r => simp
        | add a b ha hb => simp only [map_add, star_add, ha, hb]
        | mul_X a k ha => simp only [map_mul, MvPolynomial.map_X, eval_X, star_mul', ha]
      rw [h1, ← hpd_real, hp₀_sing j, star_zero]
    have hconj_ne : (fun i ↦ star (p₀ i)) ≠ 0 := fun h0 ↦ hp₀_ne (by
      ext i; have := congr_fun h0 i; simpa using congr_arg star this)
    obtain ⟨lamc, hlam⟩ := huniq (fun i ↦ star (p₀ i)) hconj_ne hconj_sing
    have hex_j : ∃ j : Fin 3, p₀ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hp₀_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    let w : Fin 3 → ℂ := (p₀ j₀)⁻¹ • p₀
    have hw_real : ∀ i : Fin 3, star (w i) = w i := by
      have hwj : w j₀ = 1 := by simp [w, hj₀]
      have hconj_w : (fun i ↦ star (w i)) = (star (p₀ j₀)⁻¹ * lamc * p₀ j₀) • w := by
        ext i
        have hi := congr_fun hlam i
        simp only [w, Pi.smul_apply, smul_eq_mul, star_mul'] at hi ⊢
        rw [hi]; field_simp [hj₀]
      have hcoeff1 : star (p₀ j₀)⁻¹ * lamc * p₀ j₀ = 1 := by
        have h := congr_fun hconj_w j₀
        simpa [hwj] using h.symm
      intro i
      have h := congr_fun hconj_w i
      rw [hcoeff1, one_smul] at h
      exact h
    refine ⟨fun i ↦ (w i).re, fun h0 ↦ ?_, (p₀ j₀)⁻¹, inv_ne_zero hj₀, ?_⟩
    · have hj_re : (w j₀).re = 0 := congr_fun h0 j₀
      have hwj : w j₀ = 1 := by simp [w, hj₀]
      rw [hwj, Complex.one_re] at hj_re; exact one_ne_zero hj_re
    · ext i
      have him : (w i).im = 0 := by
        have h := congr_arg Complex.im (hw_real i)
        simp at h; linarith
      exact Complex.ext rfl (by change ((w i).re : ℂ).im = (w i).im; rw [Complex.ofReal_im, him])
  obtain ⟨v₀, hv₀_ne, c₀_sc, hc₀_ne, hv₀_eq⟩ := hex_real_v₀
  -- Step 2: Choose real projective chart `(α, β)` with `1 + α x + β y > 0` on all 3 orbits
  -- AND `D₀ = v₀ 2 + α v₀ 0 + β v₀ 1 ≠ 0`.
  choose Rfn hRfn using fun i : Fin 3 ↦ periodicOrbit_bounded X (hper i)
  let Rmax : ℝ := (insert (0 : ℝ) ((Finset.univ : Finset (Fin 3)).image Rfn)).max' (Finset.insert_nonempty _ _)
  let ε : ℝ := 1 / (4 * (Rmax + 1))
  have hε_pos : 0 < ε := by
    have : 0 ≤ Rmax := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    dsimp only [ε]; positivity
  have hv₀C_ne : (fun i ↦ (v₀ i : ℂ)) ≠ 0 := fun h0 ↦ hv₀_ne (by
    ext i; exact Complex.ofReal_injective (by simpa using congr_fun h0 i))
  obtain ⟨α, β, hα, hβ, hD₀C, _⟩ := exists_small_real_chart_avoiding hε_pos hv₀C_ne hv₀C_ne
  have hD₀ : v₀ 2 + α * v₀ 0 + β * v₀ 1 ≠ 0 := fun h0 ↦ hD₀C (by exact_mod_cast h0)
  have hD_pos : ∀ i t, 0 < 1 + α * (γ i t).1 + β * (γ i t).2 := by
    intro i t
    have hb := hRfn i t
    have hRle : Rfn i ≤ Rmax := Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Rfn (Finset.mem_univ i)))
    have hRmax_nn : 0 ≤ Rmax := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have h1 : |α * (γ i t).1| ≤ ε * Rmax := by
      rw [abs_mul]
      exact mul_le_mul hα.le (hb.1.trans hRle) (abs_nonneg _) hε_pos.le
    have h2 : |β * (γ i t).2| ≤ ε * Rmax := by
      rw [abs_mul]
      exact mul_le_mul hβ.le (hb.2.trans hRle) (abs_nonneg _) hε_pos.le
    have h3 : ε * Rmax < 1 / 4 := by
      dsimp only [ε]
      rw [one_div_mul_eq_div]
      have hpos : (0 : ℝ) < 4 * (Rmax + 1) := by positivity
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have ha1 := (abs_le.mp h1).1
    have hb1 := (abs_le.mp h2).1
    linarith
  set F₁ := chartTransformReal 4 α β F
  set D₀ := v₀ 2 + α * v₀ 0 + β * v₀ 1
  set x₀ : ℝ := v₀ 0 / D₀
  set y₀ : ℝ := v₀ 1 / D₀
  -- Translate `(x₀, y₀)` to `(0, 0)`: `F₂(X, Y) = F₁(X + x₀, Y + y₀)`.
  let transReal : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C x₀, MvPolynomial.X 1 + MvPolynomial.C y₀]
  let transRealInv : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C x₀, MvPolynomial.X 1 - MvPolynomial.C y₀]
  set F₂ := transReal F₁
  -- Express `F₂_hom = linAlgHom3 M_ct F_hom` where `M_ct = M_chart * M_trans`!
  let M_chart : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![-(α : ℂ), -(β : ℂ), 1]]
  let M_trans : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, (x₀ : ℂ)], ![0, 1, (y₀ : ℂ)], ![0, 0, 1]]
  let M_ct : Matrix (Fin 3) (Fin 3) ℂ := M_chart * M_trans
  have hM_ct_det : M_ct.det = 1 := by
    rw [Matrix.det_mul]
    have h1 : M_chart.det = 1 := by rw [Matrix.det_fin_three]; simp [M_chart]
    have h2 : M_trans.det = 1 := by rw [Matrix.det_fin_three]; simp [M_trans]
    rw [h1, h2, mul_one]
  have hM_ct_unit : IsUnit M_ct.det := by rw [hM_ct_det]; exact isUnit_one
  set F₂_hom := linAlgHom3 M_ct F_hom
  have hF₂_z1 : evalZ1 F₂_hom = F₂.map (algebraMap ℝ ℂ) := by
    have h1 := chartTransformReal_map_complex 4 α β F (le_of_eq hF_deg)
    -- `evalZ1 (linAlgHom3 (M_chart * M_trans) F_hom) = evalZ1 (linAlgHom3 M_trans (linAlgHom3 M_chart F_hom))`
    have hcomp : F₂_hom = linAlgHom3 M_trans (linAlgHom3 M_chart F_hom) := by
      dsimp only [F₂_hom, M_ct]
      exact (AlgHom.congr_fun (linAlgHom3_comp M_chart M_trans) F_hom).symm
    rw [hcomp]
    have htr : ∀ P : MvPolynomial (Fin 3) ℂ,
        evalZ1 (linAlgHom3 M_trans P) =
          MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C (x₀ : ℂ),
            MvPolynomial.X 1 + MvPolynomial.C (y₀ : ℂ)] (evalZ1 P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [evalZ1, linAlgHom3]
      | add a b ha hb => simp [ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, ha]; congr 1
        fin_cases i <;> simp [evalZ1, linAlgHom3, linSubst3, M_trans, Fin.sum_univ_three]
    rw [htr, ← h1]
    dsimp only [F₂, transReal]
    suffices ∀ P : MvPolynomial (Fin 2) ℝ,
        MvPolynomial.aeval
          ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (x₀ : ℂ),
            MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (y₀ : ℂ)] (P.map (algebraMap ℝ ℂ)) =
        (MvPolynomial.aeval
          ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C x₀,
            MvPolynomial.X (1 : Fin 2) + MvPolynomial.C y₀] P).map (algebraMap ℝ ℂ) from this F₁
    intro P; induction P using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]
      fin_cases i <;> simp
  -- `[0 : 0 : 1]` is the unique projective singular point of `F₂_hom`!
  have hMct_001 : M_ct.mulVec ![0, 0, 1] = ((D₀ : ℂ)⁻¹ * c₀_sc) • p₀ := by
    have hD₀C' : (D₀ : ℂ) ≠ 0 := by exact_mod_cast hD₀
    have h1 : M_trans.mulVec ![0, 0, 1] = ![(x₀ : ℂ), (y₀ : ℂ), 1] := by
      ext i; fin_cases i <;>
        simp [M_trans, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hv : M_ct.mulVec ![0, 0, 1] = (D₀ : ℂ)⁻¹ • (fun i ↦ (v₀ i : ℂ)) := by
      rw [show M_ct = M_chart * M_trans from rfl, ← Matrix.mulVec_mulVec, h1]
      ext i; fin_cases i
      · simp [M_chart, Matrix.mulVec, dotProduct, Fin.sum_univ_three, x₀, div_eq_inv_mul]
      · simp [M_chart, Matrix.mulVec, dotProduct, Fin.sum_univ_three, y₀, div_eq_inv_mul]
      · simp only [M_chart, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, one_mul]
        dsimp only [x₀, y₀]
        push_cast
        field_simp [hD₀C']
        have : (D₀ : ℂ) = (v₀ 2 : ℂ) + (α : ℂ) * (v₀ 0 : ℂ) + (β : ℂ) * (v₀ 1 : ℂ) := by
          dsimp only [D₀]; push_cast; rfl
        rw [this]; ring
    rw [hv, hv₀_eq, smul_smul]
  have hF₂_hom_sing0 : ∀ j : Fin 3, MvPolynomial.eval ![0, 0, 1] (MvPolynomial.pderiv j F₂_hom) = 0 := by
    intro j
    rw [pderiv_linAlgHom3, map_sum, Fin.sum_univ_three]
    have hpd_hom : ∀ k : Fin 3, (MvPolynomial.pderiv k F_hom).IsHomogeneous 3 := fun k e he ↦ by
      rw [MvPolynomial.coeff_pderiv] at he
      have hne : F_hom.coeff (e + Finsupp.single k 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
      have hw := hF_hom_hom hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hw ⊢
      simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw ⊢
      fin_cases k <;> simp at hw ⊢ <;> omega
    simp only [map_mul, MvPolynomial.eval_C, eval_linAlgHom3, hMct_001]
    rw [eval_smul_of_isHomogeneous (hpd_hom 0), eval_smul_of_isHomogeneous (hpd_hom 1),
      eval_smul_of_isHomogeneous (hpd_hom 2), hp₀_sing 0, hp₀_sing 1, hp₀_sing 2]
    simp
  have hF₂_uniq : ∀ q : Fin 3 → ℂ, q ≠ 0 →
      MvPolynomial.eval q (MvPolynomial.pderiv 0 F₂_hom) = 0 →
      MvPolynomial.eval q (MvPolynomial.pderiv 1 F₂_hom) = 0 →
      MvPolynomial.eval q (MvPolynomial.pderiv 2 F₂_hom) = 0 →
      q 0 = 0 ∧ q 1 = 0 := by
    intro q hq0 h0 h1 h2
    -- `M_ct.mulVec q` is a singular point of `F_hom`, hence proportional to `p₀`, hence proportional
    -- to `M_ct.mulVec ![0, 0, 1]`, so `q` is proportional to `![0, 0, 1]`.
    have hMq_ne : M_ct.mulVec q ≠ 0 := by
      intro hz; apply hq0
      have := congr_arg (M_ct⁻¹.mulVec) hz
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_ct_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    have hMq_sing : ∀ j : Fin 3, MvPolynomial.eval (M_ct.mulVec q) (MvPolynomial.pderiv j F_hom) = 0 :=
      pderiv_linAlgHom3_eq_zero_of_unit M_ct hM_ct_unit F_hom q h0 h1 h2
    obtain ⟨c, hc⟩ := huniq (M_ct.mulVec q) hMq_ne hMq_sing
    have hD₀C' : (D₀ : ℂ) ≠ 0 := by exact_mod_cast hD₀
    have hsc_ne : (D₀ : ℂ)⁻¹ * c₀_sc ≠ 0 := mul_ne_zero (inv_ne_zero hD₀C') hc₀_ne
    have hEq : M_ct.mulVec q = M_ct.mulVec ((c / ((D₀ : ℂ)⁻¹ * c₀_sc)) • (![0, 0, 1] : Fin 3 → ℂ)) := by
      rw [Matrix.mulVec_smul, hMct_001, smul_smul, div_mul_cancel₀ _ hsc_ne, hc]
    have hq_eq : q = (c / ((D₀ : ℂ)⁻¹ * c₀_sc)) • (![0, 0, 1] : Fin 3 → ℂ) := by
      have := congr_arg (M_ct⁻¹.mulVec) hEq
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_ct_unit,
        Matrix.one_mulVec, Matrix.one_mulVec] at this
    exact ⟨by simpa using congr_fun hq_eq 0, by simpa using congr_fun hq_eq 1⟩
  -- Deduce `F₂.coeff (0,0) = F₂.coeff (1,0) = F₂.coeff (0,1) = 0`.
  have hF₂_low : F₂.coeff 0 = 0 ∧ F₂.coeff (Finsupp.single 0 1) = 0 ∧
      F₂.coeff (Finsupp.single 1 1) = 0 := by
    have hF₂_hom_hom : F₂_hom.IsHomogeneous 4 := isHomogeneous_linAlgHom3 M_ct hF_hom_hom
    have hF₂_001 : MvPolynomial.eval ![0, 0, 1] F₂_hom = 0 := by
      have heul := congr_arg (MvPolynomial.eval ![0, 0, 1]) (prop_5_1_euler_homogeneous F₂_hom 4 hF₂_hom_hom)
      rw [Fin.sum_univ_three] at heul
      simp only [map_add, map_mul, map_natCast, hF₂_hom_sing0 0, hF₂_hom_sing0 1,
        hF₂_hom_sing0 2, mul_zero, add_zero] at heul
      exact (mul_eq_zero.mp heul.symm).resolve_left (by norm_num)
    have hevZ1 : ∀ P : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.eval ![0, 0] (evalZ1 P) = MvPolynomial.eval ![0, 0, 1] P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [evalZ1]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, ha]
        fin_cases i <;> simp [evalZ1]
    have hpderiv_Z1 : ∀ (i : Fin 2) (P : MvPolynomial (Fin 3) ℂ),
        evalZ1 (MvPolynomial.pderiv i.castSucc P) = MvPolynomial.pderiv i (evalZ1 P) := by
      intro i P
      induction P using MvPolynomial.induction_on with
      | C a => simp [evalZ1]
      | add a b ha hb => simp [ha, hb]
      | mul_X a j ha =>
        fin_cases i <;> fin_cases j <;>
          (simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add,
            MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne, Fin.castSucc_zero,
            Fin.castSucc_one, Fin.reduceEq, not_false_eq_true, ha];
           simp [evalZ1]; try ring)
    have h0 : MvPolynomial.eval ![0, 0] (F₂.map (algebraMap ℝ ℂ)) = 0 := by
      rw [← hF₂_z1, hevZ1, hF₂_001]
    have hx : MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 0 (F₂.map (algebraMap ℝ ℂ))) = 0 := by
      rw [← hF₂_z1, ← hpderiv_Z1 0, hevZ1]; exact hF₂_hom_sing0 0
    have hy : MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 1 (F₂.map (algebraMap ℝ ℂ))) = 0 := by
      rw [← hF₂_z1, ← hpderiv_Z1 1, hevZ1]; exact hF₂_hom_sing0 1
    have hev0_coeff : ∀ P : MvPolynomial (Fin 2) ℂ, MvPolynomial.eval ![0, 0] P = P.coeff 0 := by
      intro P
      rw [P.as_sum, map_sum, Finset.sum_eq_single (0 : Fin 2 →₀ ℕ)]
      · simp
      · intro e _ hne
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        by_cases h0' : e 0 = 0
        · have h1' : e 1 ≠ 0 := fun h1 ↦ hne (by ext i; fin_cases i <;> assumption)
          simp [h0', zero_pow h1']
        · simp [zero_pow h0']
      · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hev0_coeff, MvPolynomial.coeff_map] at h0
    rw [hev0_coeff, MvPolynomial.coeff_pderiv, zero_add, MvPolynomial.coeff_map] at hx
    rw [hev0_coeff, MvPolynomial.coeff_pderiv, zero_add, MvPolynomial.coeff_map] at hy
    refine ⟨Complex.ofReal_injective (by simpa using h0),
      Complex.ofReal_injective (by simpa using hx),
      Complex.ofReal_injective (by simpa using hy)⟩
  -- Step 3: Split on the quadratic Hessian discriminant `b^2 - 4 * a * c` at `(0, 0)`!
  set a : ℝ := F₂.coeff (Finsupp.single 0 2)
  set b : ℝ := F₂.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set c : ℝ := F₂.coeff (Finsupp.single 1 2)
  by_cases hdisc : b ^ 2 - 4 * a * c ≠ 0
  · -- Subcase 2a: Ordinary node! Diagonalize `a X^2 + b X Y + c Y^2` over `ℂ` to `X' Y'`
    -- and apply `one_nodal_quartic_normalized_not_nondicritical`!
    -- Choose a `2 × 2` invertible complex matrix `N` such that
    -- `a (N₀₀ u + N₀₁ v)^2 + b (N₀₀ u + N₀₁ v)(N₁₀ u + N₁₁ v) + c (N₁₀ u + N₁₁ v)^2 = u * v`.
    have hex_N : ∃ N : Matrix (Fin 2) (Fin 2) ℂ, IsUnit N.det ∧
        (a : ℂ) * N 0 0 ^ 2 + (b : ℂ) * N 0 0 * N 1 0 + (c : ℂ) * N 1 0 ^ 2 = 0 ∧
        (a : ℂ) * N 0 1 ^ 2 + (b : ℂ) * N 0 1 * N 1 1 + (c : ℂ) * N 1 1 ^ 2 = 0 ∧
        2 * (a : ℂ) * N 0 0 * N 0 1 + (b : ℂ) * (N 0 0 * N 1 1 + N 0 1 * N 1 0) +
          2 * (c : ℂ) * N 1 0 * N 1 1 = 1 := by
      have hdiscC : ((b : ℂ) ^ 2 - 4 * (a : ℂ) * (c : ℂ)) ≠ 0 := by exact_mod_cast hdisc
      -- Let `s : ℂ` satisfy `s ^ 2 = b ^ 2 - 4 a c` (via `IsAlgClosed.exists_root`).
      have hsq_ex : ∃ s : ℂ, s ^ 2 = (b : ℂ) ^ 2 - 4 * (a : ℂ) * (c : ℂ) := by
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C ((b : ℂ) ^ 2 - 4 * (a : ℂ) * (c : ℂ)))
          (by rw [Polynomial.degree_sub_C (by simp)]; simp)
        exact ⟨s, by simp [Polynomial.IsRoot.def] at hs; linear_combination hs⟩
      obtain ⟨s, hs⟩ := hsq_ex
      have hs0 : s ≠ 0 := fun h0 ↦ hdiscC (by rw [← hs, h0]; simp)
      by_cases ha0 : (a : ℂ) ≠ 0
      · -- Roots of `a t^2 + b t + c = 0` are `t₁ = (-b + s) / (2a)`, `t₂ = (-b - s) / (2a)`.
        -- Set col 0 = `(t₁, 1)`, col 1 = `(t₂ / k, 1 / k)` where `k = 2 a t₁ t₂ + b (t₁ + t₂) + 2 c = -s^2 / (2 a) ≠ 0`!
        let t₁ : ℂ := (-(b : ℂ) + s) / (2 * (a : ℂ))
        let t₂ : ℂ := (-(b : ℂ) - s) / (2 * (a : ℂ))
        let k : ℂ := -s ^ 2 / (a : ℂ)
        have hk0 : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hs0)) ha0
        let N₀ : Matrix (Fin 2) (Fin 2) ℂ := ![![t₁, t₂ / k], ![1, 1 / k]]
        refine ⟨N₀, ?_, ?_, ?_, ?_⟩
        · have hdet : N₀.det = (t₁ - t₂) / k := by
            rw [Matrix.det_fin_two]; simp [N₀]; ring
          have htne : t₁ - t₂ ≠ 0 := by
            dsimp only [t₁, t₂]
            have : (-(b : ℂ) + s) / (2 * (a : ℂ)) - (-(b : ℂ) - s) / (2 * (a : ℂ)) = s / (a : ℂ) := by
              field_simp [ha0]; ring
            rw [this]; exact div_ne_zero hs0 ha0
          rw [hdet]; exact isUnit_iff_ne_zero.mpr (div_ne_zero htne hk0)
        · simp only [N₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          dsimp only [t₁]; field_simp [ha0]; linear_combination hs
        · simp only [N₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          dsimp only [t₂]; field_simp [ha0, hk0]; linear_combination hs
        · simp only [N₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          dsimp only [t₁, t₂, k]; field_simp [ha0, hk0, hs0]; linear_combination -hs
      · push Not at ha0
        -- `a = 0`, so `b ^ 2 ≠ 0`, hence `b ≠ 0`!
        have hb0 : (b : ℂ) ≠ 0 := by
          intro h0; rw [ha0, h0] at hdiscC; simp at hdiscC
        -- `b X Y + c Y^2 = Y (b X + c Y)`: set `N = ![![1 / b, -c / b], ![0, 1]]`!
        let N₀ : Matrix (Fin 2) (Fin 2) ℂ := ![![1 / (b : ℂ), -(c : ℂ) / (b : ℂ)], ![0, 1]]
        refine ⟨N₀, ?_, ?_, ?_, ?_⟩
        · have hdet : N₀.det = 1 / (b : ℂ) := by
            rw [Matrix.det_fin_two]; simp [N₀]
          rw [hdet]; exact isUnit_iff_ne_zero.mpr (one_div_ne_zero hb0)
        · simp [N₀, ha0]
        · simp only [N₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ha0]
          field_simp [hb0]; ring
        · simp only [N₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ha0]
          field_simp [hb0]; ring
    obtain ⟨N, hN_unit, hN0, hN1, hN01⟩ := hex_N
    let M_N : Matrix (Fin 3) (Fin 3) ℂ :=
      ![![N 0 0, N 0 1, 0], ![N 1 0, N 1 1, 0], ![0, 0, 1]]
    have hMN_det : M_N.det = N.det := by rw [Matrix.det_fin_three, Matrix.det_fin_two]; simp [M_N]
    have hMN_unit : IsUnit M_N.det := by rw [hMN_det]; exact hN_unit
    let M_tot : Matrix (Fin 3) (Fin 3) ℂ := M_ct * M_N
    have hMtot_unit : IsUnit M_tot.det := by rw [Matrix.det_mul]; exact hM_ct_unit.mul hMN_unit
    set F_norm := linAlgHom3 M_tot F_hom
    set ω_norm := pullbackForm M_tot ω
    have hF_norm_hom : F_norm.IsHomogeneous 4 := isHomogeneous_linAlgHom3 M_tot hF_hom_hom
    have hF_hom_irr : Irreducible F_hom := by
      -- Already proved inside `chartTransformReal_irreducible_complex`! Use `eM` on `F₂_hom`?
      -- Even simpler: `evalZ1 (linAlgHom3 M_chart F_hom)` is irreducible of degree 4, and
      -- `linAlgHom3 M_chart F_hom` is irreducible!
      obtain ⟨hF1_irr, hF1_deg⟩ := chartTransformReal_irreducible_complex (by omega : 2 ≤ 4) α β
        hF_deg hFC_irr
      -- `F_hom` is irreducible because `F_ℂ = evalZ1 F_hom` is irreducible of degree 4.
      have hF1_eq : (chartTransformReal 4 α β F).map (algebraMap ℝ ℂ) = evalZ1 (linAlgHom3 M_chart F_hom) :=
        chartTransformReal_map_complex 4 α β F (le_of_eq hF_deg)
      -- Direct 15-line irreducibility of `F_hom` from `hFC_irr` & `hFC_deg = 4`:
      refine ⟨fun hu ↦ hFC_irr.not_isUnit (by
          have := hu.map evalZ1; rwa [evalZ1_homogPoly3 (le_of_eq hFC_deg)] at this),
        fun u v huv ↦ ?_⟩
      have hF_hom_ne : F_hom ≠ 0 := fun h0 ↦ hFC_irr.ne_zero (by
        rw [← evalZ1_homogPoly3 (le_of_eq hFC_deg), show homogPoly3 4 F_ℂ = F_hom from rfl, h0, map_zero])
      obtain ⟨ku, hku⟩ := isHomogeneous_of_dvd_homogeneous hF_hom_hom hF_hom_ne ⟨v, huv⟩
      obtain ⟨kv, hkv⟩ := isHomogeneous_of_dvd_homogeneous hF_hom_hom hF_hom_ne
        ⟨u, by rw [mul_comm]; exact huv⟩
      have hev := congr_arg evalZ1 huv
      rw [evalZ1_homogPoly3 (le_of_eq hFC_deg), map_mul] at hev
      have hX2_nd : ¬ (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ F_hom := by
        rintro ⟨Q, hQ⟩
        have hQ_ne : Q ≠ 0 := fun h0 ↦ hF_hom_ne (by rw [hQ, h0, mul_zero])
        obtain ⟨kQ, hkQ⟩ := isHomogeneous_of_dvd_homogeneous hF_hom_hom hF_hom_ne
          ⟨MvPolynomial.X 2, by rw [mul_comm]; exact hQ⟩
        have h1k : 1 + kQ = 4 := by
          obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF_hom_ne
          exact (((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).mul hkQ)
            (by rw [← hQ]; exact MvPolynomial.mem_support_iff.mp he)).symm.trans
            (hF_hom_hom (MvPolynomial.mem_support_iff.mp he))
        have hle3 : F_ℂ.totalDegree ≤ 3 := by
          rw [← evalZ1_homogPoly3 (le_of_eq hFC_deg), show homogPoly3 4 F_ℂ = F_hom from rfl, hQ, map_mul]
          have hX2_1 : evalZ1 (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) = 1 := by simp [evalZ1]
          rw [hX2_1, one_mul, MvPolynomial.totalDegree]
          refine Finset.sup_le fun e he ↦ ?_
          rw [Q.as_sum, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
          obtain ⟨e', he', hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
          rw [evalZ1_monomial_public, MvPolynomial.coeff_monomial] at hcne
          split_ifs at hcne with hEq
          · subst hEq
            have hw := hkQ (MvPolynomial.mem_support_iff.mp he')
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at hw
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
            simp [Finsupp.add_apply, Finsupp.single_apply]; omega
          · exact absurd rfl hcne
        omega
      rcases hFC_irr.isUnit_or_isUnit hev with hu | hv
      · left
        rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, hcu, hc⟩
        have hku0 : ku = 0 := by
          by_contra hkne
          have hu_eq : u = MvPolynomial.C c * (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ ku := by
            have hC_hom : (MvPolynomial.C c * (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ ku).IsHomogeneous ku := by
              simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul
                ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow ku)
            exact sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_evalZ1_eq_zero (hku.sub hC_hom)
              (by rw [map_sub, ← hc, map_mul, map_pow]; simp [evalZ1]))
          exact hX2_nd (by rw [huv, hu_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hkne) _) _)
        subst hku0
        have hu_eq : u = MvPolynomial.C c :=
          sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_evalZ1_eq_zero
            (hku.sub (MvPolynomial.isHomogeneous_C (Fin 3) c))
            (by rw [map_sub, ← hc]; simp [evalZ1]))
        rw [hu_eq]; exact hcu.map MvPolynomial.C
      · right
        rcases mvPoly_isUnit_iff_C.mp hv with ⟨c, hcv, hc⟩
        have hkv0 : kv = 0 := by
          by_contra hkne
          have hv_eq : v = MvPolynomial.C c * (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ kv := by
            have hC_hom : (MvPolynomial.C c * (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ kv).IsHomogeneous kv := by
              simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul
                ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow kv)
            exact sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_evalZ1_eq_zero (hkv.sub hC_hom)
              (by rw [map_sub, ← hc, map_mul, map_pow]; simp [evalZ1]))
          exact hX2_nd (by rw [huv, hv_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ hkne) _) _)
        subst hkv0
        have hv_eq : v = MvPolynomial.C c :=
          sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_evalZ1_eq_zero
            (hkv.sub (MvPolynomial.isHomogeneous_C (Fin 3) c))
            (by rw [map_sub, ← hc]; simp [evalZ1]))
        rw [hv_eq]; exact hcv.map MvPolynomial.C
    have hF_norm_irr : Irreducible F_norm := by
      have hlinv : ∀ P, linAlgHom3 M_tot⁻¹ (linAlgHom3 M_tot P) = P := fun P ↦ by
        have := AlgHom.congr_fun (linAlgHom3_comp M_tot M_tot⁻¹) P
        rw [Matrix.mul_nonsing_inv _ hMtot_unit, linAlgHom3_one] at this
        exact this
      have hrinv : ∀ P, linAlgHom3 M_tot (linAlgHom3 M_tot⁻¹ P) = P := fun P ↦ by
        have := AlgHom.congr_fun (linAlgHom3_comp M_tot⁻¹ M_tot) P
        rw [Matrix.nonsing_inv_mul _ hMtot_unit, linAlgHom3_one] at this
        exact this
      refine ⟨fun hu ↦ hF_hom_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
      · simpa [F_norm, hlinv] using hu.map (linAlgHom3 M_tot⁻¹).toRingHom
      · have hmul : F_hom = linAlgHom3 M_tot⁻¹ a * linAlgHom3 M_tot⁻¹ b := by
          have := congr_arg (linAlgHom3 M_tot⁻¹) hab
          simpa [F_norm, hlinv, map_mul] using this
        rcases hF_hom_irr.isUnit_or_isUnit hmul with ha | hb
        · left; simpa [hrinv] using ha.map (linAlgHom3 M_tot).toRingHom
        · right; simpa [hrinv] using hb.map (linAlgHom3 M_tot).toRingHom
    -- Check `evalZ1 F_norm = X 0 * X 1 + g_norm` with `∀ e ∈ g_norm.support, 3 ≤ e 0 + e 1`.
    let g_norm : MvPolynomial (Fin 2) ℂ := evalZ1 F_norm - MvPolynomial.X 0 * MvPolynomial.X 1
    have hF_norm_z1 : evalZ1 F_norm = MvPolynomial.X 0 * MvPolynomial.X 1 + g_norm := by ring
    have hg_norm : ∀ e ∈ g_norm.support, 3 ≤ e 0 + e 1 := by
      -- Express `evalZ1 F_norm` as `φ_N (F₂.map (algebraMap ℝ ℂ))` where `φ_N` is linear substitution `N`.
      let φN : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
        MvPolynomial.aeval ![MvPolynomial.C (N 0 0) * MvPolynomial.X 0 + MvPolynomial.C (N 0 1) * MvPolynomial.X 1,
          MvPolynomial.C (N 1 0) * MvPolynomial.X 0 + MvPolynomial.C (N 1 1) * MvPolynomial.X 1]
      have hfn_eq : evalZ1 F_norm = φN (F₂.map (algebraMap ℝ ℂ)) := by
        have hcomp : F_norm = linAlgHom3 M_N F₂_hom := by
          dsimp only [F_norm, F₂_hom, M_tot]
          exact (AlgHom.congr_fun (linAlgHom3_comp M_ct M_N) F_hom).symm
        rw [hcomp, ← hF₂_z1]
        exact evalZ1_linAlgHom3_block N F₂_hom
      -- Split `F₂.map (algebraMap ℝ ℂ)` into quadratic part `a X^2 + b X Y + c Y^2` plus `R` (`ord ≥ 3`).
      let Q₂ : MvPolynomial (Fin 2) ℂ :=
        MvPolynomial.C (a : ℂ) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (b : ℂ) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.C (c : ℂ) * MvPolynomial.X 1 ^ 2
      have hφN_Q₂ : φN Q₂ = MvPolynomial.X 0 * MvPolynomial.X 1 := by
        have h1 : φN Q₂ =
            MvPolynomial.C ((a : ℂ) * N 0 0 ^ 2 + (b : ℂ) * N 0 0 * N 1 0 + (c : ℂ) * N 1 0 ^ 2) *
              MvPolynomial.X 0 ^ 2 +
            MvPolynomial.C (2 * (a : ℂ) * N 0 0 * N 0 1 + (b : ℂ) * (N 0 0 * N 1 1 + N 0 1 * N 1 0) +
              2 * (c : ℂ) * N 1 0 * N 1 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
            MvPolynomial.C ((a : ℂ) * N 0 1 ^ 2 + (b : ℂ) * N 0 1 * N 1 1 + (c : ℂ) * N 1 1 ^ 2) *
              MvPolynomial.X 1 ^ 2 := by
          dsimp only [Q₂, φN]
          simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_C,
            MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            MvPolynomial.algebraMap_eq]
          ring
        rw [h1, hN0, hN1, hN01]; simp
      have hR_ord : ∀ e ∈ (F₂.map (algebraMap ℝ ℂ) - Q₂).support, 3 ≤ e 0 + e 1 := by
        intro e he
        by_contra hlt; push Not at hlt
        have hzero : (F₂.map (algebraMap ℝ ℂ) - Q₂).coeff e = 0 := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map]
          have h0 : e 0 ≤ 2 := by omega
          have h1 : e 1 ≤ 2 := by omega
          have he_cases : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) ∨
              (e 0 = 2 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 2) := by omega
          have hQ₂_c : ∀ e' : Fin 2 →₀ ℕ, Q₂.coeff e' =
              (if e' = Finsupp.single 0 2 then (a : ℂ) else 0) +
              (if e' = Finsupp.single 0 1 + Finsupp.single 1 1 then (b : ℂ) else 0) +
              (if e' = Finsupp.single 1 2 then (c : ℂ) else 0) := by
            intro e'
            have hm1 : MvPolynomial.C (a : ℂ) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 =
                MvPolynomial.monomial (Finsupp.single 0 2) (a : ℂ) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_two]; simp
            have hm2 : MvPolynomial.C (b : ℂ) * (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) =
                MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (b : ℂ) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_two]; simp [Finsupp.add_apply, Finsupp.single_apply]
            have hm3 : MvPolynomial.C (c : ℂ) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 2 =
                MvPolynomial.monomial (Finsupp.single 1 2) (c : ℂ) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_two]; simp
            dsimp only [Q₂]; rw [hm1, hm2, hm3, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
              MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
            simp only [eq_comm]
          rw [hQ₂_c]
          rcases he_cases with ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩
          · have heq : e = 0 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [hF₂_low.1, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [hF₂_low.2.1, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [hF₂_low.2.2, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [a, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 0 1 + Finsupp.single 1 1 := by
              ext i; fin_cases i <;> simp [h0', h1', Finsupp.add_apply, Finsupp.single_apply]
            subst heq; simp [b, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [c, Finsupp.ext_iff]
        exact (MvPolynomial.mem_support_iff.mp he) hzero
      -- `g_norm = φN (F₂.map (algebraMap ℝ ℂ) - Q₂)` preserves `ord ≥ 3` because `φN` is linear homogeneous!
      have hg_eq : g_norm = φN (F₂.map (algebraMap ℝ ℂ) - Q₂) := by
        dsimp only [g_norm]; rw [hfn_eq, map_sub, hφN_Q₂]
      intro e he
      rw [hg_eq] at he
      -- Every monomial `e'` with `e' 0 + e' 1 ≥ 3` maps under `φN` to a homogeneous polynomial of degree `e' 0 + e' 1 ≥ 3`.
      by_contra hlt; push Not at hlt
      apply MvPolynomial.mem_support_iff.mp he
      set R := F₂.map (algebraMap ℝ ℂ) - Q₂
      rw [R.as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun e' he' ↦ ?_
      have h3 := hR_ord e' he'
      have hhom : (φN (MvPolynomial.monomial e' (R.coeff e'))).IsHomogeneous (e' 0 + e' 1) := by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow]
        have hlin : ∀ i : Fin 2, (φN (MvPolynomial.X i)).IsHomogeneous 1 := fun i ↦ by
          fin_cases i
          · dsimp only [φN]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]
            have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) (N 0 0)).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2))
            have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) (N 0 1)).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))
            simp only [zero_add] at h1 h2; exact h1.add h2
          · dsimp only [φN]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_one]
            have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) (N 1 0)).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2))
            have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) (N 1 1)).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))
            simp only [zero_add] at h1 h2; exact h1.add h2
        have hC_hom : (φN (MvPolynomial.C (R.coeff e'))).IsHomogeneous 0 := by
          dsimp only [φN]; simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          exact MvPolynomial.isHomogeneous_C (Fin 2) _
        have hprod := hC_hom.mul (((hlin 0).pow (e' 0)).mul ((hlin 1).pow (e' 1)))
        simpa [one_mul, zero_add] using hprod
      by_contra hne
      have hw := hhom hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      omega
    -- Unique singular point of `F_norm` is `[0 : 0 : 1]`!
    have hF_norm_uniq : ∀ q : Fin 3 → ℂ, q ≠ 0 →
        MvPolynomial.eval q (MvPolynomial.pderiv 0 F_norm) = 0 →
        MvPolynomial.eval q (MvPolynomial.pderiv 1 F_norm) = 0 →
        MvPolynomial.eval q (MvPolynomial.pderiv 2 F_norm) = 0 →
        q 0 = 0 ∧ q 1 = 0 := by
      intro q hq0 h0 h1 h2
      have hcomp : F_norm = linAlgHom3 M_N F₂_hom := by
        dsimp only [F_norm, F₂_hom, M_tot]
        exact (AlgHom.congr_fun (linAlgHom3_comp M_ct M_N) F_hom).symm
      have hMNq_ne : M_N.mulVec q ≠ 0 := by
        intro hz; apply hq0
        have := congr_arg (M_N⁻¹.mulVec) hz
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMN_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      have hMNq_sing := pderiv_linAlgHom3_eq_zero_of_unit M_N hMN_unit F₂_hom q
        (by rwa [← hcomp]) (by rwa [← hcomp]) (by rwa [← hcomp])
      obtain ⟨r0, r1⟩ := hF₂_uniq (M_N.mulVec q) hMNq_ne (hMNq_sing 0) (hMNq_sing 1) (hMNq_sing 2)
      -- Since `M_N` is block-diagonal `diag(N, 1)` with `N` invertible, `(M_N.mulVec q) 0 = (M_N.mulVec q) 1 = 0`
      -- implies `q 0 = 0 ∧ q 1 = 0`!
      let q2 : Fin 2 → ℂ := ![q 0, q 1]
      have hNq2 : N.mulVec q2 = 0 := by
        ext i; fin_cases i
        · simpa [M_N, q2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] using r0
        · simpa [M_N, q2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] using r1
      have hq20 : q2 = 0 := by
        have := congr_arg (N⁻¹.mulVec) hNq2
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      exact ⟨congr_fun hq20 0, congr_fun hq20 1⟩
    exact one_nodal_quartic_normalized_not_nondicritical ω_norm
      (pullbackForm_isSaturated hMtot_unit hω_sat) F_norm hF_norm_hom hF_norm_irr
      g_norm hg_norm hF_norm_z1 hF_norm_uniq
      (pullbackForm_isNonDicriticalCurve hMtot_unit hF_nd).2.2.1
      (pullbackForm_isNonDicriticalCurve hMtot_unit hF_nd)
  · -- Subcase 2b: Degenerate singular point (`b^2 - 4 a c = 0`)!
    -- Real linear change of coordinates in `(X, Y)` puts double tangent on `{y = 0}`,
    -- then a conic `G₃` through `(0, 0)` with `(pderiv 0 G₃)(0, 0) = 0` + 3 orbit basepoints
    -- gives `3 + 6 = 9 > 8` via `bezout_weighted_count_with_cusp`!
    push Not at hdisc
    -- Build invertible `2 × 2` real matrix `R` (`det R ≠ 0`) such that
    -- `a (R₀₀ u + R₀₁ v)^2 + b (R₀₀ u + R₀₁ v)(R₁₀ u + R₁₁ v) + c (R₁₀ u + R₁₁ v)^2 = c' * v^2`.
    have hex_R : ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.det ≠ 0 ∧
        a * R 0 0 ^ 2 + b * R 0 0 * R 1 0 + c * R 1 0 ^ 2 = 0 ∧
        2 * a * R 0 0 * R 0 1 + b * (R 0 0 * R 1 1 + R 0 1 * R 1 0) + 2 * c * R 1 0 * R 1 1 = 0 := by
      by_cases ha0 : a = 0
      · have hb0 : b = 0 := by rw [ha0] at hdisc; nlinarith
        refine ⟨1, by simp, by simp [ha0, hb0], by simp [ha0, hb0]⟩
      · -- `a ≠ 0`: set `R = ![![-b / (2 * a), 1], ![1, 0]]`, `det R = -1 ≠ 0`!
        let R₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![-b / (2 * a), 1], ![1, 0]]
        refine ⟨R₀, by rw [Matrix.det_fin_two]; simp [R₀], ?_, ?_⟩
        · simp only [R₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          field_simp [ha0]; linear_combination -hdisc
        · simp only [R₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          field_simp [ha0]; ring
    obtain ⟨R, hR_det, hR20, hR11⟩ := hex_R
    have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR_det
    -- Define the affine diffeomorphism `A(u, v) = (x₀, y₀) + R (u, v)` with inverse `A⁻¹(p) = R⁻¹ (p - (x₀, y₀))`.
    let affFwd : ℝ × ℝ → ℝ × ℝ := fun p ↦ (x₀ + R 0 0 * p.1 + R 0 1 * p.2, y₀ + R 1 0 * p.1 + R 1 1 * p.2)
    let affInv : ℝ × ℝ → ℝ × ℝ := fun p ↦
      (R⁻¹ 0 0 * (p.1 - x₀) + R⁻¹ 0 1 * (p.2 - y₀), R⁻¹ 1 0 * (p.1 - x₀) + R⁻¹ 1 1 * (p.2 - y₀))
    let pullAff : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.aeval
        ![MvPolynomial.C x₀ + MvPolynomial.C (R 0 0) * MvPolynomial.X 0 + MvPolynomial.C (R 0 1) * MvPolynomial.X 1,
          MvPolynomial.C y₀ + MvPolynomial.C (R 1 0) * MvPolynomial.X 0 + MvPolynomial.C (R 1 1) * MvPolynomial.X 1]
    let pushAff : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.aeval
        ![MvPolynomial.C (R⁻¹ 0 0) * (MvPolynomial.X 0 - MvPolynomial.C x₀) +
            MvPolynomial.C (R⁻¹ 0 1) * (MvPolynomial.X 1 - MvPolynomial.C y₀),
          MvPolynomial.C (R⁻¹ 1 0) * (MvPolynomial.X 0 - MvPolynomial.C x₀) +
            MvPolynomial.C (R⁻¹ 1 1) * (MvPolynomial.X 1 - MvPolynomial.C y₀)]
    have haff_lr : ∀ p : ℝ × ℝ, affFwd (affInv p) = p := by
      intro p
      have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
      have h00 := congr_fun (congr_fun hRR 0) 0
      have h01 := congr_fun (congr_fun hRR 0) 1
      have h10 := congr_fun (congr_fun hRR 1) 0
      have h11 := congr_fun (congr_fun hRR 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
      ext <;> dsimp only [affFwd, affInv]
      · linear_combination (p.1 - x₀) * h00 + (p.2 - y₀) * h01
      · linear_combination (p.1 - x₀) * h10 + (p.2 - y₀) * h11
    have haff_rl : ∀ p : ℝ × ℝ, affInv (affFwd p) = p := by
      intro p
      have hRR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
      have h00 := congr_fun (congr_fun hRR 0) 0
      have h01 := congr_fun (congr_fun hRR 0) 1
      have h10 := congr_fun (congr_fun hRR 1) 0
      have h11 := congr_fun (congr_fun hRR 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
      ext <;> dsimp only [affFwd, affInv]
      · linear_combination p.1 * h00 + p.2 * h01
      · linear_combination p.1 * h10 + p.2 * h11
    have hpull_eval : ∀ (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ),
        MvPolynomial.eval ![p.1, p.2] (pullAff P) = MvPolynomial.eval ![(affFwd p).1, (affFwd p).2] P := by
      intro P p
      induction P using MvPolynomial.induction_on with
      | C r => simp [pullAff]
      | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X p₁ i h₁ => rw [map_mul, map_mul, h₁]; fin_cases i <;> simp [pullAff, affFwd]
    have hpush_eval : ∀ (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ),
        MvPolynomial.eval ![p.1, p.2] (pushAff P) = MvPolynomial.eval ![(affInv p).1, (affInv p).2] P := by
      intro P p
      induction P using MvPolynomial.induction_on with
      | C r => simp [pushAff]
      | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X p₁ i h₁ => rw [map_mul, map_mul, h₁]; fin_cases i <;> simp [pushAff, affInv]
    set F₃ := pullAff F₁
    -- `F₃` is `F₂` composed with linear map `R`, so `F₃.coeff (0,0) = (1,0) = (0,1) = (2,0) = (1,1) = 0`!
    let linR : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.aeval
        ![MvPolynomial.C (R 0 0) * MvPolynomial.X 0 + MvPolynomial.C (R 0 1) * MvPolynomial.X 1,
          MvPolynomial.C (R 1 0) * MvPolynomial.X 0 + MvPolynomial.C (R 1 1) * MvPolynomial.X 1]
    have hF₃_eq : F₃ = linR F₂ := by
      have hcomp : linR.comp transReal = pullAff := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
          (simp [linR, transReal, pullAff]; ring)
      exact (AlgHom.congr_fun hcomp F₁).symm
    have hF₃_coeffs : F₃.coeff 0 = 0 ∧ F₃.coeff (Finsupp.single 0 1) = 0 ∧
        F₃.coeff (Finsupp.single 1 1) = 0 ∧ F₃.coeff (Finsupp.single 0 2) = 0 ∧
        F₃.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      let Q₂r : MvPolynomial (Fin 2) ℝ :=
        MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C b * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.C c * MvPolynomial.X 1 ^ 2
      have hlinR_Q₂r : linR Q₂r =
          MvPolynomial.C (a * R 0 1 ^ 2 + b * R 0 1 * R 1 1 + c * R 1 1 ^ 2) * MvPolynomial.X 1 ^ 2 := by
        have h1 : linR Q₂r =
            MvPolynomial.C (a * R 0 0 ^ 2 + b * R 0 0 * R 1 0 + c * R 1 0 ^ 2) * MvPolynomial.X 0 ^ 2 +
            MvPolynomial.C (2 * a * R 0 0 * R 0 1 + b * (R 0 0 * R 1 1 + R 0 1 * R 1 0) +
              2 * c * R 1 0 * R 1 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
            MvPolynomial.C (a * R 0 1 ^ 2 + b * R 0 1 * R 1 1 + c * R 1 1 ^ 2) * MvPolynomial.X 1 ^ 2 := by
          dsimp only [Q₂r, linR]
          simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_C,
            MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            MvPolynomial.algebraMap_eq]
          ring
        rw [h1, hR20, hR11]; simp
      have hrem_ord : ∀ e ∈ (linR (F₂ - Q₂r)).support, 3 ≤ e 0 + e 1 := by
        have hR_ord : ∀ e ∈ (F₂ - Q₂r).support, 3 ≤ e 0 + e 1 := by
          intro e he; by_contra hlt; push Not at hlt
          apply MvPolynomial.mem_support_iff.mp he
          rw [MvPolynomial.coeff_sub]
          have hQ₂_c : Q₂r.coeff e =
              (if e = Finsupp.single 0 2 then a else 0) +
              (if e = Finsupp.single 0 1 + Finsupp.single 1 1 then b else 0) +
              (if e = Finsupp.single 1 2 then c else 0) := by
            have hm1 : MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 =
                MvPolynomial.monomial (Finsupp.single 0 2) a := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_two]; simp
            have hm2 : MvPolynomial.C b * (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
                MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) b := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_two]; simp [Finsupp.add_apply, Finsupp.single_apply]
            have hm3 : MvPolynomial.C c * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ 2 =
                MvPolynomial.monomial (Finsupp.single 1 2) c := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_two]; simp
            dsimp only [Q₂r]; rw [hm1, hm2, hm3, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
              MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
            simp only [eq_comm]
          rw [hQ₂_c]
          have he_cases : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) ∨
              (e 0 = 2 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 2) := by omega
          rcases he_cases with ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩
          · have heq : e = 0 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [hF₂_low.1, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [hF₂_low.2.1, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [hF₂_low.2.2, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 0 2 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [a, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 0 1 + Finsupp.single 1 1 := by
              ext i; fin_cases i <;> simp [h0', h1', Finsupp.add_apply, Finsupp.single_apply]
            subst heq; simp [b, Finsupp.ext_iff]
          · have heq : e = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [h0', h1']
            subst heq; simp [c, Finsupp.ext_iff]
        intro e he; by_contra hlt; push Not at hlt
        apply MvPolynomial.mem_support_iff.mp he
        set Rem := F₂ - Q₂r
        rw [Rem.as_sum, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun e' he' ↦ ?_
        have h3 := hR_ord e' he'
        have hhom : (linR (MvPolynomial.monomial e' (Rem.coeff e'))).IsHomogeneous (e' 0 + e' 1) := by
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two, map_mul, map_pow, map_pow]
          have hlin : ∀ i : Fin 2, (linR (MvPolynomial.X i)).IsHomogeneous 1 := fun i ↦ by
            fin_cases i
            · dsimp only [linR]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]
              have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) (R 0 0)).mul (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2))
              have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) (R 0 1)).mul (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))
              simp only [zero_add] at h1 h2; exact h1.add h2
            · dsimp only [linR]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_one]
              have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) (R 1 0)).mul (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2))
              have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) (R 1 1)).mul (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))
              simp only [zero_add] at h1 h2; exact h1.add h2
          have hC_hom : (linR (MvPolynomial.C (Rem.coeff e'))).IsHomogeneous 0 := by
            dsimp only [linR]; simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            exact MvPolynomial.isHomogeneous_C (Fin 2) _
          simpa [one_mul, zero_add] using hC_hom.mul (((hlin 0).pow (e' 0)).mul ((hlin 1).pow (e' 1)))
        by_contra hne
        have hw := hhom hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hw
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw; omega
      have hF₃_split : F₃ = linR Q₂r + linR (F₂ - Q₂r) := by
        rw [hF₃_eq, ← map_add, add_sub_cancel]
      have hQ_c : ∀ e : Fin 2 →₀ ℕ, e ≠ Finsupp.single 1 2 → (linR Q₂r).coeff e = 0 := by
        intro e hne
        rw [hlinR_Q₂r]
        have hm : MvPolynomial.C (a * R 0 1 ^ 2 + b * R 0 1 * R 1 1 + c * R 1 1 ^ 2) *
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ 2 =
            MvPolynomial.monomial (Finsupp.single 1 2)
              (a * R 0 1 ^ 2 + b * R 0 1 * R 1 1 + c * R 1 1 ^ 2) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]; simp
        rw [hm, MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
      have hRem_c : ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 < 3 → (linR (F₂ - Q₂r)).coeff e = 0 := by
        intro e hlt; by_contra hne
        exact absurd (hrem_ord e (MvPolynomial.mem_support_iff.mpr hne)) (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hF₃_split, MvPolynomial.coeff_add, hQ_c _ (by intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this),
          hRem_c _ (by simp), add_zero]
      · rw [hF₃_split, MvPolynomial.coeff_add, hQ_c _ (by intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this),
          hRem_c _ (by simp), add_zero]
      · rw [hF₃_split, MvPolynomial.coeff_add, hQ_c _ (by intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this),
          hRem_c _ (by simp), add_zero]
      · rw [hF₃_split, MvPolynomial.coeff_add, hQ_c _ (by intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this),
          hRem_c _ (by simp), add_zero]
      · rw [hF₃_split, MvPolynomial.coeff_add, hQ_c _ (by intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this),
          hRem_c _ (by simp), add_zero]
    -- Construct a nonzero real conic `G₃` (`totalDegree ≤ 2`, 6 coefficients) satisfying 5 constraints:
    -- `G₃.coeff 0 = 0`, `G₃.coeff (1, 0) = 0`, and `G₃(affInv (Φ (γ i 0))) = 0` (`i = 0, 1, 2`).
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
      (p.1 / (1 + α * p.1 + β * p.2), p.2 / (1 + α * p.1 + β * p.2))
    let L : Fin 5 → MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := fun j ↦
      match j with
      | ⟨0, _⟩ => MvPolynomial.lcoeff ℝ (0 : Fin 2 →₀ ℕ)
      | ⟨1, _⟩ => MvPolynomial.lcoeff ℝ (Finsupp.single (0 : Fin 2) 1)
      | ⟨2, _⟩ => (MvPolynomial.aeval ![(affInv (Φ (γ 0 0))).1, (affInv (Φ (γ 0 0))).2]).toLinearMap
      | ⟨3, _⟩ => (MvPolynomial.aeval ![(affInv (Φ (γ 1 0))).1, (affInv (Φ (γ 1 0))).2]).toLinearMap
      | ⟨4, _⟩ => (MvPolynomial.aeval ![(affInv (Φ (γ 2 0))).1, (affInv (Φ (γ 2 0))).2]).toLinearMap
    obtain ⟨G₃, hG₃_ne, hG₃_deg, hG₃_L⟩ :=
      exists_nonzero_real_poly_of_constraints (k := 2) (n := 5) (by decide) L
    have hG₃_00 : G₃.coeff 0 = 0 := by simpa [L] using hG₃_L ⟨0, by omega⟩
    have hG₃_10 : G₃.coeff (Finsupp.single 0 1) = 0 := by simpa [L] using hG₃_L ⟨1, by omega⟩
    set G₁ := pushAff G₃
    have hpull_push : ∀ P : MvPolynomial (Fin 2) ℝ, pullAff (pushAff P) = P := by
      intro P
      have hcomp : pullAff.comp pushAff = AlgHom.id ℝ _ := by
        apply MvPolynomial.algHom_ext; intro i
        have hRR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
        have h00 := congr_fun (congr_fun hRR 0) 0
        have h01 := congr_fun (congr_fun hRR 0) 1
        have h10 := congr_fun (congr_fun hRR 1) 0
        have h11 := congr_fun (congr_fun hRR 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
        match i with
        | 0 =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, pushAff, pullAff, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_mul, map_sub,
            MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          have h1 : (MvPolynomial.C (R⁻¹ 0 0 * R 0 0 + R⁻¹ 0 1 * R 1 0) : MvPolynomial (Fin 2) ℝ) = 1 := by rw [h00]; simp
          have h2 : (MvPolynomial.C (R⁻¹ 0 0 * R 0 1 + R⁻¹ 0 1 * R 1 1) : MvPolynomial (Fin 2) ℝ) = 0 := by rw [h01]; simp
          simp only [map_add, map_mul] at h1 h2
          linear_combination MvPolynomial.X 0 * h1 + MvPolynomial.X 1 * h2
        | 1 =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, pushAff, pullAff, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_mul, map_sub,
            MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          have h1 : (MvPolynomial.C (R⁻¹ 1 0 * R 0 0 + R⁻¹ 1 1 * R 1 0) : MvPolynomial (Fin 2) ℝ) = 0 := by rw [h10]; simp
          have h2 : (MvPolynomial.C (R⁻¹ 1 0 * R 0 1 + R⁻¹ 1 1 * R 1 1) : MvPolynomial (Fin 2) ℝ) = 1 := by rw [h11]; simp
          simp only [map_add, map_mul] at h1 h2
          linear_combination MvPolynomial.X 0 * h1 + MvPolynomial.X 1 * h2
      exact AlgHom.congr_fun hcomp P
    have hpush_pull : ∀ P : MvPolynomial (Fin 2) ℝ, pushAff (pullAff P) = P := by
      intro P
      have hcomp : pushAff.comp pullAff = AlgHom.id ℝ _ := by
        apply MvPolynomial.algHom_ext; intro i
        have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
        have h00 := congr_fun (congr_fun hRR 0) 0
        have h01 := congr_fun (congr_fun hRR 0) 1
        have h10 := congr_fun (congr_fun hRR 1) 0
        have h11 := congr_fun (congr_fun hRR 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
        match i with
        | 0 =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, pushAff, pullAff, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_mul, map_sub,
            MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          have h1 : (MvPolynomial.C (R 0 0 * R⁻¹ 0 0 + R 0 1 * R⁻¹ 1 0) : MvPolynomial (Fin 2) ℝ) = 1 := by rw [h00]; simp
          have h2 : (MvPolynomial.C (R 0 0 * R⁻¹ 0 1 + R 0 1 * R⁻¹ 1 1) : MvPolynomial (Fin 2) ℝ) = 0 := by rw [h01]; simp
          simp only [map_add, map_mul] at h1 h2
          linear_combination (MvPolynomial.X 0 - MvPolynomial.C x₀) * h1 +
            (MvPolynomial.X 1 - MvPolynomial.C y₀) * h2
        | 1 =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, pushAff, pullAff, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_mul, map_sub,
            MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          have h1 : (MvPolynomial.C (R 1 0 * R⁻¹ 0 0 + R 1 1 * R⁻¹ 1 0) : MvPolynomial (Fin 2) ℝ) = 0 := by rw [h10]; simp
          have h2 : (MvPolynomial.C (R 1 0 * R⁻¹ 0 1 + R 1 1 * R⁻¹ 1 1) : MvPolynomial (Fin 2) ℝ) = 1 := by rw [h11]; simp
          simp only [map_add, map_mul] at h1 h2
          linear_combination (MvPolynomial.X 0 - MvPolynomial.C x₀) * h1 +
            (MvPolynomial.X 1 - MvPolynomial.C y₀) * h2
      exact AlgHom.congr_fun hcomp P
    have hdeg_push : ∀ P : MvPolynomial (Fin 2) ℝ, (pushAff P).totalDegree ≤ P.totalDegree := by
      intro P
      conv_lhs => rw [P.as_sum, map_sum]
      refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he ↦ ?_)
      have hle := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
      have hL1 : ∀ i : Fin 2, (pushAff (MvPolynomial.X i)).totalDegree ≤ 1 := fun i ↦ by
        fin_cases i <;>
          (dsimp only [pushAff]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one];
           refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
           refine (MvPolynomial.totalDegree_mul _ _).trans ?_ <;>
           simp only [MvPolynomial.totalDegree_C, zero_add] <;>
           exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp)))
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, map_mul, map_pow, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have h1 : (MvPolynomial.C (P.coeff e) *
          (pushAff (MvPolynomial.X 0) ^ e 0 * pushAff (MvPolynomial.X 1) ^ e 1)).totalDegree ≤
          0 + (e 0 * 1 + e 1 * 1) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (by simp) ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
        · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hL1 0))
        · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hL1 1))
      exact h1.trans (by simp only [zero_add, mul_one]; exact hle)
    have hdeg_pull : ∀ P : MvPolynomial (Fin 2) ℝ, (pullAff P).totalDegree ≤ P.totalDegree := by
      intro P
      conv_lhs => rw [P.as_sum, map_sum]
      refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he ↦ ?_)
      have hle := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
      have hL1 : ∀ i : Fin 2, (pullAff (MvPolynomial.X i)).totalDegree ≤ 1 := fun i ↦ by
        fin_cases i <;>
          (dsimp only [pullAff]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one];
           refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
           · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
             exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
           · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp))
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, map_mul, map_pow, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have h1 : (MvPolynomial.C (P.coeff e) *
          (pullAff (MvPolynomial.X 0) ^ e 0 * pullAff (MvPolynomial.X 1) ^ e 1)).totalDegree ≤
          0 + (e 0 * 1 + e 1 * 1) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (by simp) ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
        · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hL1 0))
        · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hL1 1))
      exact h1.trans (by simp only [zero_add, mul_one]; exact hle)
    have hG₁_ne : G₁ ≠ 0 := fun h0 ↦ hG₃_ne (by rw [← hpull_push G₃, show pushAff G₃ = G₁ from rfl, h0, map_zero])
    have hG₁_deg : G₁.totalDegree ≤ 2 := (hdeg_push G₃).trans hG₃_deg
    have hG₁_base : ∀ i : Fin 3,
        let D := 1 + α * (γ i 0).1 + β * (γ i 0).2
        MvPolynomial.eval ![(γ i 0).1 / D, (γ i 0).2 / D] G₁ = 0 := by
      intro i D
      dsimp only [G₁]; rw [hpush_eval G₃ ((γ i 0).1 / D, (γ i 0).2 / D)]
      fin_cases i
      · simpa [L, Φ, D] using hG₃_L ⟨2, by omega⟩
      · simpa [L, Φ, D] using hG₃_L ⟨3, by omega⟩
      · simpa [L, Φ, D] using hG₃_L ⟨4, by omega⟩
    obtain ⟨S_orb, T_orb, hTS_orb, hS_rng, hS_ev, hT_J, hcard_orb⟩ :=
      orbit_weighted_zeros_in_chart X hF_irr hF_deg hF_inv T γ hper hon hdisj α β hD_pos
        G₁ hG₁_ne hG₁_deg hG₁_base
    -- `F₃` is irreducible over `ℝ` of degree `4`!
    obtain ⟨hF₁C_irr, hF₁C_deg⟩ := chartTransformReal_irreducible_complex (by omega : 2 ≤ 4) α β
      hF_deg hFC_irr
    have hF₁_irr : Irreducible F₁ := by
      refine ⟨fun hu ↦ hF₁C_irr.not_isUnit (hu.map (MvPolynomial.map (algebraMap ℝ ℂ))),
        fun u v huv ↦ ?_⟩
      have hm := congr_arg (MvPolynomial.map (algebraMap ℝ ℂ)) huv
      rw [map_mul] at hm
      rcases hF₁C_irr.isUnit_or_isUnit hm with hu | hv
      · left
        rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, hcu, hc⟩
        have hu_deg : u.totalDegree = 0 := by
          rw [← totalDegree_map_complex, ← hc,
            MvPolynomial.totalDegree_C]
        have huc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg
        have hr0 : u.coeff 0 ≠ 0 := fun h0 ↦ hF₁C_irr.ne_zero (by rw [hm, huc, h0, map_zero, map_zero, zero_mul])
        rw [huc]; exact (IsUnit.mk0 _ hr0).map MvPolynomial.C
      · right
        rcases mvPoly_isUnit_iff_C.mp hv with ⟨c, hcv, hc⟩
        have hv_deg : v.totalDegree = 0 := by
          rw [← totalDegree_map_complex, ← hc,
            MvPolynomial.totalDegree_C]
        have hvc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hv_deg
        have hr0 : v.coeff 0 ≠ 0 := fun h0 ↦ hF₁C_irr.ne_zero (by rw [hm, hvc, h0, map_zero, map_zero, mul_zero])
        rw [hvc]; exact (IsUnit.mk0 _ hr0).map MvPolynomial.C
    have hF₁_deg : F₁.totalDegree = 4 := by
      rwa [← totalDegree_map_complex]
    have hF₃_irr : Irreducible F₃ := by
      refine ⟨fun hu ↦ hF₁_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
      · simpa [F₃, hpush_pull] using hu.map pushAff.toRingHom
      · have hmul : F₁ = pushAff a * pushAff b := by
          have := congr_arg pushAff hab
          simpa [F₃, hpush_pull, map_mul] using this
        rcases hF₁_irr.isUnit_or_isUnit hmul with ha | hb
        · left; simpa [hpull_push] using ha.map pullAff.toRingHom
        · right; simpa [hpull_push] using hb.map pullAff.toRingHom
    have hF₃_deg : F₃.totalDegree = 4 := by
      have h1 : F₃.totalDegree ≤ 4 := (hdeg_pull F₁).trans (le_of_eq hF₁_deg)
      have h2 : 4 ≤ F₃.totalDegree := by
        rw [← hF₁_deg, ← hpush_pull F₁]; exact hdeg_push F₃
      omega
    -- Check `(0, 0) ∉ S_orb.image affInv` (since `affFwd (0, 0) = (x₀, y₀)` is singular on `F₁`!).
    have h00_not : ((0 : ℝ), (0 : ℝ)) ∉ S_orb.image affInv := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hEq⟩
      obtain ⟨i, t, rfl⟩ := hS_rng q hq
      have hq_eq : Φ (γ i t) = (x₀, y₀) := by
        have := congr_arg affFwd hEq
        rw [haff_lr] at this
        exact Prod.ext (by simpa [affFwd] using congr_arg Prod.fst this)
          (by simpa [affFwd] using congr_arg Prod.snd this)
      -- `(x₀, y₀)` is singular on `F₁`, so `γ i t` is singular on `F`, contradicting `periodicOrbit_avoids_singular_point`!
      have hF₁_sing : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F₁) = 0 ∧
          MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F₁) = 0 := by
        have hpd_tr : ∀ j : Fin 2, MvPolynomial.pderiv j F₂ = transReal (MvPolynomial.pderiv j F₁) := by
          intro j
          suffices ∀ P : MvPolynomial (Fin 2) ℝ,
              MvPolynomial.pderiv j (transReal P) = transReal (MvPolynomial.pderiv j P) from this F₁
          intro P; induction P using MvPolynomial.induction_on with
          | C r => simp [transReal]
          | add a b ha hb => simp [ha, hb]
          | mul_X a k ha =>
            fin_cases j <;> fin_cases k <;>
              (simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add,
                MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne, Fin.reduceEq,
                not_false_eq_true, ha];
               simp [transReal]; try ring)
        have hev0 : ∀ P : MvPolynomial (Fin 2) ℝ, MvPolynomial.eval ![0, 0] (transReal P) =
            MvPolynomial.eval ![x₀, y₀] P := by
          intro P
          induction P using MvPolynomial.induction_on with
          | C r => simp [transReal]
          | add a b ha hb => simp [ha, hb]
          | mul_X a k ha => rw [map_mul, map_mul, ha]; fin_cases k <;> simp [transReal]
        have hev0_c : ∀ P : MvPolynomial (Fin 2) ℝ, MvPolynomial.eval ![0, 0] P = P.coeff 0 := by
          intro P
          rw [P.as_sum, map_sum, Finset.sum_eq_single (0 : Fin 2 →₀ ℕ)]
          · simp
          · intro e _ hne
            rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_two]
            by_cases h0' : e 0 = 0
            · simp [h0', zero_pow (show e 1 ≠ 0 from fun h1 ↦ hne (by ext k; fin_cases k <;> assumption))]
            · simp [zero_pow h0']
          · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
        constructor
        · rw [← hev0, ← hpd_tr 0, hev0_c, MvPolynomial.coeff_pderiv, zero_add]; simp [hF₂_low.2.1]
        · rw [← hev0, ← hpd_tr 1, hev0_c, MvPolynomial.coeff_pderiv, zero_add]; simp [hF₂_low.2.2]
      have hq1 : (Φ (γ i t)).1 = x₀ := congr_arg Prod.fst hq_eq
      have hq2 : (Φ (γ i t)).2 = y₀ := congr_arg Prod.snd hq_eq
      rw [← hq1, ← hq2] at hF₁_sing
      dsimp only [Φ, F₁] at hF₁_sing
      have hD_ne : 1 + α * (γ i t).1 + β * (γ i t).2 ≠ 0 := (hD_pos i t).ne'
      have hFx0 : MvPolynomial.eval ![(γ i t).1, (γ i t).2] (MvPolynomial.pderiv 0 F) = 0 := by
        set H : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - MvPolynomial.C (γ i t).2
        have hH_deg : H.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        have hiff := jacobian_chartTransformReal_iff 4 1 α β (le_of_eq hF_deg) hH_deg
          (γ i t).1 (γ i t).2 hD_ne (hon i t) (by simp [H])
        have hL := hiff.mpr (by simp [map_sub, map_mul, hF₁_sing.1, hF₁_sing.2])
        have hH0' : MvPolynomial.pderiv 0 H = 0 := by
          simp [H, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        have hH1' : MvPolynomial.pderiv 1 H = 1 := by simp [H]
        simpa [hH0', hH1'] using hL
      have hFy0 : MvPolynomial.eval ![(γ i t).1, (γ i t).2] (MvPolynomial.pderiv 1 F) = 0 := by
        set H : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.C (γ i t).1
        have hH_deg : H.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        have hiff := jacobian_chartTransformReal_iff 4 1 α β (le_of_eq hF_deg) hH_deg
          (γ i t).1 (γ i t).2 hD_ne (hon i t) (by simp [H])
        have hL := hiff.mpr (by simp [map_sub, map_mul, hF₁_sing.1, hF₁_sing.2])
        have hH0' : MvPolynomial.pderiv 0 H = 1 := by simp [H]
        have hH1' : MvPolynomial.pderiv 1 H = 0 := by
          simp [H, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        simpa [hH0', hH1'] using hL
      exact (periodicOrbit_avoids_singular_point X (hper i) hF_irr (by omega) (hon i) hF_inv t).elim
        (· hFx0) (· hFy0)
    -- Chain rule for `J(F₃, G₃)(affInv q) = R.det * J(F₁, G₁)(q)`!
    have hJ_aff : ∀ q : ℝ × ℝ,
        MvPolynomial.eval ![q.1, q.2]
          (MvPolynomial.pderiv 0 F₁ * MvPolynomial.pderiv 1 G₁ -
           MvPolynomial.pderiv 1 F₁ * MvPolynomial.pderiv 0 G₁) = 0 →
        MvPolynomial.eval ![(affInv q).1, (affInv q).2]
          (MvPolynomial.pderiv 0 F₃ * MvPolynomial.pderiv 1 G₃ -
           MvPolynomial.pderiv 1 F₃ * MvPolynomial.pderiv 0 G₃) = 0 := by
      have hpd_pull : ∀ P : MvPolynomial (Fin 2) ℝ,
          MvPolynomial.pderiv 0 (pullAff P) =
            MvPolynomial.C (R 0 0) * pullAff (MvPolynomial.pderiv 0 P) +
            MvPolynomial.C (R 1 0) * pullAff (MvPolynomial.pderiv 1 P) ∧
          MvPolynomial.pderiv 1 (pullAff P) =
            MvPolynomial.C (R 0 1) * pullAff (MvPolynomial.pderiv 0 P) +
            MvPolynomial.C (R 1 1) * pullAff (MvPolynomial.pderiv 1 P) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C r => simp [pullAff]
        | add a b ha hb => simp only [map_add, ha.1, ha.2, hb.1, hb.2]; constructor <;> ring
        | mul_X a i ha =>
          have hφ0 : pullAff (MvPolynomial.X 0) =
              MvPolynomial.C x₀ + MvPolynomial.C (R 0 0) * MvPolynomial.X 0 +
              MvPolynomial.C (R 0 1) * MvPolynomial.X 1 := by simp [pullAff]
          have hφ1 : pullAff (MvPolynomial.X 1) =
              MvPolynomial.C y₀ + MvPolynomial.C (R 1 0) * MvPolynomial.X 0 +
              MvPolynomial.C (R 1 1) * MvPolynomial.X 1 := by simp [pullAff]
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          match i with
          | 0 =>
            rw [map_mul]
            constructor <;>
              (simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_one, map_zero,
                MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
                MvPolynomial.pderiv_X_of_ne h01, MvPolynomial.pderiv_X_of_ne h10,
                hφ0, ha.1, ha.2, mul_one, mul_zero, add_zero, zero_add]; ring)
          | 1 =>
            rw [map_mul]
            constructor <;>
              (simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_one, map_zero,
                MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
                MvPolynomial.pderiv_X_of_ne h01, MvPolynomial.pderiv_X_of_ne h10,
                hφ1, ha.1, ha.2, mul_one, mul_zero, add_zero, zero_add]; ring)
      intro q hJ
      have hG₃_eq : G₃ = pullAff G₁ := (hpull_push G₃).symm
      obtain ⟨hF0, hF1⟩ := hpd_pull F₁
      obtain ⟨hG0, hG1⟩ := hpd_pull G₁
      rw [show F₃ = pullAff F₁ from rfl, hG₃_eq, hF0, hF1, hG0, hG1]
      simp only [map_sub, map_mul, map_add, MvPolynomial.eval_C, hpull_eval, haff_lr]
      simp only [map_sub, map_mul] at hJ
      linear_combination (R 0 0 * R 1 1 - R 0 1 * R 1 0) * hJ
    -- Apply `bezout_weighted_count_with_cusp` to `(F₃, G₃)` with `S = insert (0,0) (S_orb.image affInv)`
    -- and `T = insert (0,0) (T_orb.image affInv)`!
    have hG₃_deg1 : 1 ≤ G₃.totalDegree := by
      by_contra h0
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show G₃.totalDegree = 0 by omega)
      exact hG₃_ne (by rw [hc, hG₃_00, map_zero])
    have hndvd₃ : ¬ (F₃ ∣ G₃) := by
      rintro ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hG₃_ne (by rw [hQ, h0, mul_zero])
      have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hF₃_irr.ne_zero hQ_ne
      rw [← hQ, hF₃_deg] at hdeg; omega
    have haffInv_inj : Function.Injective affInv := fun a b h ↦ by
      have := congr_arg affFwd h; rwa [haff_lr, haff_lr] at this
    set S₃ : Finset (ℝ × ℝ) := insert (0, 0) (S_orb.image affInv)
    set T₃ : Finset (ℝ × ℝ) := insert (0, 0) (T_orb.image affInv)
    have hev00 : ∀ P : MvPolynomial (Fin 2) ℝ, MvPolynomial.eval ![(0 : ℝ), 0] P = P.coeff 0 := by
      intro P
      rw [P.as_sum, map_sum, Finset.sum_eq_single (0 : Fin 2 →₀ ℕ)]
      · simp
      · intro e _ hne
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        by_cases h0' : e 0 = 0
        · simp [h0', zero_pow (show e 1 ≠ 0 from fun h1 ↦ hne (by ext k; fin_cases k <;> assumption))]
        · simp [zero_pow h0']
      · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
    have hbez := bezout_weighted_count_with_cusp hF₃_irr hG₃_ne hndvd₃ (by omega) hG₃_deg1
      S₃ T₃ (Finset.insert_subset_insert _ (Finset.image_subset_image hTS_orb))
      (Finset.mem_insert_self _ _)
      (fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨by rw [hev00, hF₃_coeffs.1], by rw [hev00, hG₃_00]⟩
        · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          have hev := hS_ev q hq
          refine ⟨?_, ?_⟩
          · rw [show F₃ = pullAff F₁ from rfl, hpull_eval, haff_lr]; exact hev.1
          · rw [← hpull_push G₃, show pushAff G₃ = G₁ from rfl, hpull_eval, haff_lr]; exact hev.2)
      (fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · change MvPolynomial.eval ![(0 : ℝ), 0] _ = 0
          rw [map_sub, map_mul, map_mul, hev00, hev00, hev00, hev00]
          simp only [MvPolynomial.coeff_pderiv, zero_add, hF₃_coeffs.2.1, hF₃_coeffs.2.2.1]
          ring
        · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          exact hJ_aff q (hT_J q hq))
      hF₃_coeffs.1 hF₃_coeffs.2.1 hF₃_coeffs.2.2.1 hF₃_coeffs.2.2.2.1 hF₃_coeffs.2.2.2.2
      hG₃_00 hG₃_10
    have hSc : S₃.card = S_orb.card + 1 := by
      dsimp only [S₃]
      rw [Finset.card_insert_of_notMem h00_not, Finset.card_image_of_injective _ haffInv_inj]
    have hTc : T₃.card = T_orb.card + 1 := by
      have h00T : ((0 : ℝ), (0 : ℝ)) ∉ T_orb.image affInv := fun h ↦
        h00_not (Finset.image_subset_image hTS_orb h)
      dsimp only [T₃]
      rw [Finset.card_insert_of_notMem h00T, Finset.card_image_of_injective _ haffInv_inj]
    rw [hSc, hTc, hF₃_deg] at hbez
    omega

/-- **Singular Real Quartic Bound (`≤ 2 = rNonZeroBound 3`)**: any singular irreducible real
quartic non-dicritically invariant under a saturated degree-3 foliation `ω` carries at most `2`
disjoint periodic orbits of `X`. -/
theorem singular_quartic_orbit_bound (X : PlanarPolyVF)
    (ω : HomogOneForm 3) (hω_sat : ω.IsSaturated)
    {F : MvPolynomial (Fin 2) ℝ} (hF_irr : Irreducible F) (hF_deg : F.totalDegree = 4)
    (hF_inv : F ∣ X.P * MvPolynomial.pderiv 0 F + X.Q * MvPolynomial.pderiv 1 F)
    (hF_nd : ω.IsNonDicriticalCurve (homogPoly3 4 (F.map (algebraMap ℝ ℂ))))
    (p₀ : Fin 3 → ℂ) (hp₀_ne : p₀ ≠ 0)
    (hp₀_sing : ∀ j : Fin 3, MvPolynomial.eval p₀
      (MvPolynomial.pderiv j (homogPoly3 4 (F.map (algebraMap ℝ ℂ)))) = 0)
    {N : ℕ} (T : Fin N → ℝ) (γ : Fin N → ℝ → ℝ × ℝ)
    (hper : ∀ i, X.IsPeriodicOrbit (T i) (γ i))
    (hon : ∀ i t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] F = 0)
    (hdisj : ∀ i j, i ≠ j → Set.range (γ i) ≠ Set.range (γ j)) :
    N ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ N := by omega
  let T3 : Fin 3 → ℝ := fun i ↦ T ⟨i.1, by omega⟩
  let γ3 : Fin 3 → ℝ → ℝ × ℝ := fun i ↦ γ ⟨i.1, by omega⟩
  have hper3 : ∀ i, X.IsPeriodicOrbit (T3 i) (γ3 i) := fun i ↦ hper ⟨i.1, by omega⟩
  have hon3 : ∀ i t, MvPolynomial.eval ![(γ3 i t).1, (γ3 i t).2] F = 0 := fun i t ↦ hon ⟨i.1, by omega⟩ t
  have hdisj3 : ∀ i j : Fin 3, i ≠ j → Set.range (γ3 i) ≠ Set.range (γ3 j) := fun i j hij ↦
    hdisj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h ↦ hij (Fin.ext (congr_arg (Fin.val : Fin N → ℕ) h)))
  by_cases h2 : ∃ p₁ : Fin 3 → ℂ, p₁ ≠ 0 ∧ (∀ c : ℂ, p₁ ≠ c • p₀) ∧
      (∀ j : Fin 3, MvPolynomial.eval p₁
        (MvPolynomial.pderiv j (homogPoly3 4 (F.map (algebraMap ℝ ℂ)))) = 0)
  · rcases h2 with ⟨p₁, hp₁_ne, hnonprop, hp₁_sing⟩
    exact singular_quartic_two_sing_contradiction X hF_irr hF_deg hF_inv T3 γ3 hper3 hon3 hdisj3
      p₀ p₁ hp₀_ne hp₁_ne hnonprop hp₀_sing hp₁_sing
  · push Not at h2
    have huniq : ∀ q : Fin 3 → ℂ, q ≠ 0 →
        (∀ j : Fin 3, MvPolynomial.eval q
          (MvPolynomial.pderiv j (homogPoly3 4 (F.map (algebraMap ℝ ℂ)))) = 0) →
        ∃ c : ℂ, q = c • p₀ := by
      intro q hq0 hqs
      by_contra hall; push Not at hall
      obtain ⟨j, hj⟩ := h2 q hq0 hall
      exact hj (hqs j)
    exact singular_quartic_one_sing_contradiction X ω hω_sat hF_irr hF_deg hF_inv hF_nd
      T3 γ3 hper3 hon3 hdisj3 p₀ hp₀_ne hp₀_sing huniq


end LogarithmicRigidity
