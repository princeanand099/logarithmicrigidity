/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section6Part1Quartic

/-!
# Section 6 (Part 1, Full): Proof of Theorem 1.4(1) (`r ≢ 0` Upper Bounds)

Completes the projective singular-curve Harnack sharpening for `d ≥ 5` (`m ≥ 4`)
and proves `theorem_1_4_part1_full` matching `theorem_1_4_r_nonzero_bounds_and_counterexample.1`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 4c. Projective Singular-Curve Harnack Sharpening for `d ≥ 5` -/

/-- Equivalence between `homogenizeC d f` and `homogPoly3 d (f.map (algebraMap ℝ ℂ))`. -/
lemma homogenizeC_eq_homogPoly3 {d : ℕ} (f : MvPolynomial (Fin 2) ℝ) :
    homogenizeC d f = homogPoly3 d (f.map (algebraMap ℝ ℂ)) := by
  classical
  unfold homogenizeC homogPoly3
  have hsupp : (f.map (algebraMap ℝ ℂ)).support = f.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact ⟨fun h h0 ↦ h (by simp [h0]), fun h h0 ↦ h (Complex.ofReal_eq_zero.mp h0)⟩
  rw [hsupp]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.coeff_map]

/-- Generalized `orbit_weighted_zeros_in_chart` for any degree `d ≥ 2`, auxiliary degree `k`
(`1 ≤ k < d`), and `M ≥ 1` disjoint periodic orbits. -/
lemma orbit_weighted_zeros_in_chart_gen (X : PlanarPolyVF) {d k M : ℕ}
    (hd : 2 ≤ d) (hk : k < d) (hM : 0 < M)
    {F : MvPolynomial (Fin 2) ℝ}
    (hF_irr : Irreducible F) (hF_deg : F.totalDegree = d)
    (T : Fin M → ℝ) (γ : Fin M → ℝ → ℝ × ℝ)
    (hper : ∀ i, X.IsPeriodicOrbit (T i) (γ i))
    (hon : ∀ i t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] F = 0)
    (hdisj : ∀ i j, i ≠ j → Set.range (γ i) ≠ Set.range (γ j))
    (α β : ℝ) (hD_pos : ∀ i t, 0 < 1 + α * (γ i t).1 + β * (γ i t).2)
    (G' : MvPolynomial (Fin 2) ℝ) (hG'_ne : G' ≠ 0) (hG'_deg : G'.totalDegree ≤ k)
    (hG'_base : ∀ i : Fin M,
      let D := 1 + α * (γ i 0).1 + β * (γ i 0).2
      MvPolynomial.eval ![(γ i 0).1 / D, (γ i 0).2 / D] G' = 0) :
    let F' := chartTransformReal d α β F
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
      (p.1 / (1 + α * p.1 + β * p.2), p.2 / (1 + α * p.1 + β * p.2))
    ∃ (S T_tan : Finset (ℝ × ℝ)), T_tan ⊆ S ∧
      (∀ q ∈ S, ∃ (i : Fin M) (t : ℝ), q = Φ (γ i t)) ∧
      (∀ q ∈ S, MvPolynomial.eval ![q.1, q.2] F' = 0 ∧ MvPolynomial.eval ![q.1, q.2] G' = 0) ∧
      (∀ q ∈ T_tan, MvPolynomial.eval ![q.1, q.2]
        (MvPolynomial.pderiv 0 F' * MvPolynomial.pderiv 1 G' -
         MvPolynomial.pderiv 1 F' * MvPolynomial.pderiv 0 G') = 0) ∧
      2 * M ≤ S.card + T_tan.card := by
  classical
  intro F' Φ
  set G := chartTransformReal k (-α) (-β) G'
  have hG_deg : G.totalDegree ≤ k := chartTransformReal_totalDegree_le k (-α) (-β) G' hG'_deg
  have hG_ne : G ≠ 0 := by
    intro h0
    have hinv := chartTransformReal_inv k (-α) (-β) hG'_deg
    rw [neg_neg, neg_neg, show chartTransformReal k (-α) (-β) G' = G from rfl, h0] at hinv
    dsimp only [chartTransformReal, homogReal3] at hinv
    simp at hinv
    exact hG'_ne hinv.symm
  have hG_back : chartTransformReal k α β G = G' := by
    have h := chartTransformReal_inv k (-α) (-β) hG'_deg
    simpa [G] using h
  have hG_not_dvd : ¬ (F ∣ G) := by
    rintro ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hG_ne (by rw [hQ, h0, mul_zero])
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hF_irr.ne_zero hQ_ne
    rw [← hQ, hF_deg] at hdeg; omega
  have hG_eval_orb : ∀ (i : Fin M) (t : ℝ),
      let D := 1 + α * (γ i t).1 + β * (γ i t).2
      MvPolynomial.eval ![(γ i t).1, (γ i t).2] G =
        D ^ k * MvPolynomial.eval ![(γ i t).1 / D, (γ i t).2 / D] G' := by
    intro i t D
    have hD_ne : D ≠ 0 := (hD_pos i t).ne'
    have h1 := eval_chartTransformReal k α β hG_deg (γ i t).1 (γ i t).2 hD_ne
    rw [hG_back] at h1
    field_simp [hD_ne] at h1 ⊢
    linear_combination -h1
  have hG_deg1 : 1 ≤ G.totalDegree := by
    by_contra h0
    obtain ⟨c, rfl⟩ := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have h0' := hG_eval_orb ⟨0, hM⟩ 0
    rw [hG'_base ⟨0, hM⟩, mul_zero, MvPolynomial.eval_C] at h0'
    exact hG_ne (by rw [h0', map_zero])
  have horb : ∀ i : Fin M,
      ∃ (Si Ti : Finset (ℝ × ℝ)), Ti ⊆ Si ∧
        (∀ q ∈ Si, q ∈ Set.range (γ i)) ∧
        (∀ q ∈ Si, MvPolynomial.eval ![q.1, q.2] G = 0) ∧
        (∀ q ∈ Ti, MvPolynomial.eval ![q.1, q.2]
          (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
           MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) = 0) ∧
        2 ≤ Si.card + Ti.card := by
    intro i
    have hG0 : MvPolynomial.eval ![(γ i 0).1, (γ i 0).2] G = 0 := by
      rw [hG_eval_orb i 0, hG'_base i, mul_zero]
    have hGn : ∃ t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] G ≠ 0 := by
      by_contra hall; push Not at hall
      exact not_eval_eq_zero_on_periodicOrbit (hper i) hF_irr (by omega)
        hG_ne hG_deg1 hG_not_dvd (hon i) hall
    rcases periodicOrbit_weighted_zeros X (hper i) F G (hon i) ⟨0, hG0⟩ hGn with
      ⟨p₁, p₂, hp₁, hp₂, hne, hG₁, hG₂⟩ | ⟨p, hp, hGp, hJ⟩
    · refine ⟨{p₁, p₂}, ∅, Finset.empty_subset _, ?_, ?_, by simp, ?_⟩
      · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp₁
        · rw [Finset.mem_singleton.mp hq]; exact hp₂
      · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hG₁
        · rw [Finset.mem_singleton.mp hq]; exact hG₂
      · simp [Finset.card_pair hne]
    · refine ⟨{p}, {p}, subset_rfl, ?_, ?_, ?_, by simp⟩
      · intro q hq; rw [Finset.mem_singleton.mp hq]; exact hp
      · intro q hq; rw [Finset.mem_singleton.mp hq]; exact hGp
      · intro q hq; rw [Finset.mem_singleton.mp hq]; exact hJ
  choose Si Ti hTSi hSi_rng hSi_G hTi_J hcard_i using horb
  have hΦ_inj : ∀ {p₁ p₂ : ℝ × ℝ}, 0 < 1 + α * p₁.1 + β * p₁.2 → 0 < 1 + α * p₂.1 + β * p₂.2 →
      Φ p₁ = Φ p₂ → p₁ = p₂ := by
    intro p₁ p₂ h1 h2 hEq
    set D₁ := 1 + α * p₁.1 + β * p₁.2
    set D₂ := 1 + α * p₂.1 + β * p₂.2
    have hx : p₁.1 / D₁ = p₂.1 / D₂ := congr_arg Prod.fst hEq
    have hy : p₁.2 / D₁ = p₂.2 / D₂ := congr_arg Prod.snd hEq
    have hD_inv : 1 / D₁ = 1 / D₂ := by
      have h1' : 1 - α * (p₁.1 / D₁) - β * (p₁.2 / D₁) = 1 / D₁ := by
        dsimp only [D₁]; field_simp [h1.ne']; ring
      have h2' : 1 - α * (p₂.1 / D₂) - β * (p₂.2 / D₂) = 1 / D₂ := by
        dsimp only [D₂]; field_simp [h2.ne']; ring
      rw [← h1', ← h2', hx, hy]
    have hD_eq : D₁ = D₂ := by
      field_simp [h1.ne', h2.ne'] at hD_inv; exact hD_inv.symm
    rw [hD_eq] at hx hy
    exact Prod.ext (by field_simp [h2.ne'] at hx; exact hx)
      (by field_simp [h2.ne'] at hy; exact hy)
  let S_raw : Finset (ℝ × ℝ) := (Finset.univ : Finset (Fin M)).biUnion Si
  let T_raw : Finset (ℝ × ℝ) := (Finset.univ : Finset (Fin M)).biUnion Ti
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M))) Si := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro q hqi hqj
    have hdisj_ij := periodicOrbit_disjoint_of_range_ne X (hper i) (hper j) (hdisj i j hij)
    exact Set.disjoint_left.mp hdisj_ij (hSi_rng i q hqi) (hSi_rng j q hqj)
  have hT_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M))) Ti := fun i hi j hj hij ↦
    (hS_disj hi hj hij).mono (hTSi i) (hTSi j)
  have hS_pos : ∀ q ∈ S_raw, 0 < 1 + α * q.1 + β * q.2 := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨i, -, hqi⟩
    obtain ⟨t, rfl⟩ := hSi_rng i q hqi
    exact hD_pos i t
  have hT_sub_S : T_raw ⊆ S_raw := Finset.biUnion_subset_biUnion_of_subset_right _ fun i _ ↦ hTSi i
  refine ⟨S_raw.image Φ, T_raw.image Φ, Finset.image_subset_image hT_sub_S, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩
    obtain ⟨t, rfl⟩ := hSi_rng i p hpi
    exact ⟨i, t, rfl⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩
    obtain ⟨t, rfl⟩ := hSi_rng i p hpi
    have hDp : 1 + α * (γ i t).1 + β * (γ i t).2 ≠ 0 := (hD_pos i t).ne'
    constructor
    · dsimp only [Φ, F']
      rw [eval_chartTransformReal d α β (le_of_eq hF_deg) _ _ hDp, hon i t, zero_div]
    · dsimp only [Φ]
      rw [← hG_back, eval_chartTransformReal k α β hG_deg _ _ hDp, hSi_G i _ hpi, zero_div]
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩
    obtain ⟨t, rfl⟩ := hSi_rng i p (hTSi i hpi)
    have hDp : 1 + α * (γ i t).1 + β * (γ i t).2 ≠ 0 := (hD_pos i t).ne'
    have hiff := jacobian_chartTransformReal_iff d k α β (le_of_eq hF_deg) hG_deg
      (γ i t).1 (γ i t).2 hDp (hon i t) (hSi_G i _ (hTSi i hpi))
    rw [hG_back] at hiff
    exact hiff.mp (hTi_J i _ hpi)
  · have hSc : (S_raw.image Φ).card = S_raw.card :=
      Finset.card_image_of_injOn fun a ha b hb hEq ↦ hΦ_inj (hS_pos a ha) (hS_pos b hb) hEq
    have hTc : (T_raw.image Φ).card = T_raw.card :=
      Finset.card_image_of_injOn fun a ha b hb hEq ↦
        hΦ_inj (hS_pos a (hT_sub_S ha)) (hS_pos b (hT_sub_S hb)) hEq
    rw [hSc, hTc, Finset.card_biUnion hS_disj, Finset.card_biUnion hT_disj,
      ← Finset.sum_add_distrib]
    have hsum : ∑ i : Fin M, (Si i).card + (Ti i).card ≥ ∑ _i : Fin M, 2 :=
      Finset.sum_le_sum fun i _ ↦ hcard_i i
    simpa [mul_comm] using hsum

/-- **Projective Singular-Curve Harnack Sharpening for `d ≥ 5`**:
Any irreducible real polynomial `F ∈ ℝ[x, y]` of degree `d ≥ 5` invariant under `X` whose
projective closure `homogPoly3 d (F.map (algebraMap ℝ ℂ))` has at least one projective singular
point `p₀ ∈ ℂℙ²` (either affine or on `L_∞`) carries at most `hBound d - 1` distinct periodic
orbits of `X`. -/
theorem singular_curve_orbit_bound_ge_five_proj (X : PlanarPolyVF) {F : MvPolynomial (Fin 2) ℝ}
    (hF_irr : Irreducible F) (hF_deg : 5 ≤ F.totalDegree)
    (hF_inv : F ∣ X.P * MvPolynomial.pderiv 0 F + X.Q * MvPolynomial.pderiv 1 F)
    (p₀ : Fin 3 → ℂ) (hp₀_ne : p₀ ≠ 0)
    (hp₀_sing : ∀ j : Fin 3, MvPolynomial.eval p₀
      (MvPolynomial.pderiv j (homogPoly3 F.totalDegree (F.map (algebraMap ℝ ℂ)))) = 0)
    {N : ℕ} (T : Fin N → ℝ) (γ : Fin N → ℝ → ℝ × ℝ)
    (hper : ∀ i, X.IsPeriodicOrbit (T i) (γ i))
    (hon : ∀ i t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] F = 0)
    (hdisj : ∀ i j, i ≠ j → Set.range (γ i) ≠ Set.range (γ j)) :
    N ≤ hBound F.totalDegree - 1 := by
  classical
  set d := F.totalDegree
  set F_ℂ := F.map (algebraMap ℝ ℂ)
  set F_hom := homogPoly3 d F_ℂ
  have hFC_deg : F_ℂ.totalDegree = d := by
    rw [MvPolynomial.totalDegree_map_of_injective _ Complex.ofReal_injective]
  have hFhom_hom : F_hom.IsHomogeneous d := homogPoly3_isHomogeneous (le_of_eq hFC_deg)
  -- Case 1: `p₀ 2 ≠ 0` (affine singular point) — reduce directly to `singular_curve_orbit_bound_ge_five`.
  by_cases hz : p₀ 2 ≠ 0
  · set q₀ : ℂ × ℂ := (p₀ 0 / p₀ 2, p₀ 1 / p₀ 2)
    have hp₀_eq : p₀ = fun i ↦ p₀ 2 * ![q₀.1, q₀.2, 1] i := by
      ext i; fin_cases i <;> simp [q₀, mul_div_cancel₀ _ hz]
    have hFhom_0 : MvPolynomial.eval p₀ F_hom = 0 := by
      have heul := prop_5_1_euler_homogeneous F_hom d hFhom_hom
      have hev := congr_arg (MvPolynomial.eval p₀) heul
      simp only [map_sum, map_mul, MvPolynomial.eval_X, Fin.sum_univ_three,
        hp₀_sing 0, hp₀_sing 1, hp₀_sing 2, mul_zero, add_zero, map_natCast] at hev
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hev.symm).resolve_left hd_ne
    have hq₀_0 : MvPolynomial.eval ![q₀.1, q₀.2] F_ℂ = 0 := by
      have h1 : MvPolynomial.eval ![q₀.1, q₀.2, 1] F_hom = MvPolynomial.eval ![q₀.1, q₀.2] F_ℂ := by
        simpa [evalZ1] using congr_arg (MvPolynomial.eval ![q₀.1, q₀.2])
          (evalZ1_homogPoly3 (le_of_eq hFC_deg))
      rw [← h1]
      have hsc := MvPolynomial.IsHomogeneous.eval_smul hFhom_hom (p₀ 2) ![q₀.1, q₀.2, 1]
      have hsm : p₀ 2 • ![q₀.1, q₀.2, 1] = p₀ := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul]; exact (congr_fun hp₀_eq i).symm
      rw [hsm, hFhom_0, smul_eq_mul] at hsc
      exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero d hz)
    have hq₀_pderiv : ∀ j : Fin 2,
        MvPolynomial.eval ![q₀.1, q₀.2] ((MvPolynomial.pderiv j F).map (algebraMap ℝ ℂ)) = 0 := by
      intro j
      have hpd_hom : (MvPolynomial.pderiv (Fin.castSucc j) F_hom).IsHomogeneous (d - 1) :=
        MvPolynomial.IsHomogeneous.pderiv (Fin.castSucc j) hFhom_hom
      have hpd_eval : MvPolynomial.eval ![q₀.1, q₀.2, 1]
          (MvPolynomial.pderiv (Fin.castSucc j) F_hom) = 0 := by
        have hsc := MvPolynomial.IsHomogeneous.eval_smul hpd_hom (p₀ 2) ![q₀.1, q₀.2, 1]
        have hsm : p₀ 2 • ![q₀.1, q₀.2, 1] = p₀ := by
          ext i; simp only [Pi.smul_apply, smul_eq_mul]; exact (congr_fun hp₀_eq i).symm
        rw [hsm, hp₀_sing (Fin.castSucc j), smul_eq_mul] at hsc
        exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero (d - 1) hz)
      have hcomm : evalZ1 (MvPolynomial.pderiv (Fin.castSucc j) F_hom) =
          (MvPolynomial.pderiv j F).map (algebraMap ℝ ℂ) := by
        have h1 : evalZ1 (MvPolynomial.pderiv (Fin.castSucc j) F_hom) =
            MvPolynomial.pderiv j (evalZ1 F_hom) := by
          unfold evalZ1
          refine MvPolynomial.induction_on' F_hom ?_ ?_
          · intro u c
            simp only [MvPolynomial.pderiv_monomial, map_mul, MvPolynomial.aeval_monomial,
              MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finsupp.prod]
            fin_cases j <;> simp [Fin.castSucc, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
              MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow] <;> ring
          · intro p q hp hq; simp only [map_add, hp, hq]
        rw [h1, evalZ1_homogPoly3 (le_of_eq hFC_deg), MvPolynomial.pderiv_map]
      rw [← hcomm]
      simpa [evalZ1] using hpd_eval
    exact singular_curve_orbit_bound_ge_five X hF_irr hF_deg hF_inv q₀ hq₀_0
      (hq₀_pderiv 0) (hq₀_pderiv 1) T γ hper hon hdisj
  -- Case 2: `p₀ 2 = 0` (singular point on `L_∞`) — apply a small real projective chart change!
  push Not at hz
  by_contra hN
  have hN_ge : hBound d ≤ N := by omega
  set M : ℕ := (d - 1) * (d - 2) / 2
  have h2tri : 2 * M = (d - 1) * (d - 2) := by
    have h2 := two_dvd_mul_pred_s6 (d - 1)
    rw [show d - 1 - 1 = d - 2 by omega] at h2
    exact Nat.mul_div_cancel' h2
  have h2triD : 2 * (d * (d - 1) / 2) = d * (d - 1) := two_mul_tri_div_two_s6 d
  have hM_ge1 : 1 ≤ M := by
    have : 2 * 1 ≤ (d - 1) * (d - 2) := by nlinarith
    omega
  have hM_le_N : M ≤ N := by
    have : hBound d = M + aVal d := rfl
    omega
  -- Complex irreducibility of `F_ℂ`.
  have hFC_irr : Irreducible F_ℂ :=
    irreducible_map_complex_of_periodicOrbit X (hper ⟨0, by omega⟩) hF_irr (by omega)
      (hon ⟨0, by omega⟩)
  -- Bound all `N` periodic orbits inside `[-Rmax, Rmax]²`.
  choose Rfn hRfn using fun i : Fin N ↦ periodicOrbit_bounded X (hper i)
  let Rmax : ℝ := (Finset.univ : Finset (Fin N)).fold max 0 Rfn
  have hRmax_nn : 0 ≤ Rmax := by
    have h0 : 0 ≤ Rfn ⟨0, by omega⟩ := le_trans (abs_nonneg _) (hRfn ⟨0, by omega⟩ 0).1
    exact le_trans h0 (Finset.le_fold_max (Finset.mem_univ ⟨0, by omega⟩))
  set ε : ℝ := 1 / (4 * (Rmax + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨α, β, hα, hβ, hw₀, _⟩ := exists_small_real_chart_avoiding hε_pos hp₀_ne hp₀_ne
  -- Positivity of `1 + α x + β y` on every orbit `γ i`.
  have hD_pos : ∀ (i : Fin N) (t : ℝ), 0 < 1 + α * (γ i t).1 + β * (γ i t).2 := by
    intro i t
    have hRi : Rfn i ≤ Rmax := Finset.le_fold_max (Finset.mem_univ i)
    have hx : |(γ i t).1| ≤ Rmax := le_trans (hRfn i t).1 hRi
    have hy : |(γ i t).2| ≤ Rmax := le_trans (hRfn i t).2 hRi
    have h1 : |α * (γ i t).1| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |α| * |(γ i t).1| ≤ ε * Rmax :=
            mul_le_mul (le_of_lt hα) hx (abs_nonneg _) (le_of_lt hε_pos)
        _ ≤ ε * (Rmax + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
        _ = 1 / 4 := by dsimp [ε]; field_simp [show Rmax + 1 ≠ 0 by linarith]
    have h2 : |β * (γ i t).2| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |β| * |(γ i t).2| ≤ ε * Rmax :=
            mul_le_mul (le_of_lt hβ) hy (abs_nonneg _) (le_of_lt hε_pos)
        _ ≤ ε * (Rmax + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
        _ = 1 / 4 := by dsimp [ε]; field_simp [show Rmax + 1 ≠ 0 by linarith]
    have h1' := neg_le_of_abs_le h1
    have h2' := neg_le_of_abs_le h2
    linarith
  -- Transformed curve `F' = chartTransformReal d α β F` and its complexification `F'_ℂ`.
  set F' := chartTransformReal d α β F
  set F'_ℂ := F'.map (algebraMap ℝ ℂ)
  have ⟨hF'C_irr, hF'C_deg⟩ :=
    chartTransformReal_irreducible_complex (by omega : 2 ≤ d) α β rfl hFC_irr
  have hF'_deg : F'.totalDegree = d := by
    rwa [MvPolynomial.totalDegree_map_of_injective _ Complex.ofReal_injective] at hF'C_deg
  have hF'_ne : F' ≠ 0 := fun h0 ↦ hF'C_irr.ne_zero (by simp [F'_ℂ, h0])
  -- Affine singular point `q₀` of `F'_ℂ` coming from `p₀`.
  set w₀ : ℂ := p₀ 2 + (α : ℂ) * p₀ 0 + (β : ℂ) * p₀ 1
  set q₀ : ℂ × ℂ := (p₀ 0 / w₀, p₀ 1 / w₀)
  have hq₀_line : 1 - (α : ℂ) * q₀.1 - (β : ℂ) * q₀.2 = 0 := by
    have h1 : w₀ = (α : ℂ) * p₀ 0 + (β : ℂ) * p₀ 1 := by simp [w₀, hz]
    dsimp [q₀]; field_simp [hw₀]; linear_combination h1
  -- Show `F'_ℂ` vanishes with both partial derivatives at `q₀`.
  have hq₀_sing : MvPolynomial.eval ![q₀.1, q₀.2] F'_ℂ = 0 ∧
      MvPolynomial.eval ![q₀.1, q₀.2] (MvPolynomial.pderiv 0 F'_ℂ) = 0 ∧
      MvPolynomial.eval ![q₀.1, q₀.2] (MvPolynomial.pderiv 1 F'_ℂ) = 0 := by
    set Mat : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![-(α : ℂ), -(β : ℂ), 1]]
    set F'_hom := linAlgHom3 Mat F_hom
    have hF'C_eq : F'_ℂ = evalZ1 F'_hom := chartTransformReal_map_complex d α β F le_rfl
    have hMat_q : Mat.mulVec ![q₀.1, q₀.2, 1] = fun i ↦ w₀⁻¹ * p₀ i := by
      ext i; fin_cases i
      · simp [Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, q₀, div_eq_inv_mul]
      · simp [Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, q₀, div_eq_inv_mul]
      · simp only [Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hz, mul_zero]
        linear_combination hq₀_line
    have hF'hom_0 : MvPolynomial.eval ![q₀.1, q₀.2, 1] F'_hom = 0 := by
      have hev := eval_linAlgHom3 Mat F_hom ![q₀.1, q₀.2, 1]
      rw [hMat_q] at hev
      have hFhom_0 : MvPolynomial.eval p₀ F_hom = 0 := by
        have heul := prop_5_1_euler_homogeneous F_hom d hFhom_hom
        have he := congr_arg (MvPolynomial.eval p₀) heul
        simp only [map_sum, map_mul, MvPolynomial.eval_X, Fin.sum_univ_three,
          hp₀_sing 0, hp₀_sing 1, hp₀_sing 2, mul_zero, add_zero, map_natCast] at he
        exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      have hsc := MvPolynomial.IsHomogeneous.eval_smul hFhom_hom w₀⁻¹ p₀
      rw [hFhom_0, smul_eq_mul, mul_zero] at hsc
      rw [hev]; exact hsc
    have hF'hom_pd : ∀ j : Fin 3,
        MvPolynomial.eval ![q₀.1, q₀.2, 1] (MvPolynomial.pderiv j F'_hom) = 0 := by
      intro j
      have hchain := pderiv_linAlgHom3 Mat F_hom j
      rw [hchain, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_C, eval_linAlgHom3, hMat_q]
      have hpd_hom : (MvPolynomial.pderiv k F_hom).IsHomogeneous (d - 1) :=
        MvPolynomial.IsHomogeneous.pderiv k hFhom_hom
      have hsc := MvPolynomial.IsHomogeneous.eval_smul hpd_hom w₀⁻¹ p₀
      rw [hp₀_sing k, smul_eq_mul, mul_zero] at hsc
      rw [hsc, mul_zero]
    have hevZ1_pd : ∀ j : Fin 2,
        evalZ1 (MvPolynomial.pderiv (Fin.castSucc j) F'_hom) = MvPolynomial.pderiv j F'_ℂ := by
      intro j
      rw [hF'C_eq]
      unfold evalZ1
      refine MvPolynomial.induction_on' F'_hom ?_ ?_
      · intro u c
        simp only [MvPolynomial.pderiv_monomial, map_mul, MvPolynomial.aeval_monomial,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finsupp.prod]
        fin_cases j <;> simp [Fin.castSucc, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
          MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow] <;> ring
      · intro p q hp hq; simp only [map_add, hp, hq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hF'C_eq]; simpa [evalZ1] using hF'hom_0
    · rw [← hevZ1_pd 0]; simpa [evalZ1] using hF'hom_pd 0
    · rw [← hevZ1_pd 1]; simpa [evalZ1] using hF'hom_pd 1
  -- Chart map `Φ : ℝ × ℝ → ℝ × ℝ`.
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (p.1 / (1 + α * p.1 + β * p.2), p.2 / (1 + α * p.1 + β * p.2))
  -- Every transformed point `Φ p` with `1 + α p.1 + β p.2 > 0` avoids `q₀`!
  have hΦ_ne_q₀ : ∀ (p : ℝ × ℝ), 0 < 1 + α * p.1 + β * p.2 →
      (((Φ p).1 : ℂ), ((Φ p).2 : ℂ)) ≠ q₀ := by
    intro p hDp heq
    have h1 : 1 - (α : ℂ) * ((Φ p).1 : ℂ) - (β : ℂ) * ((Φ p).2 : ℂ) = 0 := by
      have hfst : ((Φ p).1 : ℂ) = q₀.1 := congr_arg Prod.fst heq
      have hsnd : ((Φ p).2 : ℂ) = q₀.2 := congr_arg Prod.snd heq
      rw [hfst, hsnd]; exact hq₀_line
    have h2 : 1 - α * (Φ p).1 - β * (Φ p).2 = 1 / (1 + α * p.1 + β * p.2) := by
      dsimp [Φ]; field_simp [hDp.ne']; ring
    have h3 : ((1 - α * (Φ p).1 - β * (Φ p).2 : ℝ) : ℂ) = 0 := by
      push_cast; exact h1
    rw [Complex.ofReal_eq_zero.mp h3] at h2
    exact one_div_ne_zero hDp.ne' h2.symm
  -- Build `d - 3` distinct real points `E_extra` on `{F' = 0}` disjoint from `Φ(γ 0), ..., Φ(γ (M-1))`
  -- and from `q₀`.
  have hex_extra : ∃ E_extra : Finset (ℝ × ℝ), E_extra.card = d - 3 ∧
      (∀ q ∈ E_extra, MvPolynomial.eval ![q.1, q.2] F' = 0) ∧
      (∀ q ∈ E_extra, ∀ i : Fin M, ∀ t : ℝ, q ≠ Φ (γ ⟨i.1, by omega⟩ t)) ∧
      (∀ q ∈ E_extra, ((q.1 : ℂ), (q.2 : ℂ)) ≠ q₀) := by
    by_cases hpar : Even d
    · have ha1 : aVal d = 1 := by
        unfold aVal; rw [if_pos hpar]
      have hM1_lt : M < N := by
        have : hBound d = M + aVal d := rfl
        omega
      obtain ⟨E0, hE0_sub, hE0_card⟩ :=
        (periodicOrbit_infinite X (hper ⟨M, hM1_lt⟩)).exists_subset_card_eq (d - 3)
      have hΦ_inj : Set.InjOn Φ ↑E0 := by
        intro p₁ hp₁ p₂ hp₂ hEq
        obtain ⟨t₁, rfl⟩ := hE0_sub hp₁
        obtain ⟨t₂, rfl⟩ := hE0_sub hp₂
        have h1 := hD_pos ⟨M, hM1_lt⟩ t₁
        have h2 := hD_pos ⟨M, hM1_lt⟩ t₂
        set D₁ := 1 + α * (γ ⟨M, hM1_lt⟩ t₁).1 + β * (γ ⟨M, hM1_lt⟩ t₁).2
        set D₂ := 1 + α * (γ ⟨M, hM1_lt⟩ t₂).1 + β * (γ ⟨M, hM1_lt⟩ t₂).2
        have hx := congr_arg Prod.fst hEq
        have hy := congr_arg Prod.snd hEq
        have hD_inv : 1 / D₁ = 1 / D₂ := by
          have ha : 1 - α * ((γ ⟨M, hM1_lt⟩ t₁).1 / D₁) - β * ((γ ⟨M, hM1_lt⟩ t₁).2 / D₁) =
              1 / D₁ := by dsimp [D₁]; field_simp [h1.ne']; ring
          have hb : 1 - α * ((γ ⟨M, hM1_lt⟩ t₂).1 / D₂) - β * ((γ ⟨M, hM1_lt⟩ t₂).2 / D₂) =
              1 / D₂ := by dsimp [D₂]; field_simp [h2.ne']; ring
          rw [← ha, ← hb, hx, hy]
        have hDeq : D₁ = D₂ := by field_simp [h1.ne', h2.ne'] at hD_inv; exact hD_inv.symm
        rw [hDeq] at hx hy
        exact Prod.ext (by field_simp [h2.ne'] at hx; exact hx)
          (by field_simp [h2.ne'] at hy; exact hy)
      refine ⟨E0.image Φ, by rw [Finset.card_image_of_injOn hΦ_inj, hE0_card], ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        obtain ⟨t, rfl⟩ := hE0_sub hp
        have hDp := (hD_pos ⟨M, hM1_lt⟩ t).ne'
        dsimp only [Φ, F']
        rw [eval_chartTransformReal d α β le_rfl _ _ hDp, hon ⟨M, hM1_lt⟩ t, zero_div]
      · intro q hq i t heq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        obtain ⟨s, rfl⟩ := hE0_sub hp
        have h1 := hD_pos ⟨M, hM1_lt⟩ s
        have h2 := hD_pos ⟨i.1, by omega⟩ t
        set D₁ := 1 + α * (γ ⟨M, hM1_lt⟩ s).1 + β * (γ ⟨M, hM1_lt⟩ s).2
        set D₂ := 1 + α * (γ ⟨i.1, by omega⟩ t).1 + β * (γ ⟨i.1, by omega⟩ t).2
        have hx := congr_arg Prod.fst heq
        have hy := congr_arg Prod.snd heq
        have hD_inv : 1 / D₁ = 1 / D₂ := by
          have ha : 1 - α * ((γ ⟨M, hM1_lt⟩ s).1 / D₁) - β * ((γ ⟨M, hM1_lt⟩ s).2 / D₁) =
              1 / D₁ := by dsimp [D₁]; field_simp [h1.ne']; ring
          have hb : 1 - α * ((γ ⟨i.1, by omega⟩ t).1 / D₂) - β * ((γ ⟨i.1, by omega⟩ t).2 / D₂) =
              1 / D₂ := by dsimp [D₂]; field_simp [h2.ne']; ring
          rw [← ha, ← hb, hx, hy]
        have hDeq : D₁ = D₂ := by field_simp [h1.ne', h2.ne'] at hD_inv; exact hD_inv.symm
        rw [hDeq] at hx hy
        have hp_eq : γ ⟨M, hM1_lt⟩ s = γ ⟨i.1, by omega⟩ t :=
          Prod.ext (by field_simp [h2.ne'] at hx; exact hx)
            (by field_simp [h2.ne'] at hy; exact hy)
        have hdisj_i := periodicOrbit_disjoint_of_range_ne X
          (hper ⟨M, hM1_lt⟩) (hper ⟨i.1, by omega⟩) (hdisj ⟨M, hM1_lt⟩ ⟨i.1, by omega⟩ (by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega))
        exact Set.disjoint_left.mp hdisj_i ⟨s, rfl⟩ ⟨t, hp_eq.symm⟩
      · intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        obtain ⟨s, rfl⟩ := hE0_sub hp
        exact hΦ_ne_q₀ _ (hD_pos ⟨M, hM1_lt⟩ s)
    · -- `d` odd: `F'` has odd degree `d`, so pick `d - 3` real points outside `[-2 Rmax, 2 Rmax]²`.
      have hodd : Odd F'.totalDegree := by rw [hF'_deg]; exact Nat.not_even_iff_odd.mp hpar
      obtain ⟨E_extra, hE_card, hE_van, hE_out, hE_notB⟩ :=
        odd_degree_points_outside_compact hF'_ne hodd (2 * Rmax) {(q₀.1.re, q₀.2.re)} (d - 3)
      refine ⟨E_extra, hE_card, hE_van, ?_, ?_⟩
      · intro q hq i t heq
        have hRi : Rfn ⟨i.1, by omega⟩ ≤ Rmax := Finset.le_fold_max (Finset.mem_univ _)
        have hx : |(γ ⟨i.1, by omega⟩ t).1| ≤ Rmax := le_trans (hRfn ⟨i.1, by omega⟩ t).1 hRi
        have hy : |(γ ⟨i.1, by omega⟩ t).2| ≤ Rmax := le_trans (hRfn ⟨i.1, by omega⟩ t).2 hRi
        have hD_ge : 1 / 2 ≤ 1 + α * (γ ⟨i.1, by omega⟩ t).1 + β * (γ ⟨i.1, by omega⟩ t).2 := by
          have h1 : |α * (γ ⟨i.1, by omega⟩ t).1| ≤ 1 / 4 := by
            rw [abs_mul]
            calc |α| * |(γ ⟨i.1, by omega⟩ t).1| ≤ ε * Rmax :=
                  mul_le_mul (le_of_lt hα) hx (abs_nonneg _) (le_of_lt hε_pos)
              _ ≤ ε * (Rmax + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
              _ = 1 / 4 := by dsimp [ε]; field_simp [show Rmax + 1 ≠ 0 by linarith]
          have h2 : |β * (γ ⟨i.1, by omega⟩ t).2| ≤ 1 / 4 := by
            rw [abs_mul]
            calc |β| * |(γ ⟨i.1, by omega⟩ t).2| ≤ ε * Rmax :=
                  mul_le_mul (le_of_lt hβ) hy (abs_nonneg _) (le_of_lt hε_pos)
              _ ≤ ε * (Rmax + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
              _ = 1 / 4 := by dsimp [ε]; field_simp [show Rmax + 1 ≠ 0 by linarith]
          have h1' := neg_le_of_abs_le h1
          have h2' := neg_le_of_abs_le h2
          linarith
        have hΦx : |(Φ (γ ⟨i.1, by omega⟩ t)).1| ≤ 2 * Rmax := by
          dsimp [Φ]; rw [abs_div, abs_of_pos (by linarith)]
          rw [div_le_iff₀ (by linarith)]; linarith
        have hΦy : |(Φ (γ ⟨i.1, by omega⟩ t)).2| ≤ 2 * Rmax := by
          dsimp [Φ]; rw [abs_div, abs_of_pos (by linarith)]
          rw [div_le_iff₀ (by linarith)]; linarith
        rw [heq] at hE_out
        have := hE_out q hq
        rw [heq] at this
        rcases this with h | h <;> linarith
      · intro q hq heq
        have hre1 : q.1 = q₀.1.re := by simpa using congr_arg (fun z : ℂ × ℂ ↦ z.1.re) heq
        have hre2 : q.2 = q₀.2.re := by simpa using congr_arg (fun z : ℂ × ℂ ↦ z.2.re) heq
        exact hE_notB q hq (Finset.mem_singleton.mpr (Prod.ext hre1 hre2))
  obtain ⟨E_extra, hE_card, hE_van, hE_not_orb, hE_not_q₀⟩ := hex_extra
  -- Interpolate a nonzero real polynomial `G'` of degree `≤ d - 2` vanishing at:
  -- (i) `Φ(γ i 0)` for `i : Fin M`, (ii) `E_extra`, and (iii) `q₀` (`Re` and `Im` = 2 real eqns,
  -- wait: `G'` is real so `G'(q₀) = 0` is 2 real linear conditions if `q₀ ∉ ℝ²` or 1 if `q₀ ∈ ℝ²`;
  -- even simpler: interpolate `G' ∈ ℝ[X, Y]` if `q₀` is real, or `G' ∈ ℂ[X, Y]`?
  -- Wait: `orbit_weighted_zeros_in_chart_gen` needs `G' : MvPolynomial (Fin 2) ℝ`!
  -- If `q₀` is non-real, `G'(q₀) = 0` ALSO implies `G'(conj q₀) = 0` — TWO singular points!
  -- So `M + (d - 3) + 2 = M + d - 1 = d(d-1)/2`! Wait: `M + (d - 3) + 2 = M + d - 1` is NOT
  -- `< d(d-1)/2 = M + d - 1`!
  -- AHA! If `q₀` is non-real, we only need `d - 4` extra points instead of `d - 3`, because BOTH
  -- `q₀` and `conj q₀` are distinct singular points of `F'_ℂ`, contributing `2 + 2 = 4`!
  -- Let's split on `q₀.1.im = 0 ∧ q₀.2.im = 0` vs `q₀.1.im ≠ 0 ∨ q₀.2.im ≠ 0`!
  by_cases hq₀_real : q₀.1.im = 0 ∧ q₀.2.im = 0
  · -- `q₀` is real: 1 real linear condition `G'(q₀.1.re, q₀.2.re) = 0` + `M` + `d - 3` = `M + d - 2 < M + d - 1`!
    let eE : Fin (d - 3) ≃ E_extra := (Fintype.equivFinOfCardEq (by simp [hE_card])).symm
    let pts : Fin (M + (d - 3) + 1) → ℝ × ℝ := fun idx ↦
      if h1 : idx.1 < M then Φ (γ ⟨idx.1, by omega⟩ 0)
      else if h2 : idx.1 < M + (d - 3) then (eE ⟨idx.1 - M, by omega⟩).1
      else (q₀.1.re, q₀.2.re)
    have hdim : M + (d - 3) + 1 < (d - 2 + 1) * (d - 2 + 2) / 2 := by
      have h1 : (d - 2 + 1) * (d - 2 + 2) = d * (d - 1) := by
        have : d - 2 + 1 = d - 1 := by omega
        have : d - 2 + 2 = d := by omega
        rw [‹d - 2 + 1 = d - 1›, ‹d - 2 + 2 = d›]; ring
      rw [h1]; omega
    obtain ⟨G', hG'_ne, hG'_deg, hG'_van⟩ := exists_nonzero_poly_vanishing (d - 2) pts hdim
    have hG'_base : ∀ i : Fin M,
        let D := 1 + α * (γ ⟨i.1, by omega⟩ 0).1 + β * (γ ⟨i.1, by omega⟩ 0).2
        MvPolynomial.eval ![(γ ⟨i.1, by omega⟩ 0).1 / D, (γ ⟨i.1, by omega⟩ 0).2 / D] G' = 0 := by
      intro i
      have := hG'_van ⟨i.1, by omega⟩
      simpa [pts, i.2, Φ] using this
    obtain ⟨S_orb, T_orb, hTsubS, hS_mem, hS_FG, hT_J, hST_card⟩ :=
      orbit_weighted_zeros_in_chart_gen X (by omega : 2 ≤ d) (by omega : d - 2 < d)
        (by omega : 0 < M) hF_irr rfl (fun i : Fin M ↦ T ⟨i.1, by omega⟩)
        (fun i : Fin M ↦ γ ⟨i.1, by omega⟩) (fun i ↦ hper ⟨i.1, by omega⟩)
        (fun i t ↦ hon ⟨i.1, by omega⟩ t)
        (fun i j hij ↦ hdisj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h ↦ hij (Fin.ext (congr_arg Fin.val h))))
        α β (fun i t ↦ hD_pos ⟨i.1, by omega⟩ t) G' hG'_ne hG'_deg hG'_base
    -- Lift to `ℂ`: `S_all = S_orb.image ofReal ∪ E_extra.image ofReal ∪ {q₀}`,
    -- `T_all = T_orb.image ofReal ∪ {q₀}`.
    let toC : ℝ × ℝ → ℂ × ℂ := fun p ↦ ((p.1 : ℂ), (p.2 : ℂ))
    have htoC_inj : Function.Injective toC := fun p₁ p₂ h ↦
      Prod.ext (Complex.ofReal_injective (congr_arg Prod.fst h))
        (Complex.ofReal_injective (congr_arg Prod.snd h))
    have hq₀_eq_real : toC (q₀.1.re, q₀.2.re) = q₀ :=
      Prod.ext (Complex.ext rfl (by simp [hq₀_real.1])) (Complex.ext rfl (by simp [hq₀_real.2]))
    have hG'C_q₀ : MvPolynomial.eval ![q₀.1, q₀.2] (G'.map (algebraMap ℝ ℂ)) = 0 := by
      have h0 := hG'_van ⟨M + (d - 3), by omega⟩
      have hpts : pts ⟨M + (d - 3), by omega⟩ = (q₀.1.re, q₀.2.re) := by
        simp [pts]
      rw [hpts] at h0
      have h1 : q₀.1 = (q₀.1.re : ℂ) := (Complex.ext rfl (by simp [hq₀_real.1])).symm
      have h2 : q₀.2 = (q₀.2.re : ℂ) := (Complex.ext rfl (by simp [hq₀_real.2])).symm
      rw [h1, h2]
      have : MvPolynomial.eval ![(q₀.1.re : ℂ), (q₀.2.re : ℂ)] (G'.map (algebraMap ℝ ℂ)) =
          ((MvPolynomial.eval ![q₀.1.re, q₀.2.re] G' : ℝ) : ℂ) := by
        rw [MvPolynomial.eval_map]; congr 1; ext j; fin_cases j <;> rfl
      rw [this, h0, Complex.ofReal_zero]
    let S_C : Finset (ℂ × ℂ) := insert q₀ (S_orb.image toC ∪ E_extra.image toC)
    let T_C : Finset (ℂ × ℂ) := insert q₀ (T_orb.image toC)
    have hSE_disj : Disjoint (S_orb.image toC) (E_extra.image toC) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, heq⟩
      have hp_eq := htoC_inj heq
      subst hp_eq
      rcases hS_mem p₂ hp₁ with ⟨i, t, rfl⟩
      exact hE_not_orb _ hp₂ i t rfl
    have hq₀_not_S : q₀ ∉ S_orb.image toC := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hp, heq⟩
      rcases hS_mem p hp with ⟨i, t, rfl⟩
      exact hΦ_ne_q₀ _ (hD_pos ⟨i.1, by omega⟩ t) heq
    have hq₀_not_E : q₀ ∉ E_extra.image toC := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hp, heq⟩
      exact hE_not_q₀ p hp heq
    have hq₀_not_T : q₀ ∉ T_orb.image toC := fun h ↦
      hq₀_not_S (Finset.image_subset_image hTsubS h)
    have hG'C_ne : G'.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦ hG'_ne (by
      ext e; have := congr_arg (fun q ↦ q.coeff e) h0
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      exact Complex.ofReal_eq_zero.mp this)
    have hG'C_deg : (G'.map (algebraMap ℝ ℂ)).totalDegree ≤ d - 2 :=
      le_trans (MvPolynomial.totalDegree_map_le _ _) hG'_deg
    have hG'C_ndvd : ¬ (F'_ℂ ∣ G'.map (algebraMap ℝ ℂ)) := by
      rintro ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hG'C_ne (by rw [hQ, h0, mul_zero])
      have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hF'C_irr.ne_zero hQ_ne
      rw [← hQ, hF'C_deg] at hdeg; omega
    have hG'C_deg1 : 1 ≤ (G'.map (algebraMap ℝ ℂ)).totalDegree := by
      by_contra h0
      obtain ⟨c, hc⟩ := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
      have h0' := hG'C_q₀
      rw [hc, MvPolynomial.eval_C] at h0'
      exact hG'C_ne (by rw [hc, h0', map_zero])
    have hbez := bezout_weighted_count_le hF'C_irr hG'C_ne hG'C_ndvd (by omega) hG'C_deg1 S_C T_C
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.image_subset_image hTsubS hz)))
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨hq₀_sing.1, hG'C_q₀⟩
        · rcases Finset.mem_union.mp hz with hz | hz
          · rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
            have h1 := hS_FG p hp
            constructor
            · have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] F'_ℂ =
                  ((MvPolynomial.eval ![p.1, p.2] F' : ℝ) : ℂ) := by
                rw [MvPolynomial.eval_map]; congr 1; ext j; fin_cases j <;> rfl
              rw [this, h1.1, Complex.ofReal_zero]
            · have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] (G'.map (algebraMap ℝ ℂ)) =
                  ((MvPolynomial.eval ![p.1, p.2] G' : ℝ) : ℂ) := by
                rw [MvPolynomial.eval_map]; congr 1; ext j; fin_cases j <;> rfl
              rw [this, h1.2, Complex.ofReal_zero]
          · rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
            have hG_p : MvPolynomial.eval ![p.1, p.2] G' = 0 := by
              let idx : Fin (d - 3) := eE.symm ⟨p, hp⟩
              have h0 := hG'_van ⟨M + idx.1, by omega⟩
              have hpts : pts ⟨M + idx.1, by omega⟩ = p := by
                have hnot : ¬ (M + idx.1 < M) := by omega
                have hlt : M + idx.1 < M + (d - 3) := by omega
                simp only [pts, hnot, ↓reduceDIte, hlt, Nat.add_sub_cancel_left]
                exact congr_arg Subtype.val (eE.apply_symm_apply ⟨p, hp⟩)
              rw [hpts] at h0; exact h0
            constructor
            · have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] F'_ℂ =
                  ((MvPolynomial.eval ![p.1, p.2] F' : ℝ) : ℂ) := by
                rw [MvPolynomial.eval_map]; congr 1; ext j; fin_cases j <;> rfl
              rw [this, hE_van p hp, Complex.ofReal_zero]
            · have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] (G'.map (algebraMap ℝ ℂ)) =
                  ((MvPolynomial.eval ![p.1, p.2] G' : ℝ) : ℂ) := by
                rw [MvPolynomial.eval_map]; congr 1; ext j; fin_cases j <;> rfl
              rw [this, hG_p, Complex.ofReal_zero])
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [hq₀_sing.2.1, hq₀_sing.2.2]
        · rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
          have hJ := hT_J p hp
          have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)]
              (MvPolynomial.pderiv 0 F'_ℂ * MvPolynomial.pderiv 1 (G'.map (algebraMap ℝ ℂ)) -
               MvPolynomial.pderiv 1 F'_ℂ * MvPolynomial.pderiv 0 (G'.map (algebraMap ℝ ℂ))) =
              ((MvPolynomial.eval ![p.1, p.2]
                (MvPolynomial.pderiv 0 F' * MvPolynomial.pderiv 1 G' -
                 MvPolynomial.pderiv 1 F' * MvPolynomial.pderiv 0 G') : ℝ) : ℂ) := by
            simp only [F'_ℂ, ← MvPolynomial.pderiv_map, ← map_mul, ← map_sub, MvPolynomial.eval_map]
            congr 1; ext j; fin_cases j <;> rfl
          rw [this, hJ, Complex.ofReal_zero])
    have hSC_card : S_C.card = S_orb.card + (d - 3) + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [hq₀_not_S, hq₀_not_E]),
        Finset.card_union_of_disjoint hSE_disj,
        Finset.card_image_of_injective _ htoC_inj,
        Finset.card_image_of_injective _ htoC_inj, hE_card]
    have hTC_card : T_C.card = T_orb.card + 1 := by
      rw [Finset.card_insert_of_notMem hq₀_not_T, Finset.card_image_of_injective _ htoC_inj]
    rw [hSC_card, hTC_card, hF'C_deg] at hbez
    have hbd : d * (G'.map (algebraMap ℝ ℂ)).totalDegree ≤ d * (d - 2) :=
      Nat.mul_le_mul_left d hG'C_deg
    have hmul : (d - 1) * (d - 2) + (d - 3) + 2 = d * (d - 2) + 1 := by
      have : d = (d - 3) + 3 := by omega
      have : d - 1 = (d - 3) + 2 := by omega
      have : d - 2 = (d - 3) + 1 := by omega
      nlinarith
    omega
  · -- `q₀` is non-real (`q₀.1.im ≠ 0 ∨ q₀.2.im ≠ 0`): BOTH `q₀` and `conj q₀` are distinct
    -- singular points of `F'_ℂ`! Drop 1 extra point (use `d - 4` extra points) and impose
    -- `Re(G'(q₀)) = 0` and `Im(G'(q₀)) = 0` (`M + (d - 4) + 2 = M + d - 2 < M + d - 1`).
    have hq₀_ne_conj : q₀ ≠ (starRingEnd ℂ q₀.1, starRingEnd ℂ q₀.2) := by
      intro heq
      apply hq₀_real
      have h1 : q₀.1.im = -q₀.1.im := by
        simpa using congr_arg (fun z : ℂ × ℂ ↦ z.1.im) heq
      have h2 : q₀.2.im = -q₀.2.im := by
        simpa using congr_arg (fun z : ℂ × ℂ ↦ z.2.im) heq
      exact ⟨by linarith, by linarith⟩
    -- Take a subset `E_sub ⊆ E_extra` of size `d - 4`.
    have hE_ge : d - 4 ≤ E_extra.card := by omega
    obtain ⟨E_sub, hEsub_sub, hEsub_card⟩ := Finset.exists_subset_card_eq hE_ge
    let eE : Fin (d - 4) ≃ E_sub := (Fintype.equivFinOfCardEq (by simp [hEsub_card])).symm
    -- Build the `ℝ`-linear map `L : {G' | deg ≤ d-2} → (Fin (M + (d - 4) + 2) → ℝ)`.
    let V := polyDegLE ℝ (d - 2)
    have hdimV : Module.finrank ℝ V = d * (d - 1) / 2 := by
      have h1 := finrank_polyDegLE ℝ (d - 2)
      have h2 : (d - 2 + 1) * (d - 2 + 2) = d * (d - 1) := by
        have : d - 2 + 1 = d - 1 := by omega
        have : d - 2 + 2 = d := by omega
        rw [‹d - 2 + 1 = d - 1›, ‹d - 2 + 2 = d›]; ring
      rw [h2] at h1; exact h1
    let evalFun : V →ₗ[ℝ] (Fin (M + (d - 4) + 2) → ℝ) :=
      { toFun := fun g idx ↦
          if h1 : idx.1 < M then
            MvPolynomial.eval ![(Φ (γ ⟨idx.1, by omega⟩ 0)).1, (Φ (γ ⟨idx.1, by omega⟩ 0)).2] g.1
          else if h2 : idx.1 < M + (d - 4) then
            MvPolynomial.eval ![(eE ⟨idx.1 - M, by omega⟩).1.1, (eE ⟨idx.1 - M, by omega⟩).1.2] g.1
          else if idx.1 = M + (d - 4) then
            (MvPolynomial.eval ![q₀.1, q₀.2] (g.1.map (algebraMap ℝ ℂ))).re
          else
            (MvPolynomial.eval ![q₀.1, q₀.2] (g.1.map (algebraMap ℝ ℂ))).im
        map_add' := fun g₁ g₂ ↦ by
          ext idx; dsimp only [Pi.add_apply]; split_ifs <;> simp [map_add]
        map_smul' := fun r g ↦ by
          ext idx; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
          split_ifs
          · simp [MvPolynomial.eval_smul]
          · simp [MvPolynomial.eval_smul]
          · simp [MvPolynomial.map_smul, MvPolynomial.eval_smul]
          · simp [MvPolynomial.map_smul, MvPolynomial.eval_smul] }
    have hlt_dim : Module.finrank ℝ (Fin (M + (d - 4) + 2) → ℝ) < Module.finrank ℝ V := by
      rw [Module.finrank_pi_fintype, Fintype.card_fin, hdimV]
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      omega
    have hker_ne : LinearMap.ker evalFun ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective evalFun := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    obtain ⟨⟨G', hG'_mem⟩, hG'_ker, hG'_ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hG'_ne : G' ≠ 0 := fun h0 ↦ hG'_ne_sub (Subtype.ext h0)
    have hG'_deg : G'.totalDegree ≤ d - 2 := hG'_mem
    have hG'_eval0 : ∀ idx, evalFun ⟨G', hG'_mem⟩ idx = 0 := fun idx ↦
      congr_fun (LinearMap.mem_ker.mp hG'_ker) idx
    have hG'_base : ∀ i : Fin M,
        let D := 1 + α * (γ ⟨i.1, by omega⟩ 0).1 + β * (γ ⟨i.1, by omega⟩ 0).2
        MvPolynomial.eval ![(γ ⟨i.1, by omega⟩ 0).1 / D, (γ ⟨i.1, by omega⟩ 0).2 / D] G' = 0 := by
      intro i
      have := hG'_eval0 ⟨i.1, by omega⟩
      simpa [evalFun, i.2, Φ] using this
    obtain ⟨S_orb, T_orb, hTsubS, hS_mem, hS_FG, hT_J, hST_card⟩ :=
      orbit_weighted_zeros_in_chart_gen X (by omega : 2 ≤ d) (by omega : d - 2 < d)
        (by omega : 0 < M) hF_irr rfl (fun i : Fin M ↦ T ⟨i.1, by omega⟩)
        (fun i : Fin M ↦ γ ⟨i.1, by omega⟩) (fun i ↦ hper ⟨i.1, by omega⟩)
        (fun i t ↦ hon ⟨i.1, by omega⟩ t)
        (fun i j hij ↦ hdisj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h ↦ hij (Fin.ext (congr_arg Fin.val h))))
        α β (fun i t ↦ hD_pos ⟨i.1, by omega⟩ t) G' hG'_ne hG'_deg hG'_base
    set q₁ : ℂ × ℂ := (starRingEnd ℂ q₀.1, starRingEnd ℂ q₀.2)
    have hG'C_q₀ : MvPolynomial.eval ![q₀.1, q₀.2] (G'.map (algebraMap ℝ ℂ)) = 0 := by
      have hre := hG'_eval0 ⟨M + (d - 4), by omega⟩
      have him := hG'_eval0 ⟨M + (d - 4) + 1, by omega⟩
      have hnot1 : ¬ (M + (d - 4) < M) := by omega
      have hnot2 : ¬ (M + (d - 4) < M + (d - 4)) := by omega
      have hnot3 : ¬ (M + (d - 4) + 1 < M) := by omega
      have hnot4 : ¬ (M + (d - 4) + 1 < M + (d - 4)) := by omega
      have hnot5 : ¬ (M + (d - 4) + 1 = M + (d - 4)) := by omega
      simp only [evalFun, LinearMap.coe_mk, AddHom.coe_mk, hnot1, hnot2, ↓reduceDIte, ↓reduceIte] at hre
      simp only [evalFun, LinearMap.coe_mk, AddHom.coe_mk, hnot3, hnot4, hnot5, ↓reduceDIte, ↓reduceIte] at him
      exact Complex.ext (by simpa using hre) (by simpa using him)
    have hconj_eval : ∀ (P : MvPolynomial (Fin 2) ℝ),
        MvPolynomial.eval ![q₁.1, q₁.2] (P.map (algebraMap ℝ ℂ)) =
        starRingEnd ℂ (MvPolynomial.eval ![q₀.1, q₀.2] (P.map (algebraMap ℝ ℂ))) := by
      intro P
      rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
      simp only [MvPolynomial.eval₂_eq']
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, map_prod]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_pow]; fin_cases j <;> rfl
    have hG'C_q₁ : MvPolynomial.eval ![q₁.1, q₁.2] (G'.map (algebraMap ℝ ℂ)) = 0 := by
      rw [hconj_eval G', hG'C_q₀, map_zero]
    have hq₁_sing : MvPolynomial.eval ![q₁.1, q₁.2] F'_ℂ = 0 ∧
        MvPolynomial.eval ![q₁.1, q₁.2] (MvPolynomial.pderiv 0 F'_ℂ) = 0 ∧
        MvPolynomial.eval ![q₁.1, q₁.2] (MvPolynomial.pderiv 1 F'_ℂ) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hconj_eval F', hq₀_sing.1, map_zero]
      · rw [show MvPolynomial.pderiv 0 F'_ℂ = (MvPolynomial.pderiv 0 F').map (algebraMap ℝ ℂ) by
            rw [MvPolynomial.pderiv_map], hconj_eval, ← MvPolynomial.pderiv_map, hq₀_sing.2.1, map_zero]
      · rw [show MvPolynomial.pderiv 1 F'_ℂ = (MvPolynomial.pderiv 1 F').map (algebraMap ℝ ℂ) by
            rw [MvPolynomial.pderiv_map], hconj_eval, ← MvPolynomial.pderiv_map, hq₀_sing.2.2, map_zero]
    let toC : ℝ × ℝ → ℂ × ℂ := fun p ↦ ((p.1 : ℂ), (p.2 : ℂ))
    have htoC_inj : Function.Injective toC := fun p₁ p₂ h ↦
      Prod.ext (Complex.ofReal_injective (congr_arg Prod.fst h))
        (Complex.ofReal_injective (congr_arg Prod.snd h))
    have hq_not_real : ∀ p : ℝ × ℝ, toC p ≠ q₀ ∧ toC p ≠ q₁ := by
      intro p
      constructor
      · intro heq; apply hq₀_real
        exact ⟨by simpa using (congr_arg (fun z : ℂ × ℂ ↦ z.1.im) heq).symm,
               by simpa using (congr_arg (fun z : ℂ × ℂ ↦ z.2.im) heq).symm⟩
      · intro heq; apply hq₀_real
        have h1 : -q₀.1.im = 0 := by simpa [q₁] using (congr_arg (fun z : ℂ × ℂ ↦ z.1.im) heq).symm
        have h2 : -q₀.2.im = 0 := by simpa [q₁] using (congr_arg (fun z : ℂ × ℂ ↦ z.2.im) heq).symm
        exact ⟨by linarith, by linarith⟩
    let S_C : Finset (ℂ × ℂ) := insert q₀ (insert q₁ (S_orb.image toC ∪ E_sub.image toC))
    let T_C : Finset (ℂ × ℂ) := insert q₀ (insert q₁ (T_orb.image toC))
    have hSE_disj : Disjoint (S_orb.image toC) (E_sub.image toC) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, heq⟩
      have hp_eq := htoC_inj heq
      subst hp_eq
      rcases hS_mem p₂ hp₁ with ⟨i, t, rfl⟩
      exact hE_not_orb _ (hEsub_sub hp₂) i t rfl
    have hG'C_ne : G'.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦ hG'_ne (by
      ext e; have := congr_arg (fun q ↦ q.coeff e) h0
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      exact Complex.ofReal_eq_zero.mp this)
    have hG'C_deg : (G'.map (algebraMap ℝ ℂ)).totalDegree ≤ d - 2 :=
      le_trans (MvPolynomial.totalDegree_map_le _ _) hG'_deg
    have hG'C_ndvd : ¬ (F'_ℂ ∣ G'.map (algebraMap ℝ ℂ)) := by
      rintro ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hG'C_ne (by rw [hQ, h0, mul_zero])
      have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hF'C_irr.ne_zero hQ_ne
      rw [← hQ, hF'C_deg] at hdeg; omega
    have hG'C_deg1 : 1 ≤ (G'.map (algebraMap ℝ ℂ)).totalDegree := by
      by_contra h0
      obtain ⟨c, hc⟩ := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
      have h0' := hG'C_q₀
      rw [hc, MvPolynomial.eval_C] at h0'
      exact hG'C_ne (by rw [hc, h0', map_zero])
    have hbez := bezout_weighted_count_le hF'C_irr hG'C_ne hG'C_ndvd (by omega) hG'C_deg1 S_C T_C
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.image_subset_image hTsubS hz))))
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨hq₀_sing.1, hG'C_q₀⟩
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact ⟨hq₁_sing.1, hG'C_q₁⟩
          · rcases Finset.mem_union.mp hz with hz | hz
            · rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
              have h1 := hS_FG p hp
              constructor
              · have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] F'_ℂ =
                    ((MvPolynomial.eval ![p.1, p.2] F' : ℝ) : ℂ) := by
                  rw [MvPolynomial.eval_map]; congr 1; ext j; fin_cases j <;> rfl
                rw [this, h1.1, Complex.ofReal_zero]
              · have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] (G'.map (algebraMap ℝ ℂ)) =
                    ((MvPolynomial.eval ![p.1, p.2] G' : ℝ) : ℂ) := by
                  rw [MvPolynomial.eval_map]; congr 1; ext j; fin_cases j <;> rfl
                rw [this, h1.2, Complex.ofReal_zero]
            · rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
              have hG_p : MvPolynomial.eval ![p.1, p.2] G' = 0 := by
                let idx : Fin (d - 4) := eE.symm ⟨p, hp⟩
                have h0 := hG'_eval0 ⟨M + idx.1, by omega⟩
                have hnot : ¬ (M + idx.1 < M) := by omega
                have hlt : M + idx.1 < M + (d - 4) := by omega
                simp only [evalFun, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte, hlt,
                  Nat.add_sub_cancel_left] at h0
                have hpt : (eE idx).1 = p := congr_arg Subtype.val (eE.apply_symm_apply ⟨p, hp⟩)
                simpa [idx, hpt] using h0
              constructor
              · have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] F'_ℂ =
                    ((MvPolynomial.eval ![p.1, p.2] F' : ℝ) : ℂ) := by
                  rw [MvPolynomial.eval_map]; congr 1; ext j; fin_cases j <;> rfl
                rw [this, hE_van p (hEsub_sub hp), Complex.ofReal_zero]
              · have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] (G'.map (algebraMap ℝ ℂ)) =
                    ((MvPolynomial.eval ![p.1, p.2] G' : ℝ) : ℂ) := by
                  rw [MvPolynomial.eval_map]; congr 1; ext j; fin_cases j <;> rfl
                rw [this, hG_p, Complex.ofReal_zero])
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [hq₀_sing.2.1, hq₀_sing.2.2]
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · simp [hq₁_sing.2.1, hq₁_sing.2.2]
          · rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
            have hJ := hT_J p hp
            have : MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)]
                (MvPolynomial.pderiv 0 F'_ℂ * MvPolynomial.pderiv 1 (G'.map (algebraMap ℝ ℂ)) -
                 MvPolynomial.pderiv 1 F'_ℂ * MvPolynomial.pderiv 0 (G'.map (algebraMap ℝ ℂ))) =
                ((MvPolynomial.eval ![p.1, p.2]
                  (MvPolynomial.pderiv 0 F' * MvPolynomial.pderiv 1 G' -
                   MvPolynomial.pderiv 1 F' * MvPolynomial.pderiv 0 G') : ℝ) : ℂ) := by
              simp only [F'_ℂ, ← MvPolynomial.pderiv_map, ← map_mul, ← map_sub, MvPolynomial.eval_map]
              congr 1; ext j; fin_cases j <;> rfl
            rw [this, hJ, Complex.ofReal_zero])
    have hq₀_not_union : q₀ ∉ S_orb.image toC ∪ E_sub.image toC := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun p _ ↦ (hq_not_real p).1, fun p _ ↦ (hq_not_real p).1⟩
    have hq₁_not_union : q₁ ∉ S_orb.image toC ∪ E_sub.image toC := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun p _ ↦ (hq_not_real p).2, fun p _ ↦ (hq_not_real p).2⟩
    have hq₀_not_T : q₀ ∉ T_orb.image toC := by
      simp only [Finset.mem_image, not_exists, not_and]; exact fun p _ ↦ (hq_not_real p).1
    have hq₁_not_T : q₁ ∉ T_orb.image toC := by
      simp only [Finset.mem_image, not_exists, not_and]; exact fun p _ ↦ (hq_not_real p).2
    have hSC_card : S_C.card = S_orb.card + (d - 4) + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hq₀_ne_conj, hq₀_not_union]),
        Finset.card_insert_of_notMem hq₁_not_union,
        Finset.card_union_of_disjoint hSE_disj,
        Finset.card_image_of_injective _ htoC_inj,
        Finset.card_image_of_injective _ htoC_inj, hEsub_card]
    have hTC_card : T_C.card = T_orb.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hq₀_ne_conj, hq₀_not_T]),
        Finset.card_insert_of_notMem hq₁_not_T,
        Finset.card_image_of_injective _ htoC_inj]
    rw [hSC_card, hTC_card, hF'C_deg] at hbez
    have hbd : d * (G'.map (algebraMap ℝ ℂ)).totalDegree ≤ d * (d - 2) :=
      Nat.mul_le_mul_left d hG'C_deg
    have hmul : (d - 1) * (d - 2) + (d - 4) + 4 = d * (d - 2) + 2 := by
      have : d = (d - 4) + 4 := by omega
      have : d - 1 = (d - 4) + 3 := by omega
      have : d - 2 = (d - 4) + 2 := by omega
      nlinarith
    omega

/-! ## 5. Main Theorem 1.4(1): `r ≢ 0` Upper Bounds -/

/-- **Theorem 1.4(1) (Full Unconditional Proof)**:
Every real planar polynomial vector field `X` of foliation degree `m ≥ 1` of the form (1.3)
with `r ≢ 0` whose saturated projective foliation `ω` of degree `m` has only non-dicritical
invariant algebraic curves admits finitely many algebraic limit cycles, and at most
`rNonZeroBound m` of them. -/
theorem theorem_1_4_part1_full {m : ℕ} (hm : 1 ≤ m)
    (X : PlanarPolyVF) (ω : HomogOneForm m)
    (_h13 : X.IsForm13Nonzero m)
    (hind : X.InducesSaturatedFoliation m m ω)
    (hnd_all : ∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
      ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) :
    X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard ≤ rNonZeroBound m := by
  classical
  refine finite_and_ncard_le_of_inj_bound fun N Γ hΓ_mem hΓ_inj ↦ ?_
  by_cases hN0 : N = 0
  · omega
  have hN_pos : 0 < N := by omega
  have hex_orb : ∀ a : Fin N, ∃ T γ, X.IsAlgebraicLimitCycle T γ ∧ Γ a = Set.range γ := fun a ↦
    hΓ_mem a
  choose T γ halc hΓ_eq using hex_orb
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
  have hR_na : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ¬ Associated (f a) (f b) := by
    intro a ha b hb hab hassoc
    rcases Finset.mem_image.mp ha with ⟨a₀, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b₀, _, rfl⟩
    have h1 : Associated (f a₀) (f b₀) :=
      (hrep_assoc a₀).trans (hassoc.trans (hrep_assoc b₀).symm)
    exact hab ((hrep_eq a₀ b₀).mp h1)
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
  set D : ℕ := ∑ a ∈ R, (f a).totalDegree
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
  have hN_le_sum : N ≤ ∑ a ∈ R, hBound (f a).totalDegree := by
    rw [hpart]; exact Finset.sum_le_sum hfiber_le
  have hN_le_hD : N ≤ hBound D := by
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
    exact le_trans hN_le_sum hsup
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
    obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr
      (MvPolynomial.support_eq_empty.not.mpr (hf_irr a).ne_zero)
    have hce₀ : (f a).coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
    have hcoeff := congr_arg (fun q ↦ q.coeff e₀) hde
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_mul_C] at hcoeff
    have hcim : c.im = 0 := by
      have him := congr_arg Complex.im hcoeff
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at him
      exact (mul_eq_zero.mp him).resolve_left hce₀
    have hc_eq : (c.re : ℂ) = c := Complex.ext rfl (by simp [hcim])
    have hcre_ne : c.re ≠ 0 := fun h0 ↦ hc (by rw [← hc_eq, h0, Complex.ofReal_zero])
    have hreal : f a * MvPolynomial.C c.re = f b := by
      ext e
      have hce_e := congr_arg (fun q ↦ q.coeff e) hde
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_mul_C] at hce_e
      rw [← hc_eq, ← Complex.ofReal_mul] at hce_e
      simpa [MvPolynomial.coeff_mul_C] using Complex.ofReal_injective hce_e
    exact hR_na a ha b hb hab ⟨Units.mk0 (MvPolynomial.C c.re) (by simp [hcre_ne]), hreal⟩
  have hF_real : ∀ a ∈ R, IsRealUpToScalar (F_fam a) := fun a _ ↦
    ⟨1, one_ne_zero, by simp [F_fam, conjPoly3_homogenizeC]⟩
  -- Product `F_aff = ∏_{a ∈ R} F_fam a`.
  let F_aff : MvPolynomial (Fin 3) ℂ := ∏ a ∈ R, F_fam a
  have hFaff_hom : F_aff.IsHomogeneous D :=
    MvPolynomial.IsHomogeneous.prod R F_fam (fun a ↦ (f a).totalDegree) hF_hom
  have hFaff_sqf : Squarefree F_aff := squarefree_finset_prod_of_irred hF_irr hF_na
  have hFaff_ne : F_aff ≠ 0 := hFaff_sqf.ne_zero
  have hFaff_inv : ω.IsInvariantCurve F_aff := isInvariantCurve_finset_prod hF_inv
  have hFaff_nd : ω.IsNonDicriticalCurve F_aff :=
    hnd_all F_aff D hFaff_hom hFaff_ne hFaff_sqf hFaff_inv
  -- Carnicer's degree bound: `D ≤ m + 2`.
  have hD_le : D ≤ m + 2 := carnicer_degree_bound ω hind.1 F_aff hFaff_hom hFaff_nd
  -- Case 1: `D ≤ m`.
  by_cases hDm : D ≤ m
  · have hmono : ∀ a b : ℕ, a ≤ b → hBound a ≤ hBound b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step k _ ih => exact le_trans ih (lemma_2_4_hBound_mono_superadd.1 k)
    exact le_trans hN_le_hD (le_trans (hmono D m hDm) (hBound_le_rNonZeroBound_s6 hm))
  -- Case 2: `D = m + 2` — impossible by Theorem 1.1 + Proposition 4.1!
  by_cases hDm2 : D = m + 2
  · exfalso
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
      (theorem_1_1_logarithmic_rigidity_full hm ω hind.1 F_aff (hDm2 ▸ hFaff_hom) hFaff_nd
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
  -- Case 3: `D = m + 1`.
  have hDm1 : D = m + 1 := by omega
  have hR_nonempty : R.Nonempty := ⟨rep ⟨0, hN_pos⟩, Finset.mem_image_of_mem rep (Finset.mem_univ _)⟩
  by_cases hR2 : 2 ≤ R.card
  · -- Subcase 3a: At least 2 distinct irreducible curves — apply `hBound_add_le_rNonZeroBound_s6`!
    obtain ⟨a₀, ha₀⟩ := hR_nonempty
    let R' := R.erase a₀
    have hR'_ne : R'.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha₀]; omega
    set dA := (f a₀).totalDegree
    set dB := ∑ b ∈ R', (f b).totalDegree
    have hdA_pos : 1 ≤ dA := hf_deg a₀
    have hdB_pos : 1 ≤ dB := by
      obtain ⟨b₀, hb₀⟩ := hR'_ne
      exact le_trans (hf_deg b₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb₀)
    have hdAB : dA + dB = m + 1 := by
      have hsum := Finset.add_sum_erase R (fun a ↦ (f a).totalDegree) ha₀
      omega
    have hsum_R' : ∑ b ∈ R', hBound (f b).totalDegree ≤ hBound dB := by
      let l : List ℕ := R'.toList.map (fun b ↦ (f b).totalDegree)
      have h1 : (l.map hBound).sum = ∑ b ∈ R', hBound (f b).totalDegree := by
        simp only [l, List.map_map]
        rw [← Finset.sum_toList R' (fun b ↦ hBound (f b).totalDegree)]; rfl
      have h2 : l.sum = dB := by
        simp only [l, dB]
        rw [← Finset.sum_toList R' (fun b ↦ (f b).totalDegree)]
      rw [← h1, ← h2]
      exact lemma_2_4_hBound_mono_superadd.2.2 l
    have hsum_R : ∑ a ∈ R, hBound (f a).totalDegree =
        hBound dA + ∑ b ∈ R', hBound (f b).totalDegree :=
      (Finset.add_sum_erase R (fun a ↦ hBound (f a).totalDegree) ha₀).symm
    exact le_trans hN_le_sum (by
      rw [hsum_R]
      exact le_trans (Nat.add_le_add_left hsum_R' _)
        (hBound_add_le_rNonZeroBound_s6 hm hdA_pos hdB_pos hdAB))
  · -- Subcase 3b: `R.card = 1` — a single irreducible real curve `f a₀` of degree `m + 1`!
    have hR1 : R.card = 1 := by
      have := hR_nonempty.card_pos; omega
    obtain ⟨a₀, hRa₀⟩ := Finset.card_eq_one.mp hR1
    have ha₀_mem : a₀ ∈ R := by rw [hRa₀]; exact Finset.mem_singleton_self a₀
    have hdeg_a₀ : (f a₀).totalDegree = m + 1 := by
      have : D = (f a₀).totalDegree := by simp [D, hRa₀]
      omega
    -- Every orbit `γ b` lies on `{f a₀ = 0}`.
    have hon_all : ∀ b : Fin N, ∀ t : ℝ, MvPolynomial.eval ![(γ b t).1, (γ b t).2] (f a₀) = 0 := by
      intro b t
      have hrep_b : rep b = a₀ := by
        have hmem : rep b ∈ R := Finset.mem_image_of_mem rep (Finset.mem_univ b)
        rw [hRa₀, Finset.mem_singleton] at hmem; exact hmem
      have hassoc : Associated (f b) (f a₀) := by rw [← hrep_b]; exact hrep_assoc b
      rcases hassoc with ⟨u, hu⟩
      rw [← hu, map_mul, hf_on b t, zero_mul]
    have hdist_all : ∀ i j : Fin N, i ≠ j → Set.range (γ i) ≠ Set.range (γ j) := by
      intro i j hij hEq
      have h1 : Γ i = Γ j := by rw [hΓ_eq, hΓ_eq, hEq]
      exact hij (hΓ_inj h1)
    have hF_a₀_nd : ω.IsNonDicriticalCurve (F_fam a₀) := by
      have hEq : F_aff = F_fam a₀ := by simp [F_aff, hRa₀]
      rwa [← hEq]
    have hF_a₀_hom : (F_fam a₀).IsHomogeneous (m + 1) := hdeg_a₀ ▸ hF_hom a₀ ha₀_mem
    have hF_a₀_irr : Irreducible (F_fam a₀) := hF_irr a₀ ha₀_mem
    -- Smoothness check: smooth curves of degree `m + 1` are ruled out by Theorem 1.3(1)!
    by_cases hsm : IsSmoothProjectiveCurve (F_fam a₀)
    · exact absurd hF_a₀_nd (theorem_1_3_part1_full hm ω hind.1 (F_fam a₀) hF_a₀_hom hF_a₀_irr
        (Or.inr hsm))
    -- Otherwise `F_fam a₀` has a projective singular point `p₀ ∈ ℂℙ²`.
    unfold IsSmoothProjectiveCurve at hsm
    push Not at hsm
    obtain ⟨p₀, hp₀_ne, hp₀_0, hp₀_1, hp₀_2⟩ := hsm
    have hp₀_sing : ∀ j : Fin 3, MvPolynomial.eval p₀
        (MvPolynomial.pderiv j (homogPoly3 (f a₀).totalDegree ((f a₀).map (algebraMap ℝ ℂ)))) = 0 := by
      rw [← homogenizeC_eq_homogPoly3]
      intro j; fin_cases j <;> assumption
    have hfa₀_inv : f a₀ ∣ X.P * MvPolynomial.pderiv 0 (f a₀) + X.Q * MvPolynomial.pderiv 1 (f a₀) :=
      ⟨Kf a₀, by rw [mul_comm]; exact hf_inv a₀⟩
    match m with
    | 0 => omega
    | 1 =>
      exact absurd hF_a₀_nd (theorem_1_3_part1_full hm ω hind.1 (F_fam a₀) hF_a₀_hom hF_a₀_irr
        (Or.inl rfl))
    | 2 =>
      -- `hBound 3 = 1 = rNonZeroBound 2`!
      simpa [hDm1, hBound, rNonZeroBound, aVal] using hN_le_hD
    | 3 =>
      -- Singular quartic: apply `singular_quartic_orbit_bound` (`N ≤ 2 = rNonZeroBound 3`)!
      have hnd4 : ω.IsNonDicriticalCurve (homogPoly3 4 ((f a₀).map (algebraMap ℝ ℂ))) := by
        rw [← homogenizeC_eq_homogPoly3, ← hdeg_a₀]; exact hF_a₀_nd
      have hp₀_sing4 : ∀ j : Fin 3, MvPolynomial.eval p₀
          (MvPolynomial.pderiv j (homogPoly3 4 ((f a₀).map (algebraMap ℝ ℂ)))) = 0 := by
        simpa [hdeg_a₀] using hp₀_sing
      have hle2 := singular_quartic_orbit_bound X ω hind.1 (hf_irr a₀) hdeg_a₀ hfa₀_inv hnd4
        p₀ hp₀_ne hp₀_sing4 T γ (fun i ↦ (halc i).1.1) hon_all hdist_all
      simpa [rNonZeroBound] using hle2
    | k + 4 =>
      -- Singular curve of degree `d = k + 5 ≥ 5`: apply `singular_curve_orbit_bound_ge_five_proj`!
      have hle := singular_curve_orbit_bound_ge_five_proj X (hf_irr a₀) (by omega) hfa₀_inv
        p₀ hp₀_ne hp₀_sing T γ (fun i ↦ (halc i).1.1) hon_all hdist_all
      rw [hdeg_a₀] at hle
      have hr : rNonZeroBound (k + 4) = hBound (k + 4 + 1) - 1 := by
        rw [rNonZeroBound_ge_four (by omega)]
        simp only [hBound]
        have h1 : k + 4 + 1 - 1 = k + 4 := by omega
        have h2 : k + 4 + 1 - 2 = k + 3 := by omega
        have h3 : k + 4 - 1 = k + 3 := by omega
        rw [h1, h2, h3]
        have hge : 1 ≤ (k + 4) * (k + 3) / 2 := by
          have : 2 * 1 ≤ (k + 4) * (k + 3) := by nlinarith
          omega
        omega
      rw [hr]; exact hle


end LogarithmicRigidity
