/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4ChristopherGenericCore

/-!
# Section 4: Sharpness of Theorem 1.2 via Christopher's Construction (`m ≥ 2`)

Given any real polynomial `f₀ ∈ ℝ[x, y]` of degree `≤ m` (`m ≥ 2`) carrying `Hnodal m` pairwise
disjoint `SmoothOval`s, perturbs `f₀` via `perturb_harnack_generic` and constructs parameters
`(M, α, β)` so that the Christopher vector field `X = christopherVF f M α β` satisfies:
1. `X.IsStandardDeg m` and `X.InducesSaturatedFoliation m m ω`;
2. Every projective singularity of `ω` is non-dicritical (hence every invariant algebraic curve
   is non-dicritical);
3. `X.algebraicLimitCycleSet.Finite` and `X.algebraicLimitCycleSet.ncard = Hnodal m`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. Christopher Affine Components and Jacobian Determinant -/

noncomputable def christopherPA (fC : MvPolynomial (Fin 2) ℂ) (M β : ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0 + MvPolynomial.C M) * pderiv 0 fC + MvPolynomial.C β * fC

noncomputable def christopherPB (fC : MvPolynomial (Fin 2) ℂ) (M α : ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0 + MvPolynomial.C M) * pderiv 1 fC - MvPolynomial.C α * fC

noncomputable def christopherDetJ (fC : MvPolynomial (Fin 2) ℂ) (M α β x₀ y₀ : ℂ) : ℂ :=
  -(MvPolynomial.eval ![x₀, y₀] (pderiv 0 (christopherPB fC M α))) *
      (MvPolynomial.eval ![x₀, y₀] (pderiv 1 (christopherPA fC M β))) -
    (-(MvPolynomial.eval ![x₀, y₀] (pderiv 1 (christopherPB fC M α)))) *
      (MvPolynomial.eval ![x₀, y₀] (pderiv 0 (christopherPA fC M β)))

lemma christopherDetJ_alpha_zero (fC : MvPolynomial (Fin 2) ℂ) (M β x₀ y₀ : ℂ)
    (hfy : MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) = 0) :
    christopherDetJ fC M 0 β x₀ y₀ =
      (x₀ + M) * ((x₀ + M) * MvPolynomial.eval ![x₀, y₀] (hessianC fC) +
        (1 + β) * MvPolynomial.eval ![x₀, y₀] (pderiv 0 fC) *
          MvPolynomial.eval ![x₀, y₀] (pderiv 1 (pderiv 1 fC))) := by
  have hp0PB : pderiv 0 (christopherPB fC M 0) =
      pderiv 1 fC + (MvPolynomial.X 0 + MvPolynomial.C M) * pderiv 0 (pderiv 1 fC) := by
    simp [christopherPB, Derivation.leibniz, pderiv_X]; ring
  have hp1PB : pderiv 1 (christopherPB fC M 0) =
      (MvPolynomial.X 0 + MvPolynomial.C M) * pderiv 1 (pderiv 1 fC) := by
    simp [christopherPB, Derivation.leibniz, pderiv_X]
  have hp0PA : pderiv 0 (christopherPA fC M β) =
      (MvPolynomial.C (1 + β)) * pderiv 0 fC +
        (MvPolynomial.X 0 + MvPolynomial.C M) * pderiv 0 (pderiv 0 fC) := by
    simp [christopherPA, Derivation.leibniz, pderiv_X, map_add]; ring
  have hp1PA : pderiv 1 (christopherPA fC M β) =
      (MvPolynomial.X 0 + MvPolynomial.C M) * pderiv 1 (pderiv 0 fC) +
        MvPolynomial.C β * pderiv 1 fC := by
    simp [christopherPA, Derivation.leibniz, pderiv_X]
  have hcomm : pderiv 1 (pderiv 0 fC) = pderiv 0 (pderiv 1 fC) := pderiv_comm 1 0 fC
  unfold christopherDetJ hessianC
  rw [hp0PB, hp1PB, hp0PA, hp1PA, hcomm]
  simp only [map_add, map_mul, map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, hfy, zero_add, mul_zero, add_zero]
  ring

lemma continuous_eval_mv2C (P : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun p : ℂ × ℂ ↦ MvPolynomial.eval ![p.1, p.2] P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
      exact hp.mul continuous_fst
    · simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.head_cons]
      exact hp.mul continuous_snd

lemma continuous_eval_mv3C_Z0 (P : MvPolynomial (Fin 3) ℂ) :
    Continuous (fun p : ℂ × ℂ ↦ MvPolynomial.eval ![p.1, p.2, 0] P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
      exact hp.mul continuous_fst
    · simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.head_cons]
      exact hp.mul continuous_snd
    · have h0 : (fun p_1 : ℂ × ℂ ↦ MvPolynomial.eval ![p_1.1, p_1.2, 0] (p * MvPolynomial.X (2 : Fin 3))) =
          fun _ ↦ (0 : ℂ) := by
        ext p_1; simp
      simpa using (h0 ▸ (continuous_const : Continuous (fun _ : ℂ × ℂ ↦ (0 : ℂ))))

/-! ## 2. Uniform Asymptotic Bound & Non-Escape to `L_∞` -/

/-- For any `g : MvPolynomial (Fin 2) ℝ` with `g.totalDegree ≤ d`, the normalized difference
`g(R u, R v) / R^d - (homogenizeC d g)(u, v, 0)` is bounded by `C / R` on `max ‖u‖ ‖v‖ = 1`
for all `R ≥ 1`. -/
lemma norm_scaled_sub_homog_le {d : ℕ} (g : MvPolynomial (Fin 2) ℝ) (hg : g.totalDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ u v : ℂ, max ‖u‖ ‖v‖ ≤ 1 →
      ‖MvPolynomial.eval ![(R : ℂ) * u, (R : ℂ) * v] (liftRtoC2 g) / (R : ℂ) ^ d -
        MvPolynomial.eval ![u, v, 0] (homogenizeC d g)‖ ≤ C / R := by
  let C : ℝ := ∑ e ∈ g.support, ‖((g.coeff e : ℝ) : ℂ)‖
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun R hR u v huv ↦ ?_⟩
  have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
  have hu : ‖u‖ ≤ 1 := le_trans (le_max_left _ _) huv
  have hv : ‖v‖ ≤ 1 := le_trans (le_max_right _ _) huv
  have hdiff :
      MvPolynomial.eval ![(R : ℂ) * u, (R : ℂ) * v] (liftRtoC2 g) / (R : ℂ) ^ d -
        MvPolynomial.eval ![u, v, 0] (homogenizeC d g) =
      ∑ e ∈ g.support,
        if e 0 + e 1 = d then 0
        else ((g.coeff e : ℝ) : ℂ) * u ^ e 0 * v ^ e 1 / (R : ℂ) ^ (d - (e 0 + e 1)) := by
    have h1 : MvPolynomial.eval ![(R : ℂ) * u, (R : ℂ) * v] (liftRtoC2 g) / (R : ℂ) ^ d =
        ∑ e ∈ g.support,
          MvPolynomial.eval ![(R : ℂ) * u, (R : ℂ) * v]
            (MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.monomial e (g.coeff e))) /
          (R : ℂ) ^ d := by
      unfold liftRtoC2
      conv_lhs => rw [g.as_sum]
      simp only [map_sum, Finset.sum_div]
    have h2 : MvPolynomial.eval ![u, v, 0] (homogenizeC d g) =
        ∑ e ∈ g.support,
          MvPolynomial.eval ![u, v, 0]
            (MvPolynomial.monomial
              (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) +
                Finsupp.single 2 (d - (e 0 + e 1))) ((g.coeff e : ℝ) : ℂ)) := by
      unfold homogenizeC
      simp only [map_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hle : e 0 + e 1 ≤ d := by
      have h1 := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
      omega
    simp only [MvPolynomial.map_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Fin.prod_univ_three,
      Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_pow]
    have hcoe : (algebraMap ℝ ℂ) (g.coeff e) = ((g.coeff e : ℝ) : ℂ) := rfl
    rw [hcoe]
    have hRpow : (R : ℂ) ^ d = (R : ℂ) ^ (e 0 + e 1) * (R : ℂ) ^ (d - (e 0 + e 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    by_cases htop : e 0 + e 1 = d
    · rw [if_pos htop, htop, Nat.sub_self, pow_zero, mul_one]
      have hne : (R : ℂ) ^ d ≠ 0 := pow_ne_zero d hR_ne
      field_simp [hne]
      rw [← htop, pow_add]; ring
    · rw [if_neg htop, zero_pow (by omega : d - (e 0 + e 1) ≠ 0), mul_zero, mul_zero, sub_zero]
      have hne1 : (R : ℂ) ^ (e 0 + e 1) ≠ 0 := pow_ne_zero _ hR_ne
      have hne2 : (R : ℂ) ^ (d - (e 0 + e 1)) ≠ 0 := pow_ne_zero _ hR_ne
      rw [hRpow]
      field_simp [hne1, hne2]
      rw [pow_add]; ring
  rw [hdiff]
  calc ‖∑ e ∈ g.support, if e 0 + e 1 = d then 0
          else ((g.coeff e : ℝ) : ℂ) * u ^ e 0 * v ^ e 1 / (R : ℂ) ^ (d - (e 0 + e 1))‖
      ≤ ∑ e ∈ g.support, ‖if e 0 + e 1 = d then (0 : ℂ)
          else ((g.coeff e : ℝ) : ℂ) * u ^ e 0 * v ^ e 1 / (R : ℂ) ^ (d - (e 0 + e 1))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ e ∈ g.support, ‖((g.coeff e : ℝ) : ℂ)‖ / R := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hle : e 0 + e 1 ≤ d := by
          have h1 := MvPolynomial.le_totalDegree he
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
          omega
        split_ifs with htop
        · rw [norm_zero]; exact div_nonneg (norm_nonneg _) (le_of_lt hR_pos)
        · have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
          rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hRn]
          have hnum : ‖((g.coeff e : ℝ) : ℂ)‖ * ‖u‖ ^ e 0 * ‖v‖ ^ e 1 ≤ ‖((g.coeff e : ℝ) : ℂ)‖ := by
            have hu1 : ‖u‖ ^ e 0 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
            have hv1 : ‖v‖ ^ e 1 ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
            nlinarith [norm_nonneg ((g.coeff e : ℝ) : ℂ), mul_le_one₀ hu1 (pow_nonneg (norm_nonneg v) _) hv1]
          have hden : R ≤ R ^ (d - (e 0 + e 1)) := by
            have hge1 : 1 ≤ d - (e 0 + e 1) := by omega
            calc R = R ^ 1 := (pow_one R).symm
              _ ≤ R ^ (d - (e 0 + e 1)) := pow_le_pow_right₀ hR hge1
          exact div_le_div₀ (norm_nonneg _) hnum hR_pos hden
    _ = C / R := by rw [← Finset.sum_div]

private lemma isCompact_closedBall_C_fast (R : ℝ) :
    IsCompact (Metric.closedBall (0 : ℂ) R) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hbox : IsCompact ((fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
      (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) :=
    (isCompact_Icc.prod isCompact_Icc).image hcont
  refine hbox.of_isClosed_subset Metric.isClosed_closedBall fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  refine ⟨(z.re, z.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Complex.re_add_im z⟩
  · have := Complex.abs_re_le_norm z; linarith [(abs_le.mp (this.trans hz)).1]
  · have := Complex.abs_re_le_norm z; linarith [(abs_le.mp (this.trans hz)).2]
  · have := Complex.abs_im_le_norm z; linarith [(abs_le.mp (this.trans hz)).1]
  · have := Complex.abs_im_le_norm z; linarith [(abs_le.mp (this.trans hz)).2]

private lemma isCompact_closedBall_prodC_fast (R : ℝ) :
    IsCompact (Metric.closedBall (0 : ℂ × ℂ) R) := by
  have heq : Metric.closedBall (0 : ℂ × ℂ) R =
      Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) R := by
    ext p
    simp [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  rw [heq]
  exact (isCompact_closedBall_C_fast R).prod (isCompact_closedBall_C_fast R)

private lemma tendsto_subseq_prodC {R : ℝ} {xn yn : ℕ → ℂ}
    (hK : ∀ n, max ‖xn n‖ ‖yn n‖ ≤ R) :
    ∃ (p : ℂ × ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ max ‖p.1‖ ‖p.2‖ ≤ R ∧
      Filter.Tendsto (fun k ↦ (xn (φ k), yn (φ k))) Filter.atTop (nhds p) := by
  have hre_mem : ∀ (z : ℂ), ‖z‖ ≤ R → z.re ∈ Set.Icc (-R) R := fun z hz ↦ by
    have h := (Complex.abs_re_le_norm z).trans hz
    exact ⟨(abs_le.mp h).1, (abs_le.mp h).2⟩
  have him_mem : ∀ (z : ℂ), ‖z‖ ≤ R → z.im ∈ Set.Icc (-R) R := fun z hz ↦ by
    have h := (Complex.abs_im_le_norm z).trans hz
    exact ⟨(abs_le.mp h).1, (abs_le.mp h).2⟩
  obtain ⟨a₁, _, φ₁, hφ₁, ha₁⟩ := isCompact_Icc.tendsto_subseq
    (fun n ↦ hre_mem (xn n) (le_trans (le_max_left _ _) (hK n)))
  obtain ⟨b₁, _, φ₂, hφ₂, hb₁⟩ := isCompact_Icc.tendsto_subseq
    (fun n ↦ him_mem (xn (φ₁ n)) (le_trans (le_max_left _ _) (hK (φ₁ n))))
  obtain ⟨a₂, _, φ₃, hφ₃, ha₂⟩ := isCompact_Icc.tendsto_subseq
    (fun n ↦ hre_mem (yn (φ₁ (φ₂ n))) (le_trans (le_max_right _ _) (hK (φ₁ (φ₂ n)))))
  obtain ⟨b₂, _, φ₄, hφ₄, hb₂⟩ := isCompact_Icc.tendsto_subseq
    (fun n ↦ him_mem (yn (φ₁ (φ₂ (φ₃ n)))) (le_trans (le_max_right _ _) (hK (φ₁ (φ₂ (φ₃ n))))))
  let φ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ (φ₄ k)))
  have hφ_mono : StrictMono φ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  have hre1 : Filter.Tendsto (fun k ↦ (xn (φ k)).re) Filter.atTop (nhds a₁) :=
    ha₁.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop
  have him1 : Filter.Tendsto (fun k ↦ (xn (φ k)).im) Filter.atTop (nhds b₁) :=
    hb₁.comp (hφ₃.comp hφ₄).tendsto_atTop
  have hre2 : Filter.Tendsto (fun k ↦ (yn (φ k)).re) Filter.atTop (nhds a₂) :=
    ha₂.comp hφ₄.tendsto_atTop
  have him2 : Filter.Tendsto (fun k ↦ (yn (φ k)).im) Filter.atTop (nhds b₂) := hb₂
  let p₁ : ℂ := (a₁ : ℂ) + (b₁ : ℂ) * Complex.I
  let p₂ : ℂ := (a₂ : ℂ) + (b₂ : ℂ) * Complex.I
  have hx_tend : Filter.Tendsto (fun k ↦ xn (φ k)) Filter.atTop (nhds p₁) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre1).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him1).mul (tendsto_const_nhds (x := Complex.I)))
    simpa only [Function.comp_apply, Complex.re_add_im] using h
  have hy_tend : Filter.Tendsto (fun k ↦ yn (φ k)) Filter.atTop (nhds p₂) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre2).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him2).mul (tendsto_const_nhds (x := Complex.I)))
    simpa only [Function.comp_apply, Complex.re_add_im] using h
  have hp_le : max ‖p₁‖ ‖p₂‖ ≤ R :=
    le_of_tendsto (hx_tend.norm.max hy_tend.norm) (Filter.Eventually.of_forall fun k ↦ hK (φ k))
  exact ⟨(p₁, p₂), φ, hφ_mono, hp_le, hx_tend.prodMk_nhds hy_tend⟩

set_option maxHeartbeats 8000000 in
/-- Non-escape to `L_∞`: for fixed `M : ℝ`, there exist `R₁ > 0`, `δ_inf > 0`, `c_ratio > 0` such
that whenever `|β| < δ_inf` and `|α| < |β| * c_ratio`, every Type 1 singularity `(x₀, y₀)` with
`x₀ + M ≠ 0` lies in the compact polydisc `max ‖x₀‖ ‖y₀‖ ≤ R₁`. -/
theorem type1_bounded_of_small_params {m : ℕ} (hm : 2 ≤ m)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ m) (M : ℝ)
    (hF100 : MvPolynomial.eval ![1, 0, 0] (homogenizeC m f) ≠ 0)
    (hF010 : MvPolynomial.eval ![0, 1, 0] (homogenizeC m f) ≠ 0)
    (hF_simple : ∀ u₀ : ℂ, MvPolynomial.eval ![u₀, 1, 0] (homogenizeC m f) = 0 →
      MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (homogenizeC m f)) ≠ 0) :
    ∃ (R₁ δ_inf c_ratio : ℝ), 0 < R₁ ∧ 0 < δ_inf ∧ 0 < c_ratio ∧
      ∀ (α β : ℝ), |β| < δ_inf → |α| < |β| * c_ratio →
      ∀ (x₀ y₀ : ℂ), x₀ + (M : ℂ) ≠ 0 →
        MvPolynomial.eval ![x₀, y₀] (christopherPA (liftRtoC2 f) (M : ℂ) (β : ℂ)) = 0 →
        MvPolynomial.eval ![x₀, y₀] (christopherPB (liftRtoC2 f) (M : ℂ) (α : ℂ)) = 0 →
        max ‖x₀‖ ‖y₀‖ ≤ R₁ := by
  set F : MvPolynomial (Fin 3) ℂ := homogenizeC m f
  have hF_hom : F.IsHomogeneous m := homogenizeC_isHomogeneous hf
  -- Compact sphere `S = {p : ℂ × ℂ | max ‖p.1‖ ‖p.2‖ = 1}`
  let S : Set (ℂ × ℂ) := {p : ℂ × ℂ | max ‖p.1‖ ‖p.2‖ = 1}
  have hS_comp : IsCompact S := by
    have hsub : S ⊆ Metric.closedBall (0 : ℂ × ℂ) 1 := fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact le_of_eq hp
    have hclosed : IsClosed S :=
      isClosed_eq ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
        continuous_const
    exact (isCompact_closedBall_prodC_fast 1).of_isClosed_subset hclosed hsub
  have hS_ne : S.Nonempty := ⟨(1, 0), by simp [S]⟩
  -- `grad_top(p) = max ‖F_X(p.1, p.2, 0)‖ ‖F_Y(p.1, p.2, 0)‖ > 0` on `S`:
  let gnorm : ℂ × ℂ → ℝ := fun p ↦
    max ‖MvPolynomial.eval ![p.1, p.2, 0] (pderiv 0 F)‖
      ‖MvPolynomial.eval ![p.1, p.2, 0] (pderiv 1 F)‖
  have hgnorm_cont : Continuous gnorm :=
    ((continuous_eval_mv3C_Z0 (pderiv 0 F)).norm).max ((continuous_eval_mv3C_Z0 (pderiv 1 F)).norm)
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hS_comp.exists_isMinOn hS_ne hgnorm_cont.continuousOn
  set c_grad : ℝ := gnorm p_min
  have hc_grad_pos : 0 < c_grad := by
    by_contra hle; push Not at hle
    have h0 : gnorm p_min = 0 := le_antisymm hle (le_max_of_le_left (norm_nonneg _))
    have hFx0 : MvPolynomial.eval ![p_min.1, p_min.2, 0] (pderiv 0 F) = 0 := by
      have : ‖MvPolynomial.eval ![p_min.1, p_min.2, 0] (pderiv 0 F)‖ ≤ 0 :=
        le_trans (le_max_left _ _) (le_of_eq h0)
      exact norm_le_zero_iff.mp this
    have hFy0 : MvPolynomial.eval ![p_min.1, p_min.2, 0] (pderiv 1 F) = 0 := by
      have : ‖MvPolynomial.eval ![p_min.1, p_min.2, 0] (pderiv 1 F)‖ ≤ 0 :=
        le_trans (le_max_right _ _) (le_of_eq h0)
      exact norm_le_zero_iff.mp this
    have hE := congr_arg (MvPolynomial.eval ![p_min.1, p_min.2, 0]) (euler_homog3 hF_hom)
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hFx0, hFy0, mul_zero, zero_mul, add_zero] at hE
    have hF0 : MvPolynomial.eval ![p_min.1, p_min.2, 0] F = 0 :=
      (mul_eq_zero.mp hE.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    by_cases hv : p_min.2 = 0
    · have hu_ne : p_min.1 ≠ 0 := by
        intro hu0; have := hp_min_mem; simp [S, hu0, hv] at this
      have hsc : MvPolynomial.eval ![p_min.1, 0, 0] F =
          p_min.1 ^ m * MvPolynomial.eval ![1, 0, 0] F := by
        have hvec : p_min.1 • (![1, 0, 0] : Fin 3 → ℂ) = ![p_min.1, 0, 0] := by
          ext i; fin_cases i <;> simp
        rw [← hvec]; exact eval_smul_isHomogeneous hF_hom p_min.1 ![1, 0, 0]
      rw [hv, hsc] at hF0
      exact hF100 ((mul_eq_zero.mp hF0).resolve_left (pow_ne_zero m hu_ne))
    · have hsc : MvPolynomial.eval ![p_min.1, p_min.2, 0] F =
          p_min.2 ^ m * MvPolynomial.eval ![p_min.1 / p_min.2, 1, 0] F := by
        have hvec : p_min.2 • (![p_min.1 / p_min.2, 1, 0] : Fin 3 → ℂ) = ![p_min.1, p_min.2, 0] := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hv]
        rw [← hvec]; exact eval_smul_isHomogeneous hF_hom p_min.2 ![p_min.1 / p_min.2, 1, 0]
      have hscx : MvPolynomial.eval ![p_min.1, p_min.2, 0] (pderiv 0 F) =
          p_min.2 ^ (m - 1) * MvPolynomial.eval ![p_min.1 / p_min.2, 1, 0] (pderiv 0 F) := by
        have hvec : p_min.2 • (![p_min.1 / p_min.2, 1, 0] : Fin 3 → ℂ) = ![p_min.1, p_min.2, 0] := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hv]
        rw [← hvec]; exact eval_smul_isHomogeneous (pderiv_isHomogeneous3 hF_hom 0) p_min.2
          ![p_min.1 / p_min.2, 1, 0]
      rw [hsc] at hF0; rw [hscx] at hFx0
      have hF0' := (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero m hv)
      have hFx0' := (mul_eq_zero.mp hFx0).resolve_left (pow_ne_zero (m - 1) hv)
      exact hF_simple (p_min.1 / p_min.2) hF0' hFx0'
  -- Upper bounds on `‖F(u, v, 0)‖` and `‖F_X(u, v, 0)‖` over `S`:
  obtain ⟨p_Fmax, _, hp_Fmax⟩ := hS_comp.exists_isMaxOn hS_ne
    (continuous_eval_mv3C_Z0 F).norm.continuousOn
  set C_top : ℝ := ‖MvPolynomial.eval ![p_Fmax.1, p_Fmax.2, 0] F‖
  have hC_top_nn : 0 ≤ C_top := norm_nonneg _
  obtain ⟨p_fxmax, _, hp_fxmax⟩ := hS_comp.exists_isMaxOn hS_ne
    (continuous_eval_mv3C_Z0 (pderiv 0 F)).norm.continuousOn
  set C_fx : ℝ := ‖MvPolynomial.eval ![p_fxmax.1, p_fxmax.2, 0] (pderiv 0 F)‖
  have hC_fx_nn : 0 ≤ C_fx := norm_nonneg _
  -- Near `u = 0, ‖v‖ = 1`: `‖F_Y(0, v, 0)‖ = m * ‖F(0, 1, 0)‖ > 0`!
  set c_y0 : ℝ := (m : ℝ) * ‖MvPolynomial.eval ![0, 1, 0] F‖
  have hc_y0_pos : 0 < c_y0 := mul_pos (Nat.cast_pos.mpr (by omega)) (norm_pos_iff.mpr hF010)
  have hFy_u0 : ∀ v : ℂ, ‖v‖ = 1 →
      ‖MvPolynomial.eval ![0, v, 0] (pderiv 1 F)‖ = c_y0 := fun v hv ↦ by
    have hE := congr_arg (MvPolynomial.eval ![0, v, 0]) (euler_homog3 hF_hom)
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zero_mul, zero_add, add_zero] at hE
    have hsc : MvPolynomial.eval ![0, v, 0] F = v ^ m * MvPolynomial.eval ![0, 1, 0] F := by
      have hvec : v • (![0, 1, 0] : Fin 3 → ℂ) = ![0, v, 0] := by
        ext i; fin_cases i <;> simp
      rw [← hvec]; exact eval_smul_isHomogeneous hF_hom v ![0, 1, 0]
    have h1 := congr_arg norm hE
    rw [norm_mul, hv, one_mul, norm_mul, hsc, norm_mul, norm_pow, hv, one_pow, one_mul,
      Complex.norm_natCast] at h1
    exact h1
  -- By continuity on the compact set `{p ∈ S | ‖p.1‖ ≤ 2 ε_M}`, pick `ε_M ∈ (0, 1/4)`:
  have hex_epsM : ∃ ε_M : ℝ, 0 < ε_M ∧ ε_M < 1 / 4 ∧
      ∀ u v : ℂ, ‖u‖ ≤ 2 * ε_M → ‖v‖ = 1 →
        c_y0 / 2 ≤ ‖MvPolynomial.eval ![u, v, 0] (pderiv 1 F)‖ := by
    by_contra hall; push Not at hall
    have hseq : ∀ n : ℕ, ∃ u v : ℂ, ‖u‖ ≤ 2 * (1 / (8 * ((n : ℝ) + 1))) ∧ ‖v‖ = 1 ∧
        ‖MvPolynomial.eval ![u, v, 0] (pderiv 1 F)‖ < c_y0 / 2 := fun n ↦
      hall (1 / (8 * ((n : ℝ) + 1))) (by positivity)
        (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    choose un vn hun hvn hlt using hseq
    have hK_S : ∀ n, max ‖un n‖ ‖vn n‖ ≤ 1 := fun n ↦ by
      rw [hvn n, max_le_iff]
      refine ⟨?_, le_rfl⟩
      calc ‖un n‖ ≤ 2 * (1 / (8 * ((n : ℝ) + 1))) := hun n
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    obtain ⟨p_lim, φ, hφ_mono, _, hφ_lim⟩ := tendsto_subseq_prodC hK_S
    have hu_lim : Filter.Tendsto (fun k ↦ un (φ k)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hun (φ k)) ?_
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
        have h := (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [mul_zero] at h
      have h2 := h1.comp hφ_mono.tendsto_atTop
      refine h2.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; field_simp; ring
    have hp1_zero : p_lim.1 = 0 :=
      tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hφ_lim) hu_lim
    have hp2_one : ‖p_lim.2‖ = 1 := by
      have h1 : Filter.Tendsto (fun k ↦ ‖vn (φ k)‖) Filter.atTop (nhds ‖p_lim.2‖) :=
        (continuous_snd.continuousAt.tendsto.comp hφ_lim).norm
      have h2 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds ‖p_lim.2‖) :=
        h1.congr fun k ↦ hvn (φ k)
      exact tendsto_nhds_unique h2 tendsto_const_nhds
    have hval_lim : Filter.Tendsto (fun k ↦ ‖MvPolynomial.eval ![(un (φ k)), (vn (φ k)), 0] (pderiv 1 F)‖)
        Filter.atTop (nhds c_y0) := by
      have h1 := ((continuous_eval_mv3C_Z0 (pderiv 1 F)).norm.continuousAt (x := p_lim)).tendsto.comp hφ_lim
      rwa [hp1_zero, hFy_u0 p_lim.2 hp2_one] at h1
    have hle : c_y0 ≤ c_y0 / 2 := le_of_tendsto hval_lim (Filter.Eventually.of_forall fun k ↦ le_of_lt (hlt (φ k)))
    linarith
  obtain ⟨ε_M, hεM_pos, hεM_lt, hFy_near⟩ := hex_epsM
  -- Uniform error constants from `norm_scaled_sub_homog_le` for `f`, `pderiv 0 f`, `pderiv 1 f`:
  have hpd0_le : (pderiv 0 f).totalDegree ≤ m - 1 := by
    rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun e he ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
      (fun h0 ↦ he (by rw [h0, zero_mul])))
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp at hle; omega
  have hpd1_le : (pderiv 1 f).totalDegree ≤ m - 1 := by
    rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun e he ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
      (fun h0 ↦ he (by rw [h0, zero_mul])))
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp at hle; omega
  obtain ⟨Cf, hCf_nn, hCf⟩ := norm_scaled_sub_homog_le f hf
  obtain ⟨Cx, hCx_nn, hCx⟩ := norm_scaled_sub_homog_le (pderiv 0 f) hpd0_le
  obtain ⟨Cy, hCy_nn, hCy⟩ := norm_scaled_sub_homog_le (pderiv 1 f) hpd1_le
  -- Choose `R₁`, `δ_inf`, `c_ratio`:
  let R₁ : ℝ := max 1 (max (2 * |M| / ε_M + 1) (max (Cf + 1)
    (max (4 * Cx / c_grad + 1) (max (4 * Cy / c_grad + 1) (max (4 * Cy / c_y0 + 1) (Cx + 1))))))
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ_inf : ℝ := min 1 (ε_M * c_grad / (4 * (C_top + 1)))
  have hδ_inf_pos : 0 < δ_inf := lt_min zero_lt_one (by positivity)
  let c_ratio : ℝ := min 1 (c_y0 / (8 * (C_fx + 1)))
  have hc_ratio_pos : 0 < c_ratio := lt_min zero_lt_one (by positivity)
  refine ⟨R₁, δ_inf, c_ratio, hR₁_pos, hδ_inf_pos, hc_ratio_pos, fun α β hβ_lt hα_lt x₀ y₀ hxM hPA hPB ↦ ?_⟩
  by_contra hgt; push Not at hgt
  set R : ℝ := max ‖x₀‖ ‖y₀‖
  have hR_ge1 : 1 ≤ R := le_trans (le_max_left _ _) (le_of_lt hgt)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
  set u : ℂ := x₀ / (R : ℂ)
  set v : ℂ := y₀ / (R : ℂ)
  have huv_S : (u, v) ∈ S := by
    simp only [S, Set.mem_setOf_eq, u, v, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hR_pos)]
    rcases le_total ‖x₀‖ ‖y₀‖ with h | h
    · rw [max_eq_right (div_le_div_of_nonneg_right h (le_of_lt hR_pos))]
      have : R = ‖y₀‖ := max_eq_right h
      rw [this]; exact div_self (this ▸ ne_of_gt hR_pos)
    · rw [max_eq_left (div_le_div_of_nonneg_right h (le_of_lt hR_pos))]
      have : R = ‖x₀‖ := max_eq_left h
      rw [this]; exact div_self (this ▸ ne_of_gt hR_pos)
  have huv_le : max ‖u‖ ‖v‖ ≤ 1 := le_of_eq huv_S
  have hx0_eq : (R : ℂ) * u = x₀ := mul_div_cancel₀ x₀ hR_ne
  have hy0_eq : (R : ℂ) * v = y₀ := mul_div_cancel₀ y₀ hR_ne
  -- Error bounds at `(R, u, v)`:
  have herr_f : ‖MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) / (R : ℂ) ^ m -
      MvPolynomial.eval ![u, v, 0] F‖ ≤ 1 := by
    rw [← hx0_eq, ← hy0_eq]
    calc _ ≤ Cf / R := hCf R hR_ge1 u v huv_le
      _ ≤ 1 := by
          rw [div_le_one hR_pos]
          have h1 : Cf + 1 ≤ R₁ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          linarith
  have herr_x : ‖MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1) -
      MvPolynomial.eval ![u, v, 0] (pderiv 0 F)‖ ≤ min (c_grad / 4) 1 := by
    have hpd0 : pderiv (0 : Fin 3) F = homogenizeC (m - 1) (pderiv 0 f) := by simpa [F] using pderiv_homogenizeC 0 hf
    rw [liftRtoC2_pderiv, hpd0, ← hx0_eq, ← hy0_eq]
    refine le_min ?_ ?_
    · calc _ ≤ Cx / R := hCx R hR_ge1 u v huv_le
        _ ≤ c_grad / 4 := by
            rw [div_le_div_iff₀ hR_pos (by norm_num)]
            have h1 : 4 * Cx / c_grad + 1 ≤ R₁ :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
            have h2 : 4 * Cx / c_grad < R := by linarith
            have h3 := (div_lt_iff₀ hc_grad_pos).mp h2
            linarith
    · calc _ ≤ Cx / R := hCx R hR_ge1 u v huv_le
        _ ≤ 1 := by
            rw [div_le_one hR_pos]
            have h1 : Cx + 1 ≤ R₁ :=
              le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
            linarith
  have herr_y : ‖MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1) -
      MvPolynomial.eval ![u, v, 0] (pderiv 1 F)‖ ≤ min (c_grad / 4) (c_y0 / 4) := by
    have hpd1 : pderiv (1 : Fin 3) F = homogenizeC (m - 1) (pderiv 1 f) := by simpa [F] using pderiv_homogenizeC 1 hf
    rw [liftRtoC2_pderiv, hpd1, ← hx0_eq, ← hy0_eq]
    refine le_min ?_ ?_
    · calc _ ≤ Cy / R := hCy R hR_ge1 u v huv_le
        _ ≤ c_grad / 4 := by
            rw [div_le_div_iff₀ hR_pos (by norm_num)]
            have h1 : 4 * Cy / c_grad + 1 ≤ R₁ :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _))))
            have h2 : 4 * Cy / c_grad < R := by linarith
            linarith [(div_lt_iff₀ hc_grad_pos).mp h2]
    · calc _ ≤ Cy / R := hCy R hR_ge1 u v huv_le
        _ ≤ c_y0 / 4 := by
            rw [div_le_div_iff₀ hR_pos (by norm_num)]
            have h1 : 4 * Cy / c_y0 + 1 ≤ R₁ :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
            have h2 : 4 * Cy / c_y0 < R := by linarith
            linarith [(div_lt_iff₀ hc_y0_pos).mp h2]
  have hf_upper : ‖MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) / (R : ℂ) ^ m‖ ≤ C_top + 1 := by
    have h1 := norm_sub_norm_le (MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) / (R : ℂ) ^ m)
      (MvPolynomial.eval ![u, v, 0] F)
    have h2 : ‖MvPolynomial.eval ![u, v, 0] F‖ ≤ C_top := isMaxOn_iff.mp hp_Fmax (u, v) huv_S
    linarith
  -- From `hPA` and `hPB`:
  simp only [christopherPA, christopherPB, map_add, map_sub, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Matrix.cons_val_zero] at hPA hPB
  have hα_lt_β : |α| < |β| := by
    calc |α| < |β| * c_ratio := hα_lt
      _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg β)
      _ = |β| := mul_one _
  have hβ_pos : 0 < |β| := lt_of_le_of_lt (abs_nonneg α) hα_lt_β
  -- Split: `‖x₀ + M‖ ≥ ε_M * R` vs `‖x₀ + M‖ < ε_M * R`!
  by_cases hbig : ε_M * R ≤ ‖x₀ + (M : ℂ)‖
  · have hRm : (R : ℂ) ^ m = (R : ℂ) * (R : ℂ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hfx_le : ‖MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ ≤
        |β| / ε_M * (C_top + 1) := by
      have h1 : (x₀ + (M : ℂ)) / (R : ℂ) *
          (MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)) =
          -((β : ℂ) * (MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) / (R : ℂ) ^ m)) := by
        have hRmp : (R : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hR_ne
        rw [hRm]; field_simp [hR_ne, hRmp]; linear_combination hPA
      have h2 := congr_arg norm h1
      rw [norm_mul, norm_neg, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos), Complex.norm_real] at h2
      have hdiv_ge : ε_M ≤ ‖x₀ + (M : ℂ)‖ / R := (le_div_iff₀ hR_pos).mpr hbig
      have h3 : ε_M * ‖MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ ≤
          |β| * (C_top + 1) := by
        calc ε_M * ‖MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖
            ≤ (‖x₀ + (M : ℂ)‖ / R) * ‖MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ :=
              mul_le_mul_of_nonneg_right hdiv_ge (norm_nonneg _)
          _ = |β| * ‖MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) / (R : ℂ) ^ m‖ := h2
          _ ≤ |β| * (C_top + 1) := mul_le_mul_of_nonneg_left hf_upper (abs_nonneg β)
      rw [div_mul_eq_mul_div, le_div_iff₀ hεM_pos]; linarith
    have hfy_le : ‖MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ ≤
        |β| / ε_M * (C_top + 1) := by
      have h1 : (x₀ + (M : ℂ)) / (R : ℂ) *
          (MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)) =
          (α : ℂ) * (MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) / (R : ℂ) ^ m) := by
        have hRmp : (R : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hR_ne
        rw [hRm]; field_simp [hR_ne, hRmp]; linear_combination hPB
      have h2 := congr_arg norm h1
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos), Complex.norm_real] at h2
      have hdiv_ge : ε_M ≤ ‖x₀ + (M : ℂ)‖ / R := (le_div_iff₀ hR_pos).mpr hbig
      have h3 : ε_M * ‖MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ ≤
          |β| * (C_top + 1) := by
        calc ε_M * ‖MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖
            ≤ (‖x₀ + (M : ℂ)‖ / R) * ‖MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ :=
              mul_le_mul_of_nonneg_right hdiv_ge (norm_nonneg _)
          _ = |α| * ‖MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) / (R : ℂ) ^ m‖ := h2
          _ ≤ |β| * (C_top + 1) := mul_le_mul (le_of_lt hα_lt_β) hf_upper (norm_nonneg _) (abs_nonneg β)
      rw [div_mul_eq_mul_div, le_div_iff₀ hεM_pos]; linarith
    have hgrad_ge : c_grad ≤ gnorm (u, v) := hp_min huv_S
    have hβ_bound : |β| / ε_M * (C_top + 1) < c_grad / 4 := by
      have h1 : |β| < ε_M * c_grad / (4 * (C_top + 1)) := lt_of_lt_of_le hβ_lt (min_le_right _ _)
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C_top + 1))).mp h1
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hεM_pos (by norm_num)]
      linarith
    rcases le_max_iff.mp hgrad_ge with hgx | hgy
    · have := norm_sub_norm_le (MvPolynomial.eval ![u, v, 0] (pderiv 0 F))
        (MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1))
      rw [norm_sub_rev] at this
      linarith [min_le_left (c_grad / 4) 1]
    · have := norm_sub_norm_le (MvPolynomial.eval ![u, v, 0] (pderiv 1 F))
        (MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1))
      rw [norm_sub_rev] at this
      linarith [min_le_left (c_grad / 4) (c_y0 / 4)]
  · push Not at hbig
    -- `‖x₀ + M‖ < ε_M * R` and `R > 2 * |M| / ε_M`, so `‖u‖ ≤ 2 * ε_M < 1/2`, hence `‖v‖ = 1`!
    have hM_lt : |M| < ε_M * R := by
      have h1 : 2 * |M| / ε_M + 1 ≤ R₁ := le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : 2 * |M| / ε_M < R := by linarith
      have h3 := (div_lt_iff₀ hεM_pos).mp h2
      linarith [abs_nonneg M]
    have hu_le : ‖u‖ ≤ 2 * ε_M := by
      have hx_le : ‖x₀‖ ≤ 2 * ε_M * R := by
        have htri : ‖x₀‖ ≤ ‖x₀ + (M : ℂ)‖ + ‖(M : ℂ)‖ := by
          have := norm_add_le (x₀ + (M : ℂ)) (-(M : ℂ))
          simpa [norm_neg] using this
        rw [Complex.norm_real, Real.norm_eq_abs] at htri
        linarith
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
      exact (div_le_iff₀ hR_pos).mpr hx_le
    have hv_eq : ‖v‖ = 1 := by
      have hu_lt1 : ‖u‖ < 1 := by linarith
      have hmax : max ‖u‖ ‖v‖ = 1 := huv_S
      rcases max_choice ‖u‖ ‖v‖ with h | h
      · linarith
      · linarith
    -- Therefore `‖F_Y(u, v, 0)‖ ≥ c_y0 / 2`, so `‖f_y(x₀, y₀) / R^(m-1)‖ ≥ c_y0 / 4`!
    have hFy_ge : c_y0 / 2 ≤ ‖MvPolynomial.eval ![u, v, 0] (pderiv 1 F)‖ :=
      hFy_near u v hu_le hv_eq
    have hfy_ge : c_y0 / 4 ≤ ‖MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ := by
      have := norm_sub_norm_le (MvPolynomial.eval ![u, v, 0] (pderiv 1 F))
        (MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1))
      rw [norm_sub_rev] at this
      linarith [min_le_right (c_grad / 4) (c_y0 / 4)]
    have hfx_le : ‖MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ ≤ C_fx + 1 := by
      have := norm_sub_norm_le (MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1))
        (MvPolynomial.eval ![u, v, 0] (pderiv 0 F))
      have h2 : ‖MvPolynomial.eval ![u, v, 0] (pderiv 0 F)‖ ≤ C_fx := isMaxOn_iff.mp hp_fxmax (u, v) huv_S
      linarith [min_le_right (c_grad / 4) 1]
    -- Use `(x₀ + M) * (α f_x + β f_y) = α PA + β PB = 0` → `α f_x + β f_y = 0`!
    have hlin : (α : ℂ) * MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) +
        (β : ℂ) * MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) = 0 := by
      have hmul : (x₀ + (M : ℂ)) * ((α : ℂ) * MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) +
          (β : ℂ) * MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f))) = 0 := by
        linear_combination (α : ℂ) * hPA + (β : ℂ) * hPB
      exact (mul_eq_zero.mp hmul).resolve_left hxM
    have hdiv_lin : (β : ℂ) * (MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)) =
        -((α : ℂ) * (MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1))) := by
      have hRmp : (R : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hR_ne
      field_simp [hRmp]; linear_combination hlin
    have hnorm_eq := congr_arg norm hdiv_lin
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real] at hnorm_eq
    have h1 : |β| * (c_y0 / 4) ≤ |α| * (C_fx + 1) := by
      calc |β| * (c_y0 / 4)
          ≤ |β| * ‖MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ :=
            mul_le_mul_of_nonneg_left hfy_ge (abs_nonneg β)
        _ = |α| * ‖MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) / (R : ℂ) ^ (m - 1)‖ := hnorm_eq
        _ ≤ |α| * (C_fx + 1) := mul_le_mul_of_nonneg_left hfx_le (abs_nonneg α)
    have h2 : |α| * (C_fx + 1) < |β| * (c_y0 / 8) := by
      have hαc : |α| < |β| * (c_y0 / (8 * (C_fx + 1))) :=
        lt_of_lt_of_le hα_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg β))
      have hmul := mul_lt_mul_of_pos_right hαc (by positivity : (0 : ℝ) < C_fx + 1)
      convert hmul using 1
      field_simp [show C_fx + 1 ≠ 0 by positivity]
    nlinarith

/-! ## 3. Compactness for Small `β` (`α = 0`) and Small `α` (Fixed `β < 0`) -/

set_option maxHeartbeats 8000000 in
lemma exists_delta_beta_detJ_ne_zero
    (fC : MvPolynomial (Fin 2) ℂ) (M R₁ : ℝ) (hR₁ : 0 < R₁)
    (hCrit_M : ∀ x₀ y₀ : ℂ, MvPolynomial.eval ![x₀, y₀] (pderiv 0 fC) = 0 →
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) = 0 → x₀ + (M : ℂ) ≠ 0)
    (hMorse : ∀ x₀ y₀ : ℂ, MvPolynomial.eval ![x₀, y₀] (pderiv 0 fC) = 0 →
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) = 0 →
      MvPolynomial.eval ![x₀, y₀] (hessianC fC) ≠ 0)
    (hFyy_M : ∀ y₀ : ℂ, MvPolynomial.eval ![-(M : ℂ), y₀] (pderiv 1 fC) = 0 →
      MvPolynomial.eval ![-(M : ℂ), y₀] (pderiv 1 (pderiv 1 fC)) ≠ 0) :
    ∃ δ_β : ℝ, 0 < δ_β ∧ ∀ β : ℝ, 0 < |β| → |β| < δ_β →
      ∀ x₀ y₀ : ℂ, max ‖x₀‖ ‖y₀‖ ≤ R₁ → x₀ + (M : ℂ) ≠ 0 →
        MvPolynomial.eval ![x₀, y₀] (christopherPA fC (M : ℂ) (β : ℂ)) = 0 →
        MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) = 0 →
        christopherDetJ fC (M : ℂ) 0 (β : ℂ) x₀ y₀ ≠ 0 := by
  by_contra hall; push Not at hall
  have hseq : ∀ n : ℕ, ∃ t : ℝ × ℂ × ℂ, 0 < |t.1| ∧ |t.1| < 1 / ((n : ℝ) + 1) ∧
      max ‖t.2.1‖ ‖t.2.2‖ ≤ R₁ ∧ t.2.1 + (M : ℂ) ≠ 0 ∧
        MvPolynomial.eval ![t.2.1, t.2.2] (christopherPA fC (M : ℂ) (t.1 : ℂ)) = 0 ∧
        MvPolynomial.eval ![t.2.1, t.2.2] (pderiv 1 fC) = 0 ∧
        christopherDetJ fC (M : ℂ) 0 (t.1 : ℂ) t.2.1 t.2.2 = 0 := fun n ↦ by
    obtain ⟨β, h1, h2, x₀, y₀, h3, h4, h5, h6, h7⟩ := hall (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(β, x₀, y₀), h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice hseq
  let βn : ℕ → ℝ := fun n ↦ (t n).1
  let xn : ℕ → ℂ := fun n ↦ (t n).2.1
  let yn : ℕ → ℂ := fun n ↦ (t n).2.2
  have hβ_lt : ∀ n, |βn n| < 1 / ((n : ℝ) + 1) := fun n ↦ (ht n).2.1
  have hK : ∀ n, max ‖xn n‖ ‖yn n‖ ≤ R₁ := fun n ↦ (ht n).2.2.1
  have hxM : ∀ n, xn n + (M : ℂ) ≠ 0 := fun n ↦ (ht n).2.2.2.1
  have hPA : ∀ n, MvPolynomial.eval ![xn n, yn n] (christopherPA fC (M : ℂ) (βn n : ℂ)) = 0 :=
    fun n ↦ (ht n).2.2.2.2.1
  have hfy : ∀ n, MvPolynomial.eval ![xn n, yn n] (pderiv 1 fC) = 0 := fun n ↦ (ht n).2.2.2.2.2.1
  have hdet : ∀ n, christopherDetJ fC (M : ℂ) 0 (βn n : ℂ) (xn n) (yn n) = 0 :=
    fun n ↦ (ht n).2.2.2.2.2.2
  obtain ⟨p, φ, hφ_mono, _, hφ_lim⟩ := tendsto_subseq_prodC hK
  have hβ_lim : Filter.Tendsto (fun k ↦ (βn (φ k) : ℂ)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1))
      (fun k ↦ norm_nonneg _)
      (fun k ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_of_lt (hβ_lt (φ k))) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hxk : Filter.Tendsto (fun k ↦ xn (φ k)) Filter.atTop (nhds p.1) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have heval : ∀ P : MvPolynomial (Fin 2) ℂ,
      Filter.Tendsto (fun k ↦ MvPolynomial.eval ![xn (φ k), yn (φ k)] P) Filter.atTop
        (nhds (MvPolynomial.eval ![p.1, p.2] P)) := fun P ↦
    ((continuous_eval_mv2C P).continuousAt (x := p)).tendsto.comp hφ_lim
  -- Limit of `f_y(xn, yn) = 0`:
  have hfy_lim : MvPolynomial.eval ![p.1, p.2] (pderiv 1 fC) = 0 := by
    have h1 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℂ)) Filter.atTop
        (nhds (MvPolynomial.eval ![p.1, p.2] (pderiv 1 fC))) :=
      (heval (pderiv 1 fC)).congr (fun k ↦ hfy (φ k))
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Limit of `(xn + M) * f_x(xn, yn) + βn * f(xn, yn) = 0`:
  have hPA_lim : (p.1 + (M : ℂ)) * MvPolynomial.eval ![p.1, p.2] (pderiv 0 fC) = 0 := by
    have h1 := ((hxk.add (tendsto_const_nhds (x := (M : ℂ)))).mul (heval (pderiv 0 fC))).add
      (hβ_lim.mul (heval fC))
    have h1' : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℂ)) Filter.atTop
        (nhds ((p.1 + (M : ℂ)) * MvPolynomial.eval ![p.1, p.2] (pderiv 0 fC) +
          0 * MvPolynomial.eval ![p.1, p.2] fC)) :=
      h1.congr (fun k ↦ by simpa [christopherPA] using hPA (φ k))
    rw [zero_mul, add_zero] at h1'
    exact tendsto_nhds_unique h1' tendsto_const_nhds
  -- Cancel `(xn + M) ≠ 0` from `hdet`:
  have hdet_red : ∀ k, (xn (φ k) + (M : ℂ)) * MvPolynomial.eval ![xn (φ k), yn (φ k)] (hessianC fC) +
      (1 + (βn (φ k) : ℂ)) * MvPolynomial.eval ![xn (φ k), yn (φ k)] (pderiv 0 fC) *
        MvPolynomial.eval ![xn (φ k), yn (φ k)] (pderiv 1 (pderiv 1 fC)) = 0 := fun k ↦ by
    have h1 := hdet (φ k)
    rw [christopherDetJ_alpha_zero fC (M : ℂ) (βn (φ k) : ℂ) (xn (φ k)) (yn (φ k)) (hfy (φ k))] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hxM (φ k))
  have hdet_lim : (p.1 + (M : ℂ)) * MvPolynomial.eval ![p.1, p.2] (hessianC fC) +
      MvPolynomial.eval ![p.1, p.2] (pderiv 0 fC) *
        MvPolynomial.eval ![p.1, p.2] (pderiv 1 (pderiv 1 fC)) = 0 := by
    have h1 := ((hxk.add (tendsto_const_nhds (x := (M : ℂ)))).mul (heval (hessianC fC))).add
      ((((tendsto_const_nhds (x := (1 : ℂ))).add hβ_lim).mul (heval (pderiv 0 fC))).mul
        (heval (pderiv 1 (pderiv 1 fC))))
    have h1' := h1.congr hdet_red
    rw [add_zero, one_mul] at h1'
    exact tendsto_nhds_unique h1' tendsto_const_nhds
  rcases mul_eq_zero.mp hPA_lim with hpM | hfx_lim
  · -- `p.1 = -M`: `f_x(-M, p.2) * f_yy(-M, p.2) = 0`!
    have hp1 : p.1 = -(M : ℂ) := by linear_combination hpM
    rw [hpM, zero_mul, zero_add, hp1] at hdet_lim
    rw [hp1] at hfy_lim
    rcases mul_eq_zero.mp hdet_lim with hfx0 | hfyy0
    · exact hCrit_M (-(M : ℂ)) p.2 hfx0 hfy_lim (by ring)
    · exact hFyy_M p.2 hfy_lim hfyy0
  · -- `f_x(p) = 0` and `f_y(p) = 0`: `(p.1 + M) * hessian(p) = 0`!
    rw [hfx_lim, zero_mul, add_zero] at hdet_lim
    rcases mul_eq_zero.mp hdet_lim with hpM | hH0
    · exact hCrit_M p.1 p.2 hfx_lim hfy_lim hpM
    · exact hMorse p.1 p.2 hfx_lim hfy_lim hH0

set_option maxHeartbeats 800000 in
private lemma exists_delta_alpha_type3b {m : ℕ} (F : MvPolynomial (Fin 3) ℂ) (β : ℝ)
    (hβ_neg : β < 0) (hmb_pos : 0 < (m : ℝ) + β)
    (hF010 : MvPolynomial.eval ![0, 1, 0] F ≠ 0) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ α : ℝ, |α| < δ₁ →
      MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F ≠ 0 ∧
      |α| * ‖MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (pderiv 0 F) /
        MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F‖ <
        (-β) * ((m : ℝ) + β) := by
  have hcont_eval : ∀ P : MvPolynomial (Fin 3) ℂ,
      Continuous (fun α : ℝ ↦ MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simpa using (continuous_const : Continuous (fun _ : ℝ ↦ c))
    | add p q hp hq =>
      simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      have hi : Continuous (fun α : ℝ ↦
          MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (MvPolynomial.X i)) := by
        fin_cases i
        · simpa using (Complex.continuous_ofReal.div_const ((m : ℂ) + (β : ℂ)))
        · simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℂ)))
        · simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))
      simp only [map_mul]; exact hp.mul hi
  have hcont_3b : Continuous (fun α : ℝ ↦ MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F) :=
    hcont_eval F
  have hcont_3b_d : Continuous (fun α : ℝ ↦ MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (pderiv 0 F)) :=
    hcont_eval (pderiv 0 F)
  have h3b_at0 : MvPolynomial.eval ![(0 : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F ≠ 0 := by
    simpa using hF010
  have hcont_lhs : ContinuousAt (fun α : ℝ ↦ |α| *
      ‖MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (pderiv 0 F) /
        MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F‖) 0 :=
    continuous_abs.continuousAt.mul ((hcont_3b_d.continuousAt.div hcont_3b.continuousAt h3b_at0).norm)
  have h3b_open : ∀ᶠ α : ℝ in nhds 0,
      MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F ≠ 0 ∧
      |α| * ‖MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (pderiv 0 F) /
        MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F‖ < (-β) * ((m : ℝ) + β) := by
    have h1 := hcont_3b.continuousAt.eventually_ne h3b_at0
    have h2 : ∀ᶠ α : ℝ in nhds 0, |α| *
        ‖MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (pderiv 0 F) /
          MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F‖ < (-β) * ((m : ℝ) + β) := by
      have hpos : (0 : ℝ) < (-β) * ((m : ℝ) + β) := mul_pos (by linarith) hmb_pos
      have hval0 : |(0 : ℝ)| *
          ‖MvPolynomial.eval ![((0 : ℝ) : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (pderiv 0 F) /
            MvPolynomial.eval ![((0 : ℝ) : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] F‖ < (-β) * ((m : ℝ) + β) := by
        simpa using hpos
      exact hcont_lhs.eventually (Iio_mem_nhds hval0)
    exact h1.and h2
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp h3b_open
  exact ⟨δ₁, hδ₁_pos, fun α hα ↦ hδ₁ (by rw [Real.dist_eq, sub_zero]; exact hα)⟩

private lemma exists_delta_alpha_type1 (fC : MvPolynomial (Fin 2) ℂ) (M β R₁ c_ratio : ℝ)
    (hβ_neg : β < 0) (hc_ratio : 0 < c_ratio)
    (hF_M_fy : ∀ y₀ : ℂ, MvPolynomial.eval ![-(M : ℂ), y₀] fC = 0 →
      MvPolynomial.eval ![-(M : ℂ), y₀] (pderiv 1 fC) ≠ 0)
    (hbounded : ∀ α : ℝ, |α| < |β| * c_ratio → ∀ x₀ y₀ : ℂ, x₀ + (M : ℂ) ≠ 0 →
      MvPolynomial.eval ![x₀, y₀] (christopherPA fC (M : ℂ) (β : ℂ)) = 0 →
      MvPolynomial.eval ![x₀, y₀] (christopherPB fC (M : ℂ) (α : ℂ)) = 0 →
      max ‖x₀‖ ‖y₀‖ ≤ R₁)
    (hdet0 : ∀ x₀ y₀ : ℂ, max ‖x₀‖ ‖y₀‖ ≤ R₁ → x₀ + (M : ℂ) ≠ 0 →
      MvPolynomial.eval ![x₀, y₀] (christopherPA fC (M : ℂ) (β : ℂ)) = 0 →
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) = 0 →
      christopherDetJ fC (M : ℂ) 0 (β : ℂ) x₀ y₀ ≠ 0) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ α : ℝ, |α| < δ₂ →
      ∀ x₀ y₀ : ℂ, x₀ + (M : ℂ) ≠ 0 →
        MvPolynomial.eval ![x₀, y₀] (christopherPA fC (M : ℂ) (β : ℂ)) = 0 →
        MvPolynomial.eval ![x₀, y₀] (christopherPB fC (M : ℂ) (α : ℂ)) = 0 →
        christopherDetJ fC (M : ℂ) (α : ℂ) (β : ℂ) x₀ y₀ ≠ 0 ∧
        ‖-(α : ℂ) * MvPolynomial.eval ![x₀, y₀] fC / (x₀ + (M : ℂ))‖ ^ 2 <
          4 * ‖christopherDetJ fC (M : ℂ) (α : ℂ) (β : ℂ) x₀ y₀‖ := by
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_lt hβ_neg)
  by_contra hall; push Not at hall
  have hβ_pos : 0 < |β| := abs_pos.mpr (ne_of_lt hβ_neg)
  have hseq : ∀ n : ℕ, ∃ t : ℝ × ℂ × ℂ, |t.1| < min (|β| * c_ratio) (1 / ((n : ℝ) + 1)) ∧
      t.2.1 + (M : ℂ) ≠ 0 ∧
        MvPolynomial.eval ![t.2.1, t.2.2] (christopherPA fC (M : ℂ) (β : ℂ)) = 0 ∧
        MvPolynomial.eval ![t.2.1, t.2.2] (christopherPB fC (M : ℂ) (t.1 : ℂ)) = 0 ∧
        (christopherDetJ fC (M : ℂ) (t.1 : ℂ) (β : ℂ) t.2.1 t.2.2 = 0 ∨
          4 * ‖christopherDetJ fC (M : ℂ) (t.1 : ℂ) (β : ℂ) t.2.1 t.2.2‖ ≤
            ‖-(t.1 : ℂ) * MvPolynomial.eval ![t.2.1, t.2.2] fC / (t.2.1 + (M : ℂ))‖ ^ 2) := fun n ↦ by
    obtain ⟨α, hα, x₀, y₀, hxM, hPA, hPB, hbad⟩ :=
      hall (min (|β| * c_ratio) (1 / ((n : ℝ) + 1))) (lt_min (mul_pos hβ_pos hc_ratio) (by positivity))
    refine ⟨(α, x₀, y₀), hα, hxM, hPA, hPB, ?_⟩
    by_cases hd0 : christopherDetJ fC (M : ℂ) (α : ℂ) (β : ℂ) x₀ y₀ = 0
    · exact Or.inl hd0
    · exact Or.inr (hbad hd0)
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice hseq
  have hK_seq : ∀ n, max ‖(t n).2.1‖ ‖(t n).2.2‖ ≤ R₁ := fun n ↦
    hbounded (t n).1 (lt_of_lt_of_le (ht n).1 (min_le_left _ _)) (t n).2.1 (t n).2.2
      (ht n).2.1 (ht n).2.2.1 (ht n).2.2.2.1
  obtain ⟨p, φ, hφ_mono, hp_K, hφ_lim⟩ := tendsto_subseq_prodC hK_seq
  have hα_lim : Filter.Tendsto (fun k ↦ ((t (φ k)).1 : ℂ)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1))
      (fun k ↦ norm_nonneg _)
      (fun k ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_of_lt (lt_of_lt_of_le (ht (φ k)).1 (min_le_right _ _))) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hxk : Filter.Tendsto (fun k ↦ (t (φ k)).2.1) Filter.atTop (nhds p.1) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have heval : ∀ P : MvPolynomial (Fin 2) ℂ,
      Filter.Tendsto (fun k ↦ MvPolynomial.eval ![(t (φ k)).2.1, (t (φ k)).2.2] P) Filter.atTop
        (nhds (MvPolynomial.eval ![p.1, p.2] P)) := fun P ↦
    ((continuous_eval_mv2C P).continuousAt (x := p)).tendsto.comp hφ_lim
  have hPA_lim : MvPolynomial.eval ![p.1, p.2] (christopherPA fC (M : ℂ) (β : ℂ)) = 0 := by
    have h1 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℂ)) Filter.atTop
        (nhds (MvPolynomial.eval ![p.1, p.2] (christopherPA fC (M : ℂ) (β : ℂ)))) :=
      (heval (christopherPA fC (M : ℂ) (β : ℂ))).congr (fun k ↦ (ht (φ k)).2.2.1)
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hfy_lim : MvPolynomial.eval ![p.1, p.2] (pderiv 1 fC) = 0 := by
    have hlin : ∀ k, ((t (φ k)).1 : ℂ) * MvPolynomial.eval ![(t (φ k)).2.1, (t (φ k)).2.2] (pderiv 0 fC) +
        (β : ℂ) * MvPolynomial.eval ![(t (φ k)).2.1, (t (φ k)).2.2] (pderiv 1 fC) = 0 := fun k ↦ by
      have hPAk := (ht (φ k)).2.2.1; have hPBk := (ht (φ k)).2.2.2.1
      simp only [christopherPA, christopherPB, map_add, map_sub, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.cons_val_zero] at hPAk hPBk
      have hmul : ((t (φ k)).2.1 + (M : ℂ)) * (((t (φ k)).1 : ℂ) *
          MvPolynomial.eval ![(t (φ k)).2.1, (t (φ k)).2.2] (pderiv 0 fC) +
          (β : ℂ) * MvPolynomial.eval ![(t (φ k)).2.1, (t (φ k)).2.2] (pderiv 1 fC)) = 0 := by
        linear_combination ((t (φ k)).1 : ℂ) * hPAk + (β : ℂ) * hPBk
      exact (mul_eq_zero.mp hmul).resolve_left (ht (φ k)).2.1
    have h1 := (hα_lim.mul (heval (pderiv 0 fC))).add
      ((tendsto_const_nhds (x := (β : ℂ))).mul (heval (pderiv 1 fC)))
    have h1' := h1.congr hlin
    rw [zero_mul, zero_add] at h1'
    exact (mul_eq_zero.mp (tendsto_nhds_unique h1' tendsto_const_nhds)).resolve_left hβ_ne
  have hpM_ne : p.1 + (M : ℂ) ≠ 0 := by
    intro hpM
    have hp1 : p.1 = -(M : ℂ) := by linear_combination hpM
    simp only [christopherPA, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, hpM, zero_mul, zero_add] at hPA_lim
    have hf0 : MvPolynomial.eval ![-(M : ℂ), p.2] fC = 0 := by
      rw [← hp1]; exact (mul_eq_zero.mp hPA_lim).resolve_left hβ_ne
    exact hF_M_fy p.2 hf0 (hp1 ▸ hfy_lim)
  have hdet_p_ne : christopherDetJ fC (M : ℂ) 0 (β : ℂ) p.1 p.2 ≠ 0 :=
    hdet0 p.1 p.2 hp_K hpM_ne hPA_lim hfy_lim
  have hdet_tend : Filter.Tendsto (fun k ↦ christopherDetJ fC (M : ℂ) ((t (φ k)).1 : ℂ) (β : ℂ)
      (t (φ k)).2.1 (t (φ k)).2.2) Filter.atTop (nhds (christopherDetJ fC (M : ℂ) 0 (β : ℂ) p.1 p.2)) := by
    have hexp : ∀ (α x y : ℂ), christopherDetJ fC (M : ℂ) α (β : ℂ) x y =
        -(MvPolynomial.eval ![x, y] (pderiv 0 ((MvPolynomial.X 0 + MvPolynomial.C (M : ℂ)) * pderiv 1 fC)) -
          α * MvPolynomial.eval ![x, y] (pderiv 0 fC)) *
          MvPolynomial.eval ![x, y] (pderiv 1 (christopherPA fC (M : ℂ) (β : ℂ))) -
        (-(MvPolynomial.eval ![x, y] (pderiv 1 ((MvPolynomial.X 0 + MvPolynomial.C (M : ℂ)) * pderiv 1 fC)) -
          α * MvPolynomial.eval ![x, y] (pderiv 1 fC))) *
          MvPolynomial.eval ![x, y] (pderiv 0 (christopherPA fC (M : ℂ) (β : ℂ))) := fun α x y ↦ by
      simp only [christopherDetJ, christopherPB, map_sub, map_add, Derivation.leibniz, pderiv_C,
        smul_eq_mul, map_mul, map_zero, MvPolynomial.eval_C, mul_zero, zero_mul, add_zero, zero_add]
    simp_rw [hexp]
    exact ((((heval (pderiv 0 ((MvPolynomial.X 0 + MvPolynomial.C (M : ℂ)) * pderiv 1 fC))).sub
      (hα_lim.mul (heval (pderiv 0 fC)))).neg).mul (heval (pderiv 1 (christopherPA fC (M : ℂ) (β : ℂ))))).sub
      ((((heval (pderiv 1 ((MvPolynomial.X 0 + MvPolynomial.C (M : ℂ)) * pderiv 1 fC))).sub
      (hα_lim.mul (heval (pderiv 1 fC)))).neg).mul (heval (pderiv 0 (christopherPA fC (M : ℂ) (β : ℂ)))))
  have hlhs_tend : Filter.Tendsto (fun k ↦ 4 * ‖christopherDetJ fC (M : ℂ) ((t (φ k)).1 : ℂ) (β : ℂ)
      (t (φ k)).2.1 (t (φ k)).2.2‖) Filter.atTop (nhds (4 * ‖christopherDetJ fC (M : ℂ) 0 (β : ℂ) p.1 p.2‖)) :=
    (tendsto_const_nhds (x := (4 : ℝ))).mul hdet_tend.norm
  have hrhs_tend : Filter.Tendsto (fun k ↦ ‖-((t (φ k)).1 : ℂ) * MvPolynomial.eval ![(t (φ k)).2.1, (t (φ k)).2.2] fC /
      ((t (φ k)).2.1 + (M : ℂ))‖ ^ 2) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k ↦ -((t (φ k)).1 : ℂ) * MvPolynomial.eval ![(t (φ k)).2.1, (t (φ k)).2.2] fC /
        ((t (φ k)).2.1 + (M : ℂ))) Filter.atTop (nhds (-0 * MvPolynomial.eval ![p.1, p.2] fC / (p.1 + (M : ℂ)))) :=
      (hα_lim.neg.mul (heval fC)).div (hxk.add (tendsto_const_nhds (x := (M : ℂ)))) hpM_ne
    simpa using (h1.norm).pow 2
  have hle_ev : ∀ k, 4 * ‖christopherDetJ fC (M : ℂ) ((t (φ k)).1 : ℂ) (β : ℂ) (t (φ k)).2.1 (t (φ k)).2.2‖ ≤
      ‖-((t (φ k)).1 : ℂ) * MvPolynomial.eval ![(t (φ k)).2.1, (t (φ k)).2.2] fC / ((t (φ k)).2.1 + (M : ℂ))‖ ^ 2 :=
    fun k ↦ by
      rcases (ht (φ k)).2.2.2.2 with h0 | hle
      · rw [h0, norm_zero, mul_zero]; exact sq_nonneg _
      · exact hle
  have hcontra : 4 * ‖christopherDetJ fC (M : ℂ) 0 (β : ℂ) p.1 p.2‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.Eventually.of_forall hle_ev)
  linarith [norm_pos_iff.mpr hdet_p_ne]

lemma exists_delta_alpha_type1_and_3b {m : ℕ} (_hm : 2 ≤ m)
    {f : MvPolynomial (Fin 2) ℝ} (_hf : f.totalDegree ≤ m) (M β R₁ δ_inf c_ratio : ℝ)
    (_hR₁ : 0 < R₁) (hβ_neg : β < 0) (hmb_pos : 0 < (m : ℝ) + β)
    (_hβ_lt : |β| < δ_inf) (hc_ratio : 0 < c_ratio)
    (hF010 : MvPolynomial.eval ![0, 1, 0] (homogenizeC m f) ≠ 0)
    (hF_M_fy : ∀ y₀ : ℂ, MvPolynomial.eval ![-(M : ℂ), y₀] (liftRtoC2 f) = 0 →
      MvPolynomial.eval ![-(M : ℂ), y₀] (pderiv 1 (liftRtoC2 f)) ≠ 0)
    (hbounded : ∀ α : ℝ, |α| < |β| * c_ratio → ∀ x₀ y₀ : ℂ, x₀ + (M : ℂ) ≠ 0 →
      MvPolynomial.eval ![x₀, y₀] (christopherPA (liftRtoC2 f) (M : ℂ) (β : ℂ)) = 0 →
      MvPolynomial.eval ![x₀, y₀] (christopherPB (liftRtoC2 f) (M : ℂ) (α : ℂ)) = 0 →
      max ‖x₀‖ ‖y₀‖ ≤ R₁)
    (hdet0 : ∀ x₀ y₀ : ℂ, max ‖x₀‖ ‖y₀‖ ≤ R₁ → x₀ + (M : ℂ) ≠ 0 →
      MvPolynomial.eval ![x₀, y₀] (christopherPA (liftRtoC2 f) (M : ℂ) (β : ℂ)) = 0 →
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) = 0 →
      christopherDetJ (liftRtoC2 f) (M : ℂ) 0 (β : ℂ) x₀ y₀ ≠ 0) :
    ∃ δ_α : ℝ, 0 < δ_α ∧ ∀ α : ℝ, |α| < δ_α →
      MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (homogenizeC m f) ≠ 0 ∧
      |α| * ‖MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (pderiv 0 (homogenizeC m f)) /
        MvPolynomial.eval ![(α : ℂ) / ((m : ℂ) + (β : ℂ)), 1, 0] (homogenizeC m f)‖ <
        (-β) * ((m : ℝ) + β) ∧
      ∀ x₀ y₀ : ℂ, x₀ + (M : ℂ) ≠ 0 →
        MvPolynomial.eval ![x₀, y₀] (christopherPA (liftRtoC2 f) (M : ℂ) (β : ℂ)) = 0 →
        MvPolynomial.eval ![x₀, y₀] (christopherPB (liftRtoC2 f) (M : ℂ) (α : ℂ)) = 0 →
        christopherDetJ (liftRtoC2 f) (M : ℂ) (α : ℂ) (β : ℂ) x₀ y₀ ≠ 0 ∧
        ‖-(α : ℂ) * MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) / (x₀ + (M : ℂ))‖ ^ 2 <
          4 * ‖christopherDetJ (liftRtoC2 f) (M : ℂ) (α : ℂ) (β : ℂ) x₀ y₀‖ := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_alpha_type3b (homogenizeC m f) β hβ_neg hmb_pos hF010
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_delta_alpha_type1 (liftRtoC2 f) M β R₁ c_ratio hβ_neg hc_ratio
    hF_M_fy hbounded hdet0
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun α hα ↦ ?_⟩
  have h1 := hδ₁ α (lt_of_lt_of_le hα (min_le_left _ _))
  exact ⟨h1.1, h1.2, hδ₂ α (lt_of_lt_of_le hα (min_le_right _ _))⟩

/-! ## 4. Saturation of `christopherForm` -/

lemma christopherForm_isSaturated_of_detJ_ne_zero {m : ℕ} (hm : 2 ≤ m)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ m) (M α β : ℝ)
    (hβ_ne : β ≠ 0)
    (hmb_ne : (m : ℝ) + β ≠ 0)
    (hF100 : MvPolynomial.eval ![1, 0, 0] (homogenizeC m f) ≠ 0)
    (hF010 : MvPolynomial.eval ![0, 1, 0] (homogenizeC m f) ≠ 0)
    (hdet_ne : ∀ x₀ y₀ : ℂ, x₀ + (M : ℂ) ≠ 0 →
      MvPolynomial.eval ![x₀, y₀] (christopherPA (liftRtoC2 f) (M : ℂ) (β : ℂ)) = 0 →
      MvPolynomial.eval ![x₀, y₀] (christopherPB (liftRtoC2 f) (M : ℂ) (α : ℂ)) = 0 →
      christopherDetJ (liftRtoC2 f) (M : ℂ) (α : ℂ) (β : ℂ) x₀ y₀ ≠ 0) :
    (christopherForm (homogenizeC m f) (homogenizeC_isHomogeneous hf)
      (M : ℂ) (α : ℂ) (β : ℂ)).IsSaturated := by
  set F : MvPolynomial (Fin 3) ℂ := homogenizeC m f
  have hF_hom : F.IsHomogeneous m := homogenizeC_isHomogeneous hf
  set ω := christopherForm F hF_hom (M : ℂ) (α : ℂ) (β : ℂ)
  set fC : MvPolynomial (Fin 2) ℂ := liftRtoC2 f
  -- First, `ω.C(1, 0, 0) = -((m + β) * F(1, 0, 0)) ≠ 0`, so `X 2 ∤ ω.C`, and `ω.A ≠ 0`!
  have hωC_100 : MvPolynomial.eval ![1, 0, 0] ω.C ≠ 0 := by
    simp only [ω, christopherForm, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_sub]
    have hmbC : (m : ℂ) + (β : ℂ) ≠ 0 := by exact_mod_cast hmb_ne
    exact neg_ne_zero.mpr (mul_ne_zero hmbC hF100)
  have hnot_X2 : ¬ ((MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ ω.C) := fun ⟨q, hq⟩ ↦
    hωC_100 (by rw [hq, map_mul, MvPolynomial.eval_X]; simp)
  have hωA_ne : ω.A ≠ 0 := by
    change MvPolynomial.X 2 * ((MvPolynomial.X 0 + MvPolynomial.C (M : ℂ) * MvPolynomial.X 2) *
      pderiv 0 F + MvPolynomial.C (β : ℂ) * F) ≠ 0
    refine mul_ne_zero (MvPolynomial.X_ne_zero 2) fun h0 ↦ ?_
    have h1 := congr_arg (MvPolynomial.eval ![0, 1, 0]) h0
    simp only [map_zero, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      mul_zero, add_zero, zero_mul, zero_add] at h1
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hβ_ne) hF010 h1
  -- Dehomogenizations: `dehomogC ω.A = PA`, `dehomogC ω.B = PB`:
  have hdeA : dehomogC ω.A = christopherPA fC (M : ℂ) (β : ℂ) := by
    simp only [ω, christopherForm, christopherPA, map_add, map_mul,
      show dehomogC (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [dehomogC],
      show dehomogC (MvPolynomial.X 2) = 1 by simp [dehomogC],
      show dehomogC (MvPolynomial.C (M : ℂ)) = MvPolynomial.C (M : ℂ) by simp [dehomogC],
      show dehomogC (MvPolynomial.C (β : ℂ)) = MvPolynomial.C (β : ℂ) by simp [dehomogC],
      mul_one, one_mul, dehomogC_pderiv_zero, F, fC, dehomogC_homogenizeC]; rfl
  have hdeB : dehomogC ω.B = christopherPB fC (M : ℂ) (α : ℂ) := by
    simp only [ω, christopherForm, christopherPB, map_sub, map_add, map_mul,
      show dehomogC (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [dehomogC],
      show dehomogC (MvPolynomial.X 2) = 1 by simp [dehomogC],
      show dehomogC (MvPolynomial.C (M : ℂ)) = MvPolynomial.C (M : ℂ) by simp [dehomogC],
      show dehomogC (MvPolynomial.C (α : ℂ)) = MvPolynomial.C (α : ℂ) by simp [dehomogC],
      mul_one, one_mul, dehomogC_pderiv_one, F, fC, dehomogC_homogenizeC]; rfl
  intro G hGA hGB hGC
  by_contra hnu
  have hG_ne : G ≠ 0 := fun h0 ↦ hωA_ne (by rcases hGA with ⟨q, hq⟩; rw [h0, zero_mul] at hq; exact hq)
  obtain ⟨P, hP_irr, hP_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hG_ne
  have hPA_dvd : P ∣ ω.A := dvd_trans hP_dvd hGA
  have hPB_dvd : P ∣ ω.B := dvd_trans hP_dvd hGB
  have hPC_dvd : P ∣ ω.C := dvd_trans hP_dvd hGC
  obtain ⟨dP, hP_hom⟩ := isHomogeneous_of_dvd_homogeneous ω.homA hωA_ne hPA_dvd
  have hdP_pos : 1 ≤ dP := by
    by_contra h0; push Not at h0
    have hd0 : dP = 0 := Nat.le_zero.mp (by omega)
    rw [hd0] at hP_hom
    have hPc : P = MvPolynomial.C (P.coeff 0) := by
      ext e; rw [MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · rw [if_neg (Ne.symm he)]
        by_contra hc
        have h1 := hP_hom hc
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h1
        simp only [smul_eq_mul, Pi.one_apply, mul_one] at h1
        apply he; ext i; fin_cases i <;> simp <;> omega
    exact hP_irr.not_isUnit (mvPoly_isUnit_iff_eq_C.mpr ⟨P.coeff 0,
      fun hc ↦ hP_irr.ne_zero (by rw [hPc, hc, map_zero]), hPc⟩)
  -- `p = dehomogC P` is non-constant (since `X 2 ∤ P`, otherwise `X 2 ∣ ω.A`) and divides `PA` and `PB`!
  set p : MvPolynomial (Fin 2) ℂ := dehomogC P
  have hp_PA : p ∣ christopherPA fC (M : ℂ) (β : ℂ) := by
    rw [← hdeA]; rcases hPA_dvd with ⟨q, hq⟩; exact ⟨dehomogC q, by rw [hq, map_mul]⟩
  have hp_PB : p ∣ christopherPB fC (M : ℂ) (α : ℂ) := by
    rw [← hdeB]; rcases hPB_dvd with ⟨q, hq⟩; exact ⟨dehomogC q, by rw [hq, map_mul]⟩
  have hp_not_unit : ¬ IsUnit p := fun hu ↦ by
    rcases mvPoly_isUnit_iff_eq_C.mp hu with ⟨c, hc, hpc⟩
    have hP_eq : P = MvPolynomial.C c * MvPolynomial.X 2 ^ dP := by
      refine eq_of_isHomogeneous_dehomogC_eq hP_hom ?_ ?_
      · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul
          ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow dP)
      · change p = _; rw [hpc]; simp [dehomogC]
    exact hnot_X2 (dvd_trans (by rw [hP_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) hPC_dvd)
  have hp_ne : p ≠ 0 := fun h0 ↦ hP_irr.ne_zero (eq_of_isHomogeneous_dehomogC_eq hP_hom
    (MvPolynomial.isHomogeneous_zero _ _ _) (by simpa [p] using h0))
  -- Also `¬ (X 0 + C M ∣ p)`? Actually we only need a zero `(x₀, y₀)` of `p` with `x₀ + M ≠ 0`!
  -- Any irreducible factor `q ∣ p` cannot be associated to `X 0 + C M`, because otherwise `(X 0 + C M) ∣ PA`,
  -- so `(X 0 + C M) ∣ fC`, so `fC(-M, y) ≡ 0`, contradicting `F(0, 1, 0) ≠ 0`!
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hp_not_unit hp_ne
  have hq_PA : q ∣ christopherPA fC (M : ℂ) (β : ℂ) := dvd_trans hq_dvd hp_PA
  have hq_PB : q ∣ christopherPB fC (M : ℂ) (α : ℂ) := dvd_trans hq_dvd hp_PB
  have hq_not_xM : ¬ (q ∣ MvPolynomial.X 0 + MvPolynomial.C (M : ℂ)) := fun hdvd ↦ by
    -- If `q ∣ X 0 + C M`, since `X 0 + C M` is irreducible (degree 1), `X 0 + C M ∣ q ∣ PA`!
    have hxM_irr : Irreducible (MvPolynomial.X 0 + MvPolynomial.C (M : ℂ) : MvPolynomial (Fin 2) ℂ) := by
      have hdeg1 : (MvPolynomial.X 0 + MvPolynomial.C (M : ℂ) : MvPolynomial (Fin 2) ℂ).totalDegree = 1 := by
        apply le_antisymm
        · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp))
        · have hmem : Finsupp.single (0 : Fin 2) 1 ∈
              (MvPolynomial.X 0 + MvPolynomial.C (M : ℂ) : MvPolynomial (Fin 2) ℂ).support := by
            rw [MvPolynomial.mem_support_iff]
            have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
              Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
            simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0]
          simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem
      refine ⟨fun hu ↦ by
        rcases mvPoly_isUnit_iff_eq_C.mp hu with ⟨c, _, hc⟩
        rw [hc, MvPolynomial.totalDegree_C] at hdeg1; omega, fun a b hab ↦ ?_⟩
      have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hab; rw [hab, MvPolynomial.totalDegree_zero] at hdeg1; omega
      have hb_ne : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hab; rw [hab, MvPolynomial.totalDegree_zero] at hdeg1; omega
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain ha_ne hb_ne
      rw [← hab, hdeg1] at hmul
      by_cases ha0 : a.totalDegree = 0
      · left; exact mvPoly_isUnit_iff_eq_C.mpr ⟨a.coeff 0, fun h0 ↦ ha_ne
          (by rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha0, h0, map_zero]),
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha0⟩
      · right; have hb0 : b.totalDegree = 0 := by omega
        exact mvPoly_isUnit_iff_eq_C.mpr ⟨b.coeff 0, fun h0 ↦ hb_ne
          (by rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb0, h0, map_zero]),
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb0⟩
    rcases hdvd with ⟨u, hu⟩
    rcases hxM_irr.isUnit_or_isUnit hu with hqu | hu'
    · exact hq_irr.not_isUnit hqu
    · have hxM_dvd_PA : (MvPolynomial.X 0 + MvPolynomial.C (M : ℂ)) ∣ christopherPA fC (M : ℂ) (β : ℂ) :=
        dvd_trans ⟨↑(hu'.unit⁻¹), by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ hq_PA
      rcases hxM_dvd_PA with ⟨s, hs⟩
      have hf_zero_M : ∀ y : ℂ, MvPolynomial.eval ![-(M : ℂ), y] fC = 0 := fun y ↦ by
        have he := congr_arg (MvPolynomial.eval ![-(M : ℂ), y]) hs
        simp only [christopherPA, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Matrix.cons_val_zero, neg_add_cancel, zero_mul, zero_add] at he
        exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hβ_ne)
      -- Contradicts `F(0, 1, 0) ≠ 0` (the `y^m` coeff of `y ↦ fC(-M, y)` is `F(0, 1, 0) ≠ 0`)!
      have hlim : Filter.Tendsto (fun R : ℝ ↦ MvPolynomial.eval ![-(M : ℂ), (R : ℂ)] fC / (R : ℂ) ^ m)
          Filter.atTop (nhds (MvPolynomial.eval ![0, 1, 0] F)) := by
        -- Use `norm_scaled_sub_homog_le` at `(u, v) = (-M / R, 1)` → actually just evaluate polynomial `y ↦ fC(-M, y)`:
        have hpy : ∀ y : ℂ, (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] fC).eval y = 0 := fun y ↦ by
          have hev : (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] fC).eval y =
              MvPolynomial.eval ![-(M : ℂ), y] fC := by
            suffices ∀ P : MvPolynomial (Fin 2) ℂ,
                (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] P).eval y =
                  MvPolynomial.eval ![-(M : ℂ), y] P from this fC
            intro P; induction P using MvPolynomial.induction_on with
            | C c => simp
            | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
            | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
          rw [hev, hf_zero_M y]
        have hpy0 : MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] fC = 0 :=
          Polynomial.funext fun y ↦ by rw [hpy y, Polynomial.eval_zero]
        exfalso
        have htop_c : (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] fC).coeff m =
            MvPolynomial.eval ![0, 1, 0] F := by
          have h1 : F.coeff (Finsupp.single 1 m) = MvPolynomial.eval ![0, 1, 0] F := by
            conv_lhs => rw [F.as_sum]
            conv_rhs => rw [F.as_sum]
            rw [map_sum, MvPolynomial.coeff_sum]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have hdeg := hF_hom (MvPolynomial.mem_support_iff.mp he)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hdeg
            simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
            rw [MvPolynomial.coeff_monomial, MvPolynomial.eval_monomial,
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, one_pow]
            by_cases he1 : e = Finsupp.single 1 m
            · rw [if_pos he1, he1]; simp
            · rw [if_neg he1]
              have h02 : e 0 ≠ 0 ∨ e 2 ≠ 0 := by
                by_contra h0; push Not at h0
                apply he1; ext i; fin_cases i <;> simp [h0.1, h0.2] <;> omega
              rcases h02 with h0 | h2 <;> [rw [zero_pow h0]; rw [zero_pow h2]] <;> ring
          rw [← h1, fC.as_sum, map_sum, Polynomial.finset_sum_coeff]
          have hfC_deg : fC.totalDegree ≤ m := (totalDegree_liftRtoC2_le f).trans hf
          have h2 : ∑ x ∈ fC.support, (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X]
              (MvPolynomial.monomial x (fC.coeff x))).coeff m = fC.coeff (Finsupp.single 1 m) := by
            by_cases hmem : Finsupp.single (1 : Fin 2) m ∈ fC.support
            · rw [Finset.sum_eq_single (Finsupp.single 1 m)]
              · simp [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
                  Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
              · intro e he hne
                have hle : e 0 + e 1 ≤ m := by
                  have h' := MvPolynomial.le_totalDegree he
                  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h'; omega
                have hne1 : e 1 ≠ m := fun hm1 ↦ hne (by ext i; fin_cases i <;> simp [hm1] <;> omega)
                simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
                  Polynomial.algebraMap_eq,
                  Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
                rw [show Polynomial.C (fC.coeff e) * (Polynomial.C (-(M : ℂ)) ^ e 0 * Polynomial.X ^ e 1) =
                    Polynomial.C (fC.coeff e * (-(M : ℂ)) ^ e 0) * Polynomial.X ^ e 1 by
                      rw [← map_pow, ← mul_assoc, ← map_mul],
                  Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne1.symm, mul_zero]
              · intro hnot; exact absurd hmem hnot
            · rw [MvPolynomial.notMem_support_iff.mp hmem]
              refine Finset.sum_eq_zero fun e he ↦ ?_
              have hle : e 0 + e 1 ≤ m := by
                have h' := MvPolynomial.le_totalDegree he
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h'; omega
              have hne1 : e 1 ≠ m := fun hm1 ↦ hmem (by
                have : e = Finsupp.single 1 m := by ext i; fin_cases i <;> simp [hm1] <;> omega
                rwa [← this])
              simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
                Polynomial.algebraMap_eq,
                Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              rw [show Polynomial.C (fC.coeff e) * (Polynomial.C (-(M : ℂ)) ^ e 0 * Polynomial.X ^ e 1) =
                  Polynomial.C (fC.coeff e * (-(M : ℂ)) ^ e 0) * Polynomial.X ^ e 1 by
                    rw [← map_pow, ← mul_assoc, ← map_mul],
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne1.symm, mul_zero]
          rw [h2]
          -- `fC.coeff (single 1 m) = (homogenizeC m f).coeff (single 1 m)`
          dsimp only [F]; unfold fC liftRtoC2 homogenizeC
          rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
          by_cases hmem : Finsupp.single (1 : Fin 2) m ∈ f.support
          · rw [Finset.sum_eq_single (Finsupp.single 1 m)]
            · rw [MvPolynomial.coeff_monomial, if_pos (by ext i; fin_cases i <;> simp)]; rfl
            · intro e _ hne
              rw [MvPolynomial.coeff_monomial, if_neg]
              intro hEq; apply hne
              have h0 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) hEq
              have h1 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 1) hEq
              simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1]
            · intro hnot; exact absurd hmem hnot
          · rw [MvPolynomial.notMem_support_iff.mp hmem, map_zero]
            symm; refine Finset.sum_eq_zero fun e he ↦ ?_
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro hEq; apply hmem
            have h0 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) hEq
            have h1 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 1) hEq
            simp at h0 h1
            have : e = Finsupp.single 1 m := by ext i; fin_cases i <;> simp [h0, h1]
            rwa [← this]
        rw [hpy0, Polynomial.coeff_zero] at htop_c
        exact hF010 htop_c.symm
      exact hF010 (by
        have hconst : (fun R : ℝ ↦ MvPolynomial.eval ![-(M : ℂ), (R : ℂ)] fC / (R : ℂ) ^ m) = fun _ ↦ 0 :=
          funext fun R ↦ by rw [hf_zero_M (R : ℂ), zero_div]
        rw [hconst] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds)
  -- Find a zero `(x₀, y₀)` of `q` with `x₀ + M ≠ 0`:
  have hex_zero : ∃ x₀ y₀ : ℂ, x₀ + (M : ℂ) ≠ 0 ∧ MvPolynomial.eval ![x₀, y₀] q = 0 := by
    by_cases hy : ∃ e ∈ q.support, 0 < e 1
    · rcases hy with ⟨e₁, he₁, he₁_pos⟩
      obtain ⟨e_max, he_max, hmax⟩ := Finset.exists_max_image q.support (fun e ↦ e 1) ⟨e₁, he₁⟩
      have hd_pos : 0 < e_max 1 := lt_of_lt_of_le he₁_pos (hmax e₁ he₁)
      let lc : Polynomial ℂ :=
        ∑ e ∈ q.support.filter (fun e ↦ e 1 = e_max 1),
          Polynomial.C (q.coeff e) * Polynomial.X ^ (e 0)
      have hlc_ne : lc ≠ 0 := by
        intro h0
        have hc := congr_arg (fun r : Polynomial ℂ ↦ r.coeff (e_max 0)) h0
        rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff, Finset.sum_eq_single e_max] at hc
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
          exact MvPolynomial.mem_support_iff.mp he_max hc
        · intro e he hne
          have he1' : e 1 = e_max 1 := (Finset.mem_filter.mp he).2
          have hne0 : e 0 ≠ e_max 0 := fun h0 ↦ hne (by ext i; fin_cases i <;> simp [h0, he1'])
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne0.symm]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨he_max, rfl⟩ :
            e_max ∈ q.support.filter (fun e ↦ e 1 = e_max 1)) hnot
      obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (insert (-(M : ℂ)) lc.roots.toFinset)
      have hxM : x₀ + (M : ℂ) ≠ 0 := by
        intro h0; apply hx₀
        rw [show x₀ = -(M : ℂ) by linear_combination h0]
        exact Finset.mem_insert_self _ _
      have hlc_x0 : lc.eval x₀ ≠ 0 := fun h0 ↦ hx₀ (Finset.mem_insert_of_mem
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlc_ne).mpr h0)))
      let py : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] q
      have hpy_coeff : py.coeff (e_max 1) = lc.eval x₀ := by
        dsimp only [py, lc]
        conv_lhs => rw [q.as_sum, map_sum, Polynomial.finset_sum_coeff]
        rw [Polynomial.eval_finset_sum,
          ← Finset.sum_filter_add_sum_filter_not q.support (fun e ↦ e 1 = e_max 1)]
        have hrest : ∑ e ∈ q.support.filter (fun e ↦ ¬ e 1 = e_max 1),
            ((MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X])
              (MvPolynomial.monomial e (q.coeff e))).coeff (e_max 1) = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hne1 : e 1 ≠ e_max 1 := (Finset.mem_filter.mp he).2
          simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
            Polynomial.algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          rw [show Polynomial.C (q.coeff e) * (Polynomial.C x₀ ^ e 0 * Polynomial.X ^ e 1) =
              Polynomial.C (q.coeff e * x₀ ^ e 0) * Polynomial.X ^ e 1 by
                rw [← map_pow, ← mul_assoc, ← map_mul],
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne1.symm, mul_zero]
        rw [hrest, add_zero]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he1' : e 1 = e_max 1 := (Finset.mem_filter.mp he).2
        simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [show Polynomial.C (q.coeff e) * (Polynomial.C x₀ ^ e 0 * Polynomial.X ^ e 1) =
            Polynomial.C (q.coeff e * x₀ ^ e 0) * Polynomial.X ^ e 1 by
              rw [← map_pow, ← mul_assoc, ← map_mul],
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos he1'.symm, mul_one]
      have hpy_ne : py ≠ 0 := fun h0 ↦ hlc_x0 (by rw [← hpy_coeff, h0, Polynomial.coeff_zero])
      have hpy_deg : 0 < py.degree := by
        rw [Polynomial.degree_eq_natDegree hpy_ne]
        have hle := Polynomial.le_natDegree_of_ne_zero (by rw [hpy_coeff]; exact hlc_x0)
        exact_mod_cast (by omega : 0 < py.natDegree)
      obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root py (ne_of_gt hpy_deg)
      refine ⟨x₀, y₀, hxM, ?_⟩
      have hev : py.eval y₀ = MvPolynomial.eval ![x₀, y₀] q := by
        suffices ∀ P : MvPolynomial (Fin 2) ℂ,
            (MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] P).eval y₀ =
              MvPolynomial.eval ![x₀, y₀] P from this q
        intro P; induction P using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
      exact hev ▸ Polynomial.IsRoot.def.mp hy₀
    · -- `q` depends only on `X 0`; since `q` is irreducible and `¬ (q ∣ X 0 + C M)`,
      -- `q` has a root `x₀ ≠ -M`!
      push Not at hy
      let px : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] q
      have hq_eq_px : q = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) px := by
        conv_lhs => rw [q.as_sum]
        conv_rhs => dsimp only [px]; rw [q.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he1 : e 1 = 0 := Nat.le_zero.mp (hy e he)
        simp only [px, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, he1, pow_zero, mul_one,
          map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
        refine congr_arg (fun s ↦ MvPolynomial.monomial s (q.coeff e)) ?_
        ext i; fin_cases i <;> simp [he1]
      have hpx_deg : 0 < px.degree := by
        by_contra hle; push Not at hle
        have h0 : px.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hle
        have hpxC : px = Polynomial.C (px.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hqC : q = MvPolynomial.C (px.coeff 0) := by rw [hq_eq_px, hpxC]; simp
        exact hq_irr.not_isUnit (mvPoly_isUnit_iff_eq_C.mpr ⟨px.coeff 0,
          fun hc ↦ hq_irr.ne_zero (by rw [hqC, hc, map_zero]), hqC⟩)
      obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root px (ne_of_gt hpx_deg)
      have hxM : x₀ + (M : ℂ) ≠ 0 := by
        intro h0
        have hx0M : x₀ = -(M : ℂ) := by linear_combination h0
        have hdvd_px : Polynomial.X - Polynomial.C (-(M : ℂ)) ∣ px :=
          Polynomial.dvd_iff_isRoot.mpr (hx0M ▸ hx₀)
        rcases hdvd_px with ⟨r, hr⟩
        have hq_div : MvPolynomial.X 0 + MvPolynomial.C (M : ℂ) ∣ q := by
          refine ⟨Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) r, ?_⟩
          rw [hq_eq_px, hr, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
          simp [sub_neg_eq_add]
        rcases hq_div with ⟨s, hs⟩
        rcases hq_irr.isUnit_or_isUnit hs with hu | hu
        · -- `X 0 + C M` is not a unit!
          rcases mvPoly_isUnit_iff_eq_C.mp hu with ⟨c, _, hc⟩
          have h1 := congr_arg (fun t ↦ t.coeff (Finsupp.single 0 1)) hc
          have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
            Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0] at h1
        · exact hq_not_xM ⟨↑(hu.unit⁻¹), by rw [hs, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
      refine ⟨x₀, 0, hxM, ?_⟩
      rw [hq_eq_px]
      have hev : ∀ r : Polynomial ℂ, MvPolynomial.eval ![x₀, 0] (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) r) =
          r.eval x₀ := fun r ↦ by
        induction r using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
      rw [hev, Polynomial.IsRoot.def.mp hx₀]
  obtain ⟨x₀, y₀, hxM, hq0⟩ := hex_zero
  rcases hq_PA with ⟨u, hu⟩
  rcases hq_PB with ⟨v, hv⟩
  have hPA0 : MvPolynomial.eval ![x₀, y₀] (christopherPA fC (M : ℂ) (β : ℂ)) = 0 := by
    rw [hu, map_mul, hq0, zero_mul]
  have hPB0 : MvPolynomial.eval ![x₀, y₀] (christopherPB fC (M : ℂ) (α : ℂ)) = 0 := by
    rw [hv, map_mul, hq0, zero_mul]
  have hdet0 : christopherDetJ fC (M : ℂ) (α : ℂ) (β : ℂ) x₀ y₀ = 0 := by
    unfold christopherDetJ
    rw [hu, hv]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hq0, mul_zero, zero_mul,
      add_zero, zero_add]
    ring
  exact hdet_ne x₀ y₀ hxM hPA0 hPB0 hdet0

/-! ## 5. Main Sharpness Reduction for `m ≥ 2` -/

/-- **Theorem 1.2 Sharpness Reduction (`m ≥ 2`)**: Given any real polynomial `f₀` of degree `≤ m`
carrying `Hnodal m` pairwise disjoint `SmoothOval`s, Christopher's construction yields a standard
degree-`m` planar vector field `X` inducing a saturated degree-`m` foliation `ω` with only
non-dicritical singularities and **exact** algebraic limit cycle count `Hnodal m`. -/
theorem theorem_1_2_sharpness_of_harnack_curve {m : ℕ} (hm : 2 ≤ m)
    (f₀ : MvPolynomial (Fin 2) ℝ) (hf₀_deg : f₀.totalDegree ≤ m)
    (O₀ : Fin (Hnodal m) → SmoothOval f₀)
    (hdisj₀ : ∀ i j : Fin (Hnodal m), i ≠ j →
      Disjoint (Set.range (O₀ i).γ) (Set.range (O₀ j).γ)) :
    ∃ (X : PlanarPolyVF) (m' : ℕ) (ω : HomogOneForm m'),
      X.IsStandardDeg m ∧ m' ≤ m ∧ X.InducesSaturatedFoliation m m' ω ∧
      (∀ F : MvPolynomial (Fin 3) ℂ, ∀ n, F.IsHomogeneous n → F ≠ 0 → Squarefree F →
        ω.IsInvariantCurve F → ω.IsNonDicriticalCurve F) ∧
      X.algebraicLimitCycleSet.Finite ∧ X.algebraicLimitCycleSet.ncard = Hnodal m := by
  classical
  -- Step 1: Generic perturbation of `f₀` preserving all `Hnodal m` disjoint `SmoothOval`s:
  obtain ⟨f, O, hf_deg, hdisj, hF100, hF010, hF_simple, hCrit_fin, hMorse, hF_smooth,
    hFfy_fin, hFyy_fin⟩ := perturb_harnack_generic hm f₀ hf₀_deg O₀ hdisj₀
  have hf_deg_le : f.totalDegree ≤ m := le_of_eq hf_deg
  set F : MvPolynomial (Fin 3) ℂ := homogenizeC m f
  have hF_hom : F.IsHomogeneous m := homogenizeC_isHomogeneous hf_deg_le
  set fC : MvPolynomial (Fin 2) ℂ := liftRtoC2 f
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, MvPolynomial.totalDegree_zero] at hf_deg; omega
  -- Step 2: Reparameterize each `O i` to a Hamiltonian periodic orbit `(T_H i, γ_H i)`:
  have hham : ∀ i : Fin (Hnodal m), ∃ (T_H : ℝ) (γ_H : ℝ → ℝ × ℝ),
      0 < T_H ∧
      (∀ s, HasDerivAt (fun u ↦ (γ_H u).1) (-MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 1 f)) s) ∧
      (∀ s, HasDerivAt (fun u ↦ (γ_H u).2) (MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 0 f)) s) ∧
      (∀ s, γ_H (s + T_H) = γ_H s) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) T_H, γ_H s ≠ γ_H 0) ∧
      (∀ s, MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] f = 0) ∧
      Set.range γ_H = Set.range (O i).γ ∧
      ∫ s in (0 : ℝ)..T_H, (γ_H s).2 * (-MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 1 f)) ≠ 0 :=
    fun i ↦ smoothOval_to_hamiltonian_reparam f (O i)
  choose T_H γ_H hTH_pos hdxH hdyH hshiftH hminH honH hrangeH hareaH using hham
  -- Step 3: Pick large `M : ℝ` via `exists_large_M_all_integrals_ne_zero` avoiding the 3 finite sets:
  have hcont_γH : ∀ i, Continuous (γ_H i) := fun i ↦
    (continuous_iff_continuousAt.mpr fun s ↦ (hdxH i s).continuousAt).prodMk
      (continuous_iff_continuousAt.mpr fun s ↦ (hdyH i s).continuousAt)
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_large_M_all_integrals_ne_zero T_H γ_H
    (fun i s ↦ -MvPolynomial.eval ![(γ_H i s).1, (γ_H i s).2] (pderiv 1 f))
    (fun i s ↦ MvPolynomial.eval ![(γ_H i s).1, (γ_H i s).2] (pderiv 0 f))
    hTH_pos hdxH hdyH
    (fun i ↦ ((continuous_eval_mv2 (pderiv 1 f)).comp (hcont_γH i)).neg)
    (fun i ↦ (continuous_eval_mv2 (pderiv 0 f)).comp (hcont_γH i))
    hshiftH hareaH
  let B_bad : Finset ℝ :=
    insert (0 : ℝ) ((hCrit_fin.toFinset ∪ (hFfy_fin.toFinset ∪ hFyy_fin.toFinset)).image (fun p : ℂ × ℂ ↦ ‖p.1‖))
  let M : ℝ := max M₀ ((B_bad.sup' ⟨0, Finset.mem_insert_self _ _⟩ id) + 1)
  have hM_ge : M₀ ≤ M := le_max_left _ _
  have hM_gt_bad : ∀ p ∈ hCrit_fin.toFinset ∪ (hFfy_fin.toFinset ∪ hFyy_fin.toFinset),
      p.1 + (M : ℂ) ≠ 0 := fun p hp h0 ↦ by
    have hnorm : ‖p.1‖ = |M| := by
      have hp1 : p.1 = -(M : ℂ) := by linear_combination h0
      rw [hp1, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hle : ‖p.1‖ ≤ B_bad.sup' ⟨0, Finset.mem_insert_self _ _⟩ id :=
      Finset.le_sup' (f := id)
        (show ‖p.1‖ ∈ B_bad from Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos hM_ge
    rw [abs_of_pos hM_pos] at hnorm
    have h2 : B_bad.sup' ⟨0, Finset.mem_insert_self _ _⟩ id + 1 ≤ M := le_max_right _ _
    linarith
  have hCrit_M : ∀ x₀ y₀ : ℂ, MvPolynomial.eval ![x₀, y₀] (pderiv 0 fC) = 0 →
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) = 0 → x₀ + (M : ℂ) ≠ 0 := fun x₀ y₀ h0 h1 ↦
    hM_gt_bad (x₀, y₀) (Finset.mem_union_left _ (hCrit_fin.mem_toFinset.mpr ⟨h0, h1⟩))
  have hF_M_fy : ∀ y₀ : ℂ, MvPolynomial.eval ![-(M : ℂ), y₀] fC = 0 →
      MvPolynomial.eval ![-(M : ℂ), y₀] (pderiv 1 fC) ≠ 0 := fun y₀ hf0 hfy0 ↦
    hM_gt_bad (-(M : ℂ), y₀)
      (Finset.mem_union_right _ (Finset.mem_union_left _ (hFfy_fin.mem_toFinset.mpr ⟨hf0, hfy0⟩)))
      (by ring)
  have hFyy_M : ∀ y₀ : ℂ, MvPolynomial.eval ![-(M : ℂ), y₀] (pderiv 1 fC) = 0 →
      MvPolynomial.eval ![-(M : ℂ), y₀] (pderiv 1 (pderiv 1 fC)) ≠ 0 := fun y₀ hfy0 hfyy0 ↦
    hM_gt_bad (-(M : ℂ), y₀)
      (Finset.mem_union_right _ (Finset.mem_union_right _ (hFyy_fin.mem_toFinset.mpr ⟨hfy0, hfyy0⟩)))
      (by ring)
  -- Step 4: Non-escape + small `β` compactness + choose irrational `β < 0`:
  obtain ⟨R₁, δ_inf, c_ratio, hR₁_pos, hδ_inf_pos, hc_ratio_pos, hbounded⟩ :=
    type1_bounded_of_small_params hm hf_deg_le M hF100 hF010 hF_simple
  obtain ⟨δ_β, hδ_β_pos, hdet_β⟩ :=
    exists_delta_beta_detJ_ne_zero fC M R₁ hR₁_pos hCrit_M hMorse hFyy_M
  let δ_b : ℝ := min δ_inf (min δ_β (1 / 2))
  have hδ_b_pos : 0 < δ_b := lt_min hδ_inf_pos (lt_min hδ_β_pos (by norm_num))
  obtain ⟨K_β, hK_β⟩ := exists_nat_gt (Real.sqrt 2 / δ_b)
  have hK_β_pos : (0 : ℝ) < (K_β : ℝ) := lt_of_le_of_lt (by positivity) hK_β
  set β : ℝ := -(Real.sqrt 2 / (K_β : ℝ))
  have hβ_neg : β < 0 := neg_lt_zero.mpr (div_pos (Real.sqrt_pos.mpr (by norm_num)) hK_β_pos)
  have hβ_abs_lt : |β| < δ_b := by
    rw [abs_neg, abs_of_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) hK_β_pos)]
    exact (div_lt_iff₀ hK_β_pos).mpr (by have := (div_lt_iff₀ hδ_b_pos).mp hK_β; linarith)
  have hβ_irr : Irrational β := by
    have hq : ((K_β : ℚ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hK_β_pos
    have h1 : Irrational (Real.sqrt 2 / ((K_β : ℚ) : ℝ)) :=
      irrational_sqrt_two.div_ratCast (by exact_mod_cast ne_of_gt hK_β_pos)
    simpa [β] using h1.neg
  have hmb_pos : 0 < (m : ℝ) + β := by
    have h1 : |β| < 1 / 2 := lt_of_lt_of_le hβ_abs_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [(abs_lt.mp h1).1]
  have hβ_lt_inf : |β| < δ_inf := lt_of_lt_of_le hβ_abs_lt (min_le_left _ _)
  have hβ_lt_det : |β| < δ_β := lt_of_lt_of_le hβ_abs_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  -- Step 5: Small `α` compactness + avoid countable resonances (`hType2`, `hType3a_res`):
  obtain ⟨δ_α, hδ_α_pos, hα_good⟩ :=
    exists_delta_alpha_type1_and_3b hm hf_deg_le M β R₁ δ_inf c_ratio hR₁_pos hβ_neg hmb_pos
      hβ_lt_inf hc_ratio_pos hF010 hF_M_fy
      (fun α hα ↦ hbounded α β hβ_lt_inf hα)
      (hdet_β β (abs_pos.mpr (ne_of_lt hβ_neg)) hβ_lt_det)
  -- Countable resonance set for `hType2` and `hType3a_res`:
  let pM : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] fC
  let pInf : Polynomial ℂ := topPoly1 F
  let S_res2 : Set ℝ :=
    ⋃ (y₀ : pM.roots.toFinset) (r : ℕ) (s : ℕ),
      {α : ℝ | (s : ℂ) * (-MvPolynomial.eval ![-(M : ℂ), y₀.1] (pderiv 1 fC)) =
        (r : ℂ) * ((α : ℂ) * MvPolynomial.eval ![-(M : ℂ), y₀.1] (pderiv 0 fC) +
          (β : ℂ) * MvPolynomial.eval ![-(M : ℂ), y₀.1] (pderiv 1 fC)) ∧ 1 ≤ r ∧ 1 ≤ s}
  let S_res3 : Set ℝ :=
    ⋃ (u₀ : pInf.roots.toFinset) (r : ℕ) (s : ℕ),
      {α : ℝ | (s : ℂ) * (((m : ℂ) + (β : ℂ)) - (α : ℂ) / u₀.1) = (r : ℂ) ∧ 1 ≤ r ∧ 1 ≤ s}
  have hS2_cnt : S_res2.Countable := by
    refine Set.countable_iUnion fun y₀ ↦ Set.countable_iUnion fun r ↦ Set.countable_iUnion fun s ↦ ?_
    refine Set.Subsingleton.countable fun α₁ h1 α₂ h2 ↦ ?_
    rcases h1 with ⟨heq1, hr, hs⟩; rcases h2 with ⟨heq2, _, _⟩
    by_cases hfx0 : MvPolynomial.eval ![-(M : ℂ), y₀.1] (pderiv 0 fC) = 0
    · -- Impossible since `β` is irrational and `f_y(-M, y₀) ≠ 0`!
      exfalso
      have hy_root : MvPolynomial.eval ![-(M : ℂ), y₀.1] fC = 0 := by
        have hpM_ne : pM ≠ 0 := by
          intro h0
          -- `pM.coeff m = F(0, 1, 0) ≠ 0`!
          have hev : ∀ y : ℂ, MvPolynomial.eval ![-(M : ℂ), y] fC = 0 := fun y ↦ by
            have h1 : pM.eval y = MvPolynomial.eval ![-(M : ℂ), y] fC := by
              suffices ∀ P : MvPolynomial (Fin 2) ℂ,
                  (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] P).eval y =
                    MvPolynomial.eval ![-(M : ℂ), y] P from this fC
              intro P; induction P using MvPolynomial.induction_on with
              | C c => simp
              | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
              | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
            rw [← h1, h0, Polynomial.eval_zero]
          have hfy0 : MvPolynomial.eval ![-(M : ℂ), 0] (pderiv 1 fC) = 0 := by
            have h1 : pM.derivative.eval 0 = MvPolynomial.eval ![-(M : ℂ), 0] (pderiv 1 fC) := by
              suffices ∀ P : MvPolynomial (Fin 2) ℂ,
                  (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] P).derivative.eval 0 =
                    MvPolynomial.eval ![-(M : ℂ), 0] (pderiv 1 P) from this fC
              intro P; induction P using MvPolynomial.induction_on with
              | C c => simp
              | add a b ha hb => rw [map_add, Polynomial.derivative_add, Polynomial.eval_add, map_add, map_add, ha, hb]
              | mul_X a i ha =>
                have hmul : MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] (a * MvPolynomial.X i) =
                    MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] a *
                    MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] (MvPolynomial.X i) := map_mul _ _ _
                have hev_a : (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] a).eval 0 =
                    MvPolynomial.eval ![-(M : ℂ), 0] a := by
                  suffices ∀ Q : MvPolynomial (Fin 2) ℂ,
                      (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] Q).eval 0 =
                        MvPolynomial.eval ![-(M : ℂ), 0] Q from this a
                  intro Q; induction Q using MvPolynomial.induction_on with
                  | C c => simp
                  | add x y hx hy => rw [map_add, Polynomial.eval_add, map_add, hx, hy]
                  | mul_X x j hx => rw [map_mul, Polynomial.eval_mul, map_mul, hx]; fin_cases j <;> simp
                rw [hmul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
                  Polynomial.eval_mul, ha, hev_a]
                simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, map_add, map_mul]
                fin_cases i <;> simp <;> ring
            rw [← h1, h0, Polynomial.derivative_zero, Polynomial.eval_zero]
          exact hF_M_fy 0 (hev 0) hfy0
        have hroot := (Polynomial.mem_roots hpM_ne).mp (Multiset.mem_toFinset.mp y₀.2)
        have h1 : pM.eval y₀.1 = MvPolynomial.eval ![-(M : ℂ), y₀.1] fC := by
          suffices ∀ P : MvPolynomial (Fin 2) ℂ,
              (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] P).eval y₀.1 =
                MvPolynomial.eval ![-(M : ℂ), y₀.1] P from this fC
          intro P; induction P using MvPolynomial.induction_on with
          | C c => simp
          | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
          | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
        exact h1 ▸ Polynomial.IsRoot.def.mp hroot
      have hfy_ne : MvPolynomial.eval ![-(M : ℂ), y₀.1] (pderiv 1 fC) ≠ 0 := hF_M_fy y₀.1 hy_root
      rw [hfx0, mul_zero, zero_add] at heq1
      have hcancel : (-(s : ℂ) - (r : ℂ) * (β : ℂ)) * MvPolynomial.eval ![-(M : ℂ), y₀.1] (pderiv 1 fC) = 0 := by
        linear_combination heq1
      have h0 := (mul_eq_zero.mp hcancel).resolve_right hfy_ne
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.mul_re,
        Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.zero_re] at hre
      have hβ_rat : (((-(s : ℚ) / (r : ℚ) : ℚ) : ℝ)) = β := by
        push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0)]; linarith
      exact hβ_irr ⟨-(s : ℚ) / (r : ℚ), hβ_rat⟩
    · have hdiff : (r : ℂ) * MvPolynomial.eval ![-(M : ℂ), y₀.1] (pderiv 0 fC) * ((α₁ : ℂ) - (α₂ : ℂ)) = 0 := by
        linear_combination heq2 - heq1
      have hsub := (mul_eq_zero.mp hdiff).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hfx0)
      exact Complex.ofReal_injective (sub_eq_zero.mp hsub)
  have hS3_cnt : S_res3.Countable := by
    refine Set.countable_iUnion fun u₀ ↦ Set.countable_iUnion fun r ↦ Set.countable_iUnion fun s ↦ ?_
    refine Set.Subsingleton.countable fun α₁ h1 α₂ h2 ↦ ?_
    rcases h1 with ⟨heq1, hr, hs⟩; rcases h2 with ⟨heq2, _, _⟩
    have hu_ne : u₀.1 ≠ 0 := by
      intro h0
      have hpInf_ne : pInf ≠ 0 := fun hz ↦ hF100 (by
        have := topPoly1_coeff_top hF_hom; dsimp only [pInf] at hz
        rw [hz, Polynomial.coeff_zero] at this; exact this.symm)
      have hroot := (Polynomial.mem_roots hpInf_ne).mp (Multiset.mem_toFinset.mp u₀.2)
      rw [Polynomial.IsRoot.def, eval_topPoly1, h0] at hroot
      exact hF010 hroot
    have hdiff : (s : ℂ) * (((α₂ : ℂ) - (α₁ : ℂ)) / u₀.1) = 0 := by
      linear_combination heq1 - heq2
    have hsub := (div_eq_zero_iff.mp ((mul_eq_zero.mp hdiff).resolve_left
      (Nat.cast_ne_zero.mpr (by omega)))).resolve_right hu_ne
    exact (Complex.ofReal_injective (sub_eq_zero.mp hsub)).symm
  obtain ⟨α, hα_mem, hα_not⟩ := exists_Ioo_pos_notMem_countable hδ_α_pos (hS2_cnt.union hS3_cnt)
  have hα_pos : 0 < α := hα_mem.1
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hα_abs : |α| < δ_α := by rw [abs_of_pos hα_pos]; exact hα_mem.2
  obtain ⟨hType3b_F0, hType3b_small, hType1_det⟩ := hα_good α hα_abs
  -- Step 6: Assemble `X = christopherVF f M α β` and `ω = christopherForm F hF_hom M α β`!
  set X : PlanarPolyVF := christopherVF f M α β
  set ω : HomogOneForm m := christopherForm F hF_hom (M : ℂ) (α : ℂ) (β : ℂ)
  have hstd : X.IsStandardDeg m := by
    refine christopherVF_isStandardDeg (by omega) hf_deg M α β ?_
    have hcoeff_ne : f.coeff (Finsupp.single 0 m) ≠ 0 := by
      intro h0
      apply hF100
      have h1 : MvPolynomial.eval ![1, 0, 0] F = ((f.coeff (Finsupp.single 0 m) : ℝ) : ℂ) := by
        unfold F homogenizeC
        rw [map_sum]
        by_cases hmem : Finsupp.single (0 : Fin 2) m ∈ f.support
        · rw [Finset.sum_eq_single (Finsupp.single 0 m)]
          · simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_three]
          · intro e he hne
            have hle : e 0 + e 1 ≤ m := by
              have h' := MvPolynomial.le_totalDegree he
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h'; omega
            rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_three]
            simp only [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
              add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, one_pow, one_mul]
            have h12 : e 1 ≠ 0 ∨ m - (e 0 + e 1) ≠ 0 := by
              by_contra ha; push Not at ha
              apply hne; ext i; fin_cases i <;> simp [ha.1] <;> omega
            rcases h12 with h1 | h2 <;> [rw [zero_pow h1]; rw [zero_pow h2]] <;> ring
          · intro hnot; exact absurd hmem hnot
        · rw [MvPolynomial.notMem_support_iff.mp hmem, Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hle : e 0 + e 1 ≤ m := by
            have h' := MvPolynomial.le_totalDegree he
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h'; omega
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
            add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, one_pow, one_mul]
          have h12 : e 1 ≠ 0 ∨ m - (e 0 + e 1) ≠ 0 := by
            by_contra ha; push Not at ha
            apply hmem
            have : e = Finsupp.single 0 m := by ext i; fin_cases i <;> simp [ha.1] <;> omega
            rwa [← this]
          rcases h12 with h1 | h2 <;> [rw [zero_pow h1]; rw [zero_pow h2]] <;> ring
      rw [h1, h0, Complex.ofReal_zero]
    have hsum : (m : ℝ) * f.coeff (Finsupp.single 0 m) + β * f.coeff (Finsupp.single 0 m) =
        ((m : ℝ) + β) * f.coeff (Finsupp.single 0 m) := by ring
    rw [hsum]
    exact mul_ne_zero (ne_of_gt hmb_pos) hcoeff_ne
  have hsat : ω.IsSaturated :=
    christopherForm_isSaturated_of_detJ_ne_zero hm hf_deg_le M α β (ne_of_lt hβ_neg) (ne_of_gt hmb_pos) hF100 hF010
      (fun x₀ y₀ hxM hPA hPB ↦ (hType1_det x₀ y₀ hxM hPA hPB).1)
  have hind : X.InducesSaturatedFoliation m m ω :=
    christopherVF_inducesSaturatedFoliation (by omega) hf_deg_le M α β hsat
  have hnd_global : ∀ p : Fin 3 → ℂ, ω.IsSingularAt p → ω.IsNonDicriticalAt p := by
    have hde_eq : MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)] F = fC :=
      dehomogC_homogenizeC m f
    refine christopherForm_isNonDicritical_global F hF_hom (M : ℂ) α β hmb_pos hβ_neg hF100 hF010
      (by simpa only [hde_eq] using hF_smooth) ?_ ?_ hF_simple ?_ hType3b_F0 hType3b_small
    · intro x₀ y₀ hxM hPA hPB
      rw [hde_eq] at hPA hPB
      obtain ⟨hd_ne, htau⟩ := hType1_det x₀ y₀ hxM hPA hPB
      exact christopherForm_nonDicritical_Z1_fne0 F hF_hom (M : ℂ) (α : ℂ) (β : ℂ) x₀ y₀
        (by simpa only [hde_eq, christopherPA, fC] using hPA)
        (by simpa only [hde_eq, christopherPB, fC] using hPB) hxM
        (by simpa only [hde_eq, christopherDetJ, christopherPA, christopherPB, fC] using hd_ne)
        (by simpa only [hde_eq, christopherDetJ, christopherPA, christopherPB, fC] using htau)
    · intro y₀ hy₀ r s hr hs heq
      rw [hde_eq] at hy₀ heq
      have hpM_ne : pM ≠ 0 := by
        intro h0
        have hev : ∀ y : ℂ, MvPolynomial.eval ![-(M : ℂ), y] fC = 0 := fun y ↦ by
          have h1 : pM.eval y = MvPolynomial.eval ![-(M : ℂ), y] fC := by
            suffices ∀ P : MvPolynomial (Fin 2) ℂ,
                (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] P).eval y =
                  MvPolynomial.eval ![-(M : ℂ), y] P from this fC
            intro P; induction P using MvPolynomial.induction_on with
            | C c => simp
            | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
            | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
          rw [← h1, h0, Polynomial.eval_zero]
        have hfy0 : MvPolynomial.eval ![-(M : ℂ), 0] (pderiv 1 fC) = 0 := by
          have h1 : pM.derivative.eval 0 = MvPolynomial.eval ![-(M : ℂ), 0] (pderiv 1 fC) := by
            suffices ∀ P : MvPolynomial (Fin 2) ℂ,
                (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] P).derivative.eval 0 =
                  MvPolynomial.eval ![-(M : ℂ), 0] (pderiv 1 P) from this fC
            intro P; induction P using MvPolynomial.induction_on with
            | C c => simp
            | add a b ha hb => rw [map_add, Polynomial.derivative_add, Polynomial.eval_add, map_add, map_add, ha, hb]
            | mul_X a i ha =>
              have hmul : MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] (a * MvPolynomial.X i) =
                  MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] a *
                  MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] (MvPolynomial.X i) := map_mul _ _ _
              have hev_a : (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] a).eval 0 =
                  MvPolynomial.eval ![-(M : ℂ), 0] a := by
                suffices ∀ Q : MvPolynomial (Fin 2) ℂ,
                    (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] Q).eval 0 =
                      MvPolynomial.eval ![-(M : ℂ), 0] Q from this a
                intro Q; induction Q using MvPolynomial.induction_on with
                | C c => simp
                | add x y hx hy => rw [map_add, Polynomial.eval_add, map_add, hx, hy]
                | mul_X x j hx => rw [map_mul, Polynomial.eval_mul, map_mul, hx]; fin_cases j <;> simp
              rw [hmul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_mul, ha, hev_a]
              simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, map_add, map_mul]
              fin_cases i <;> simp <;> ring
          rw [← h1, h0, Polynomial.derivative_zero, Polynomial.eval_zero]
        exact hF_M_fy 0 (hev 0) hfy0
      have hy_mem : y₀ ∈ pM.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpM_ne, Polynomial.IsRoot.def]
        have h1 : pM.eval y₀ = MvPolynomial.eval ![-(M : ℂ), y₀] fC := by
          suffices ∀ P : MvPolynomial (Fin 2) ℂ,
              (MvPolynomial.aeval ![Polynomial.C (-(M : ℂ)), Polynomial.X] P).eval y₀ =
                MvPolynomial.eval ![-(M : ℂ), y₀] P from this fC
          intro P; induction P using MvPolynomial.induction_on with
          | C c => simp
          | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
          | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
        rw [h1, hy₀]
      apply hα_not
      left
      exact Set.mem_iUnion.mpr ⟨⟨y₀, hy_mem⟩, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨s, heq, hr, hs⟩⟩⟩
    · intro u₀ hu₀ r s hr hs heq
      have hpInf_ne : pInf ≠ 0 := fun hz ↦ hF100 (by
        have := topPoly1_coeff_top hF_hom; dsimp only [pInf] at hz
        rw [hz, Polynomial.coeff_zero] at this; exact this.symm)
      have hu_mem : u₀ ∈ pInf.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpInf_ne, Polynomial.IsRoot.def, eval_topPoly1]
        exact hu₀
      apply hα_not
      right
      exact Set.mem_iUnion.mpr ⟨⟨u₀, hu_mem⟩, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨s, heq, hr, hs⟩⟩⟩
  have hnd_all : ∀ G : MvPolynomial (Fin 3) ℂ, ∀ n, G.IsHomogeneous n → G ≠ 0 → Squarefree G →
      ω.IsInvariantCurve G → ω.IsNonDicriticalCurve G :=
    fun G _ _ hG_ne hG_sqf hG_inv ↦ ⟨hG_ne, hG_sqf, hG_inv, fun p _ hsing ↦ hnd_global p hsing⟩
  -- Step 7: Upper bound (`≤ Hnodal m`) + Lower bound (`≥ Hnodal m` from the `Hnodal m` ovals):
  obtain ⟨hfin, hle⟩ := theorem_1_2_standard_upper_bound (by omega) X m ω hstd le_rfl hind hnd_all
  have hge : Hnodal m ≤ X.algebraicLimitCycleSet.ncard := by
    have horb : ∀ i : Fin (Hnodal m), Set.range (O i).γ ∈ X.algebraicLimitCycleSet := fun i ↦ by
      obtain ⟨hposM, hint_ne⟩ := hM₀ M hM_ge i
      obtain ⟨T, γ, hper, hrange_eq, hint_eq⟩ :=
        hamiltonian_reparam_isPeriodicOrbit f M α β (hTH_pos i) (hdxH i) (hdyH i)
          (hshiftH i) (hminH i) (honH i) hposM
      have hrange_O : Set.range γ = Set.range (O i).γ := hrange_eq.trans (hrangeH i)
      have hon_γ : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0 := fun t ↦ by
        have hmem : γ t ∈ Set.range (O i).γ := hrange_O ▸ ⟨t, rfl⟩
        rcases hmem with ⟨u, hu⟩
        rw [← hu]; exact (O i).hon u
      have hposM_γ : ∀ t, 0 < (γ t).1 + M := fun t ↦ by
        have hmem : γ t ∈ Set.range (γ_H i) := hrange_eq ▸ ⟨t, rfl⟩
        rcases hmem with ⟨s, hs⟩
        rw [← hs]; exact hposM s
      have halc : X.IsAlgebraicLimitCycle T γ :=
        christopherVF_oval_isAlgebraicLimitCycle f hf_ne M α β hα_ne hper hon_γ hposM_γ
          (hint_eq ▸ hint_ne) (O i).W (O i).hW_open (hrange_O ▸ (O i).hγW)
          (fun p hp hf0 ↦ hrange_O.symm ▸ (O i).hW_isol p hp hf0)
      exact ⟨T, γ, halc, hrange_O.symm⟩
    have hinj : Function.Injective (fun i : Fin (Hnodal m) ↦ Set.range (O i).γ) := fun i j hEq ↦ by
      by_contra hne
      have hdisj_ij := hdisj i j hne
      have hmem : (O i).γ 0 ∈ Set.range (O j).γ := by
        dsimp only at hEq; rw [← hEq]; exact ⟨0, rfl⟩
      exact Set.disjoint_left.mp hdisj_ij ⟨0, rfl⟩ hmem
    have hsub : (Finset.univ.image (fun i : Fin (Hnodal m) ↦ Set.range (O i).γ) : Set (Set (ℝ × ℝ))) ⊆
        X.algebraicLimitCycleSet := by
      intro s hs
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hs
      rcases hs with ⟨i, rfl⟩
      exact horb i
    have hcard_le := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard_le
    exact hcard_le
  exact ⟨X, m, ω, hstd, le_rfl, hind, hnd_all, hfin, le_antisymm hle hge⟩

end LogarithmicRigidity
