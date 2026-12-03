/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackExistence

/-!
# Section 4: Harnack Curve Core (Multi-Oval Persistence & Unimodal Pocket Creation)

Provides the reusable analytic building blocks for Harnack's M-curve induction:
1. `smoothOval_range_compact` & `smoothOvals_persist_disjoint`: any finite pairwise-disjoint
   family of `SmoothOval f₀`s inside an open set `U` persists as a pairwise-disjoint family
   of `SmoothOval (f₀ + C ε * g)`s inside `U` for all sufficiently small `|ε| < ε₀`.
2. `smoothOval_pullback_reflY`: reflection of a `SmoothOval` across `y = 0`.
3. `mobiusX` & order/inverse lemmas: Möbius-reparametrized star-shaped annulus helpers,
   allowing exact centering at any peak `x₀ ∈ (x_L, x_R)` of an asymmetric unimodal arch.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-- The image `Set.range O.γ` of a `SmoothOval` is compact in `ℝ × ℝ`. -/
lemma smoothOval_range_compact {f : MvPolynomial (Fin 2) ℝ} (O : SmoothOval f) :
    IsCompact (Set.range O.γ) := by
  have hcont : Continuous O.γ :=
    continuous_iff_continuousAt.mpr fun t ↦ (O.hderiv t).continuousAt
  have heq : Set.range O.γ = O.γ '' Set.Icc (0 : ℝ) O.T := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨t', ht', he⟩ := periodic_exists_Icc O.hT O.hper t
      exact ⟨t', ht', he⟩
    · rintro ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
  rw [heq]
  exact isCompact_Icc.image hcont

/-- Two disjoint `SmoothOval`s have a positive `ℓ∞`-separation margin `r > 0`. -/
lemma smoothOval_sep_margin {f : MvPolynomial (Fin 2) ℝ} (O₁ O₂ : SmoothOval f)
    (hdisj : Disjoint (Set.range O₁.γ) (Set.range O₂.γ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t₁ t₂ : ℝ, ∀ p : ℝ × ℝ,
      (|p.1 - (O₁.γ t₁).1| < r ∧ |p.2 - (O₁.γ t₁).2| < r) →
      (|p.1 - (O₂.γ t₂).1| < r ∧ |p.2 - (O₂.γ t₂).2| < r) → False := by
  have hW_open : IsOpen (Set.range O₂.γ)ᶜ := (smoothOval_range_compact O₂).isClosed.isOpen_compl
  have hsub : Set.range O₁.γ ⊆ (Set.range O₂.γ)ᶜ := hdisj.subset_compl_right
  obtain ⟨r₀, hr₀, hmargin⟩ := exists_margin_of_open_superset O₁ hW_open hsub
  refine ⟨r₀ / 2, by linarith, fun t₁ t₂ p hp₁ hp₂ ↦ ?_⟩
  have h1 : |(O₂.γ t₂).1 - (O₁.γ t₁).1| < r₀ := by
    have := abs_sub_le (O₂.γ t₂).1 p.1 (O₁.γ t₁).1
    rw [abs_sub_comm (O₂.γ t₂).1 p.1] at this
    linarith [hp₁.1, hp₂.1]
  have h2 : |(O₂.γ t₂).2 - (O₁.γ t₁).2| < r₀ := by
    have := abs_sub_le (O₂.γ t₂).2 p.2 (O₁.γ t₁).2
    rw [abs_sub_comm (O₂.γ t₂).2 p.2] at this
    linarith [hp₁.2, hp₂.2]
  exact hmargin t₁ (O₂.γ t₂) h1 h2 ⟨t₂, rfl⟩

/-- Any finite pairwise-disjoint family `O : Fin N → SmoothOval f₀` contained in an open set `U`
persists under `f₀ + C ε * g` for all sufficiently small `|ε| < ε₀`, remaining pairwise disjoint
and inside `U`. -/
theorem smoothOvals_persist_disjoint {N : ℕ} (f₀ g : MvPolynomial (Fin 2) ℝ)
    (O : Fin N → SmoothOval f₀)
    (hdisj : ∀ i j : Fin N, i ≠ j → Disjoint (Set.range (O i).γ) (Set.range (O j).γ))
    (U : Set (ℝ × ℝ)) (hU_open : IsOpen U) (hU_sub : ∀ i : Fin N, Set.range (O i).γ ⊆ U) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ →
      ∃ O₁ : Fin N → SmoothOval (f₀ + MvPolynomial.C ε * g),
        (∀ i j : Fin N, i ≠ j → Disjoint (Set.range (O₁ i).γ) (Set.range (O₁ j).γ)) ∧
        (∀ i : Fin N, Set.range (O₁ i).γ ⊆ U) := by
  classical
  -- Step 1: Uniform margin `r_U > 0` keeping every `O i` inside `U`.
  have hU_m : ∀ i : Fin N, ∃ r > 0, ∀ t (p : ℝ × ℝ),
      |p.1 - ((O i).γ t).1| < r → |p.2 - ((O i).γ t).2| < r → p ∈ U :=
    fun i ↦ exists_margin_of_open_superset (O i) hU_open (hU_sub i)
  choose rU hrU_pos hrU using hU_m
  -- Step 2: Pairwise separation margin `r_pair i j > 0` for `i ≠ j`.
  have hpair_m : ∀ p : Fin N × Fin N, ∃ r > 0, p.1 ≠ p.2 →
      ∀ t₁ t₂ (q : ℝ × ℝ),
        (|q.1 - ((O p.1).γ t₁).1| < r ∧ |q.2 - ((O p.1).γ t₁).2| < r) →
        (|q.1 - ((O p.2).γ t₂).1| < r ∧ |q.2 - ((O p.2).γ t₂).2| < r) → False := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h ↦ absurd hij h⟩
    · obtain ⟨r, hr, hsep⟩ := smoothOval_sep_margin (O i) (O j) (hdisj i j hij)
      exact ⟨r, hr, fun _ ↦ hsep⟩
  choose rP hrP_pos hrP using hpair_m
  -- Combine into a single uniform `r > 0`.
  let S_U : Finset ℝ := Finset.univ.image rU
  let S_P : Finset ℝ := Finset.univ.image rP
  let S : Finset ℝ := insert 1 (S_U ∪ S_P)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let r : ℝ := S.min' hS_ne
  have hr_pos : 0 < r := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [S, S_U, S_P, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨p, rfl⟩
    · exact one_pos
    · exact hrU_pos i
    · exact hrP_pos p
  have hr_le_U : ∀ i, r ≤ rU i := fun i ↦
    Finset.min'_le S (rU i) (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem rU (Finset.mem_univ i))))
  have hr_le_P : ∀ p, r ≤ rP p := fun p ↦
    Finset.min'_le S (rP p) (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem rP (Finset.mem_univ p))))
  -- Step 3: Apply `smoothOval_persist` to each `i : Fin N` with radius `r`.
  have hpers : ∀ i : Fin N, ∃ εi > 0, ∀ ε : ℝ, |ε| < εi →
      ∃ O₁ : SmoothOval (f₀ + MvPolynomial.C ε * g),
        O₁.T = (O i).T ∧
        ∀ t, |(O₁.γ t).1 - ((O i).γ t).1| < r ∧ |(O₁.γ t).2 - ((O i).γ t).2| < r :=
    fun i ↦ by
      obtain ⟨εi, hεi, h⟩ := smoothOval_persist f₀ g (O i) hr_pos
      exact ⟨εi, hεi, fun ε hε ↦ by
        obtain ⟨O₁, hT, hclose⟩ := h ε hε
        exact ⟨O₁, hT, hclose⟩⟩
  choose εi hεi_pos hεi using hpers
  let S_ε : Finset ℝ := insert 1 (Finset.univ.image εi)
  have hSε_ne : S_ε.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let ε₀ : ℝ := S_ε.min' hSε_ne
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [S_ε, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨i, rfl⟩
    · exact one_pos
    · exact hεi_pos i
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_lt : ∀ i : Fin N, |ε| < εi i := fun i ↦
    lt_of_lt_of_le hε (Finset.min'_le S_ε (εi i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem εi (Finset.mem_univ i))))
  have hex : ∀ i : Fin N, ∃ O₁ : SmoothOval (f₀ + MvPolynomial.C ε * g),
      ∀ t, |(O₁.γ t).1 - ((O i).γ t).1| < r ∧ |(O₁.γ t).2 - ((O i).γ t).2| < r := fun i ↦ by
    obtain ⟨O₁, _, hclose⟩ := hεi i ε (hε_lt i)
    exact ⟨O₁, hclose⟩
  choose O₁ hclose using hex
  refine ⟨O₁, fun i j hij ↦ ?_, fun i p hp ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro p ⟨t₁, rfl⟩ ⟨t₂, hEq⟩
    have hc1 := hclose i t₁
    have hc2 := hclose j t₂
    rw [hEq] at hc2
    exact hrP (i, j) hij t₁ t₂ ((O₁ i).γ t₁)
      ⟨lt_of_lt_of_le hc1.1 (hr_le_P (i, j)), lt_of_lt_of_le hc1.2 (hr_le_P (i, j))⟩
      ⟨lt_of_lt_of_le hc2.1 (hr_le_P (i, j)), lt_of_lt_of_le hc2.2 (hr_le_P (i, j))⟩
  · rcases hp with ⟨t, rfl⟩
    exact hrU i t ((O₁ i).γ t)
      (lt_of_lt_of_le (hclose i t).1 (hr_le_U i))
      (lt_of_lt_of_le (hclose i t).2 (hr_le_U i))

/-- Polynomial reflection across the `x`-axis: `(reflY f)(x, y) = f(x, -y)`. -/
noncomputable def reflYPoly (f : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] f

lemma eval_reflYPoly (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (reflYPoly f) = MvPolynomial.eval ![x, -y] f := by
  unfold reflYPoly
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;> simp

lemma pderiv0_reflYPoly (f : MvPolynomial (Fin 2) ℝ) :
    pderiv 0 (reflYPoly f) = reflYPoly (pderiv 0 f) := by
  unfold reflYPoly
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, map_mul, map_mul, hp]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp [pderiv_X_self]
    · simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]

lemma pderiv1_reflYPoly (f : MvPolynomial (Fin 2) ℝ) :
    pderiv 1 (reflYPoly f) = -reflYPoly (pderiv 1 f) := by
  unfold reflYPoly
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]; ring
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, map_mul, map_mul, hp]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
    · simp [pderiv_X_self]; ring

/-- Pull a `SmoothOval` of `reflYPoly f` back to a `SmoothOval` of `f` via `(x, y) ↦ (x, -y)`. -/
noncomputable def smoothOval_pullback_reflY {f : MvPolynomial (Fin 2) ℝ}
    (O : SmoothOval (reflYPoly f)) : SmoothOval f where
  T := O.T
  hT := O.hT
  γ := fun t ↦ ((O.γ t).1, -(O.γ t).2)
  γ' := fun t ↦ ((O.γ' t).1, -(O.γ' t).2)
  hper := fun t ↦ by simp [O.hper t]
  hderiv := fun t ↦ by
    have h := O.hderiv t
    have hx : HasDerivAt (fun s ↦ (O.γ s).1) (O.γ' t).1 t := hasDerivAt_fst.comp t h
    have hy : HasDerivAt (fun s ↦ -(O.γ s).2) (-(O.γ' t).2) t := (hasDerivAt_snd.comp t h).neg
    exact hx.prodMk hy
  hcont' := (continuous_fst.comp O.hcont').prodMk (continuous_snd.comp O.hcont').neg
  hγ'_ne := fun t h0 ↦ O.hγ'_ne t (Prod.ext (congr_arg Prod.fst h0) (neg_eq_zero.mp (congr_arg Prod.snd h0)))
  hinj := fun s hs t ht hEq ↦
    O.hinj hs ht (Prod.ext (congr_arg Prod.fst hEq) (neg_inj.mp (congr_arg Prod.snd hEq)))
  hon := fun t ↦ by
    have h := O.hon t
    rwa [eval_reflYPoly] at h
  hgrad := fun t ↦ by
    rcases O.hgrad t with h0 | h1
    · left
      rw [pderiv0_reflYPoly, eval_reflYPoly] at h0
      exact h0
    · right
      rw [pderiv1_reflYPoly, map_neg, eval_reflYPoly] at h1
      exact neg_ne_zero.mp h1
  harea := by
    have heq : (fun t ↦ -(O.γ t).2 * (O.γ' t).1) = fun t ↦ -((O.γ t).2 * (O.γ' t).1) := by
      ext t; ring
    dsimp only
    rw [heq, intervalIntegral.integral_neg]
    exact neg_ne_zero.mpr O.harea
  W := (fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' O.W
  hW_open := O.hW_open.preimage (continuous_fst.prodMk continuous_snd.neg)
  hγW := fun p hp ↦ by
    rcases hp with ⟨t, rfl⟩
    change ((O.γ t).1, -(-(O.γ t).2)) ∈ O.W
    rw [neg_neg]
    exact O.hγW ⟨t, rfl⟩
  hW_isol := fun p hp hf0 ↦ by
    change (p.1, -p.2) ∈ O.W at hp
    have hf0' : MvPolynomial.eval ![(p.1, -p.2).1, (p.1, -p.2).2] (reflYPoly f) = 0 := by
      dsimp only; rw [eval_reflYPoly, neg_neg]; exact hf0
    obtain ⟨t, ht⟩ := O.hW_isol (p.1, -p.2) hp hf0'
    refine ⟨t, Prod.ext (congr_arg Prod.fst ht) ?_⟩
    have h2 := congr_arg Prod.snd ht
    dsimp only at h2 ⊢
    linarith

/-! ## Möbius-Reparametrized Star-Shaped Annulus Helpers -/

/-- Smooth strictly increasing Möbius bijection `[-1, 1] → [x₀ - a_L, x₀ + a_R]` sending `0 ↦ x₀`. -/
noncomputable def mobiusX (x₀ a_L a_R u : ℝ) : ℝ :=
  x₀ + (2 * a_L * a_R * u) / ((a_L + a_R) + (a_L - a_R) * u)

/-- Derivative of `mobiusX x₀ a_L a_R` at `u`. -/
noncomputable def mobiusX' (a_L a_R u : ℝ) : ℝ :=
  (2 * a_L * a_R * (a_L + a_R)) / ((a_L + a_R) + (a_L - a_R) * u) ^ 2

lemma mobiusX_denom_pos {a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R) (hu : |u| ≤ 1) :
    0 < (a_L + a_R) + (a_L - a_R) * u := by
  have h1 : -1 ≤ u := (abs_le.mp hu).1
  have h2 : u ≤ 1 := (abs_le.mp hu).2
  nlinarith

lemma mobiusX_deriv {x₀ a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R) (hu : |u| ≤ 1) :
    HasDerivAt (mobiusX x₀ a_L a_R) (mobiusX' a_L a_R u) u := by
  have hd : (a_L + a_R) + (a_L - a_R) * u ≠ 0 := ne_of_gt (mobiusX_denom_pos haL haR hu)
  have hnum : HasDerivAt (fun t ↦ 2 * a_L * a_R * t) (2 * a_L * a_R) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * a_L * a_R)
  have hden : HasDerivAt (fun t ↦ (a_L + a_R) + (a_L - a_R) * t) (a_L - a_R) u := by
    have h1 := (hasDerivAt_const u (a_L + a_R)).add ((hasDerivAt_id u).const_mul (a_L - a_R))
    simpa using h1
  have hq := (hasDerivAt_const u x₀).add (hnum.div hden hd)
  convert hq using 1
  unfold mobiusX'
  field_simp [hd]
  ring

lemma mobiusX'_pos {a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R) (hu : |u| ≤ 1) :
    0 < mobiusX' a_L a_R u := by
  unfold mobiusX'
  have hd := mobiusX_denom_pos haL haR hu
  positivity

lemma mobiusX_zero (x₀ a_L a_R : ℝ) : mobiusX x₀ a_L a_R 0 = x₀ := by
  unfold mobiusX; simp

lemma mobiusX_one {x₀ a_L a_R : ℝ} (haL : 0 < a_L) : mobiusX x₀ a_L a_R 1 = x₀ + a_R := by
  unfold mobiusX
  have hne : (a_L + a_R) + (a_L - a_R) * 1 ≠ 0 := by linarith
  field_simp [hne]; ring

lemma mobiusX_neg_one {x₀ a_L a_R : ℝ} (haR : 0 < a_R) : mobiusX x₀ a_L a_R (-1) = x₀ - a_L := by
  unfold mobiusX
  have hne : (a_L + a_R) + (a_L - a_R) * (-1) ≠ 0 := by linarith
  field_simp [hne]; ring

lemma mobiusX_strictMonoOn {x₀ a_L a_R : ℝ} (haL : 0 < a_L) (haR : 0 < a_R) :
    StrictMonoOn (mobiusX x₀ a_L a_R) (Set.Icc (-1 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
  · exact continuousOn_iff_continuous_restrict.mpr (continuous_iff_continuousAt.mpr fun ⟨u, hu⟩ ↦
      ((mobiusX_deriv haL haR (abs_le.mpr hu)).continuousAt).comp continuous_subtype_val.continuousAt)
  · intro u hu
    rw [interior_Icc] at hu
    have habs : |u| ≤ 1 := abs_le.mpr ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    rw [(mobiusX_deriv haL haR habs).deriv]
    exact mobiusX'_pos haL haR habs

/-- Inverse of `mobiusX x₀ a_L a_R` on `[x₀ - a_L, x₀ + a_R]`. -/
noncomputable def mobiusXInv (x₀ a_L a_R x : ℝ) : ℝ :=
  ((a_L + a_R) * (x - x₀)) / (2 * a_L * a_R - (a_L - a_R) * (x - x₀))

lemma mobiusXInv_denom_pos {x₀ a_L a_R x : ℝ} (haL : 0 < a_L) (haR : 0 < a_R)
    (hx : x ∈ Set.Icc (x₀ - a_L) (x₀ + a_R)) :
    0 < 2 * a_L * a_R - (a_L - a_R) * (x - x₀) := by
  rcases hx with ⟨h1, h2⟩
  have hL : -a_L ≤ x - x₀ := by linarith
  have hR : x - x₀ ≤ a_R := by linarith
  by_cases hcmp : a_L ≤ a_R
  · nlinarith
  · nlinarith

lemma mobiusXInv_mobiusX {x₀ a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R) (hu : |u| ≤ 1) :
    mobiusXInv x₀ a_L a_R (mobiusX x₀ a_L a_R u) = u := by
  unfold mobiusXInv mobiusX
  have hd : (a_L + a_R) + (a_L - a_R) * u ≠ 0 := ne_of_gt (mobiusX_denom_pos haL haR hu)
  have h2 : 2 * a_L * a_R - (a_L - a_R) * (2 * a_L * a_R * u / ((a_L + a_R) + (a_L - a_R) * u)) =
      2 * a_L * a_R * (a_L + a_R) / ((a_L + a_R) + (a_L - a_R) * u) := by
    field_simp [hd]; ring
  rw [add_sub_cancel_left, h2]
  have hne : 2 * a_L * a_R * (a_L + a_R) ≠ 0 := by positivity
  field_simp [hd, hne]

lemma mobiusX_mobiusXInv {x₀ a_L a_R x : ℝ} (haL : 0 < a_L) (haR : 0 < a_R)
    (hx : x ∈ Set.Icc (x₀ - a_L) (x₀ + a_R)) :
    mobiusX x₀ a_L a_R (mobiusXInv x₀ a_L a_R x) = x := by
  unfold mobiusX mobiusXInv
  have hd : 2 * a_L * a_R - (a_L - a_R) * (x - x₀) ≠ 0 :=
    ne_of_gt (mobiusXInv_denom_pos haL haR hx)
  have h2 : (a_L + a_R) + (a_L - a_R) * ((a_L + a_R) * (x - x₀) / (2 * a_L * a_R - (a_L - a_R) * (x - x₀))) =
      2 * a_L * a_R * (a_L + a_R) / (2 * a_L * a_R - (a_L - a_R) * (x - x₀)) := by
    field_simp [hd]; ring
  rw [h2]
  have hne : 2 * a_L * a_R * (a_L + a_R) ≠ 0 := by positivity
  field_simp [hd, hne]; ring

lemma mobiusX_mem_Icc {x₀ a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R) (hu : |u| ≤ 1) :
    mobiusX x₀ a_L a_R u ∈ Set.Icc (x₀ - a_L) (x₀ + a_R) := by
  have hmono := (mobiusX_strictMonoOn (x₀ := x₀) haL haR).monotoneOn
  have h1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h2 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hu' : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hu
  refine ⟨?_, ?_⟩
  · rw [← mobiusX_neg_one haR]; exact hmono h1 hu' hu'.1
  · rw [← mobiusX_one haL]; exact hmono hu' h2 hu'.2

lemma mobiusX_gt_x₀ {x₀ a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R)
    (hu0 : 0 < u) (hu1 : u ≤ 1) : x₀ < mobiusX x₀ a_L a_R u := by
  unfold mobiusX
  have hd : 0 < (a_L + a_R) + (a_L - a_R) * u :=
    mobiusX_denom_pos haL haR (abs_le.mpr ⟨by linarith, hu1⟩)
  have hnum : 0 < 2 * a_L * a_R * u := by positivity
  linarith [div_pos hnum hd]

lemma mobiusX_lt_x₀ {x₀ a_L a_R u : ℝ} (haL : 0 < a_L) (haR : 0 < a_R)
    (hu0 : -1 ≤ u) (hu1 : u < 0) : mobiusX x₀ a_L a_R u < x₀ := by
  unfold mobiusX
  have hd : 0 < (a_L + a_R) + (a_L - a_R) * u :=
    mobiusX_denom_pos haL haR (abs_le.mpr ⟨hu0, by linarith⟩)
  have hnum : 2 * a_L * a_R * u < 0 := by nlinarith
  linarith [div_neg_of_neg_of_pos hnum hd]

lemma mobiusXInv_abs_le_one {x₀ a_L a_R x : ℝ} (haL : 0 < a_L) (haR : 0 < a_R)
    (hx : x ∈ Set.Icc (x₀ - a_L) (x₀ + a_R)) : |mobiusXInv x₀ a_L a_R x| ≤ 1 := by
  unfold mobiusXInv
  have hd : 0 < 2 * a_L * a_R - (a_L - a_R) * (x - x₀) := mobiusXInv_denom_pos haL haR hx
  rw [abs_le, le_div_iff₀ hd, div_le_iff₀ hd]
  rcases hx with ⟨h1, h2⟩
  constructor <;> nlinarith

end LogarithmicRigidity
