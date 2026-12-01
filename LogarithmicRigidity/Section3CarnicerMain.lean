/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section3CarnicerTangency

/-!
# Section 3 Carnicer Tangency Theorem & Local Carnicer Order Bound (`r ≤ ν + 1`)

Proves the **Strong Carnicer Tangency Inequality** (`carnicer_tangency_strong`) by lexicographic
strong induction on `(m, δ) = (yOrder f, psOrder1D (discPoly W_f m))` and derives the
**Local Carnicer Order Bound** (`local_carnicer_order_le`: `r ≤ ν + 1`) with **zero custom axioms**.

## Proof Structure
1. Univariate `ℂ[T]` helpers (`sum_rootMultiplicity_eq_natDegree`, `sum_rootMultiplicity_le_natDegree`,
   `natDegree_eval₂_homogPart_le`).
2. `swapXY` invariance, squarefreeness, order, and `yOrder` transfer lemmas for Chart 2.
3. **`carnicer_tangency_strong`**:
   - Base `m = 1`: `constantCoeff_A_eq_zero_of_invariant` + `carnicer_tangency_m1_corner`.
   - Step `m ≥ 2`:
     - Case `r = m`: Chart 1 blow-up across all roots `c ∈ P_f.roots.toFinset`, using outer IH
       when `m_c < m` and inner discriminant-drop IH (`discPoly_blowXC_scale`) when `m_c = m`.
     - Case `r < m`: Chart 1 gives `s ≤ d_ω` (or `s + 1 ≤ d_ω` in the corner case); Chart 2
       (`swapXY ∘ blowXC 0 ∘ swapXY`) gives `r - s ≤ ν - d_ω` along `E'` and `m - r ≤ k - ν`
       along `\tilde E` via outer IH(2); summing yields `m ≤ k` (resp. `m + 1 ≤ k`).
4. **`local_carnicer_order_le`**:
   Blowing up `(0, 0)` once in both Chart 1 and Chart 2 and applying `carnicer_tangency_strong`
   across all tangent directions yields `r ≤ ν + 1`.
-/

namespace LogarithmicRigidity

open MvPowerSeries

private lemma coeff_sliceX_zero_m (f : MvPowerSeries (Fin 2) ℂ) (k : ℕ) :
    PowerSeries.coeff k (sliceX f 0) = coeff (Finsupp.single (1 : Fin 2) k) f := by
  rw [coeff_sliceX, Finsupp.single_zero, zero_add]

/-! ## 1. Univariate Root-Multiplicity & `swapXY` Helper Lemmas -/

/-- For any nonzero `P ∈ ℂ[T]`, `∑ c ∈ P.roots.toFinset, P.rootMultiplicity c = P.natDegree`. -/
lemma sum_rootMultiplicity_eq_natDegree {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∑ c ∈ P.roots.toFinset, P.rootMultiplicity c = P.natDegree := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := Polynomial.Splits.natDegree_eq_card_roots hsp |>.symm
  rw [← hcard]
  have hcnt : ∀ c : ℂ, P.rootMultiplicity c = P.roots.count c := fun c ↦
    (Polynomial.count_roots P).symm
  simp_rw [hcnt]
  rw [← Multiset.toFinset_sum_count_eq P.roots]

/-- For any nonzero `P ∈ ℂ[T]` and any `S : Finset ℂ`, `∑ c ∈ S, P.rootMultiplicity c ≤ P.natDegree`. -/
lemma sum_rootMultiplicity_le_natDegree {P : Polynomial ℂ} (hP : P ≠ 0) (S : Finset ℂ) :
    ∑ c ∈ S, P.rootMultiplicity c ≤ P.natDegree := by
  rw [← sum_rootMultiplicity_eq_natDegree hP]
  have hsub : ∑ c ∈ S, P.rootMultiplicity c =
      ∑ c ∈ S ∩ P.roots.toFinset, P.rootMultiplicity c := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun c hc hnot ↦ ?_
    have hnotr : c ∉ P.roots := fun hr ↦
      hnot (Finset.mem_inter.mpr ⟨hc, Multiset.mem_toFinset.mpr hr⟩)
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    exact fun hroot ↦ absurd ((Polynomial.mem_roots hP).mpr hroot) hnotr
  rw [hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ Nat.zero_le _

/-- `eval₂ C ![1, X] (homogPart r g)` has `natDegree ≤ r` and explicit coefficients. -/
lemma coeff_eval₂_homogPart (r : ℕ) (g : MvPowerSeries (Fin 2) ℂ) (j : ℕ) :
    (MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r g)).coeff j =
      if j ≤ r then coeff (Finsupp.single 0 (r - j) + Finsupp.single 1 j) g else 0 := by
  have hpoly : MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r g) =
      ∑ i ∈ Finset.range (r + 1),
        Polynomial.C (coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (r - i)) g) *
          Polynomial.X ^ (r - i) := by
    unfold homogPart
    rw [MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hpoly, Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ r
  · rw [if_pos hj, Finset.sum_eq_single (r - j)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.sub_sub_self hj, if_pos rfl, mul_one]
    · intro i hi hne
      have hi_le : i ≤ r := by rw [Finset.mem_range] at hi; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ r := by rw [Finset.mem_range] at hi; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

lemma natDegree_eval₂_homogPart_le (r : ℕ) (g : MvPowerSeries (Fin 2) ℂ) :
    (MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r g)).natDegree ≤ r := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [coeff_eval₂_homogPart, if_neg (by omega)]

/-- `swapXY` preserves `HasOrder`. -/
lemma hasOrder_swapXY {f : MvPowerSeries (Fin 2) ℂ} {r : ℕ} (hf : HasOrder f r) :
    HasOrder (swapXY f) r := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [coeff_swapXY]
    exact hf.1 _ (by unfold totalDeg at he ⊢; simp; omega)
  · rcases hf.2 with ⟨e, he, hc⟩
    refine ⟨Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0), by unfold totalDeg at he ⊢; simp; omega, ?_⟩
    rw [coeff_swapXY]
    have hfmt : Finsupp.single (0 : Fin 2) ((Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single 1 (e 0) : Fin 2 →₀ ℕ) 1) +
        Finsupp.single 1 ((Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single 1 (e 0) : Fin 2 →₀ ℕ) 0) = e := by
      ext i; fin_cases i <;> simp
    rw [hfmt]; exact hc

/-- `swapXY` preserves `Squarefree`. -/
lemma squarefree_swapXY {f : MvPowerSeries (Fin 2) ℂ} (hsq : Squarefree f) :
    Squarefree (swapXY f) := by
  intro g ⟨q, hq⟩
  have h1 := congr_arg swapXY hq
  rw [swapXY_swapXY, swapXY_mul, swapXY_mul] at h1
  have hu : IsUnit (swapXY g) := hsq (swapXY g) ⟨swapXY q, h1⟩
  have hcc := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
  rw [constantCoeff_swapXY] at hcc
  exact (MvPowerSeries.isUnit_iff_constantCoeff).mpr hcc

/-- `swapXY` preserves invariance: if `f ∣ A f_y - B f_x` then `swapXY f ∣ swapXY B (swapXY f)_y - swapXY A (swapXY f)_x`. -/
lemma invariant_swapXY {A B f : MvPowerSeries (Fin 2) ℂ}
    (hinv : f ∣ (A * psDeriv 1 f - B * psDeriv 0 f)) :
    swapXY f ∣ (swapXY B * psDeriv 1 (swapXY f) - swapXY A * psDeriv 0 (swapXY f)) := by
  rcases hinv with ⟨q, hq⟩
  refine ⟨-swapXY q, ?_⟩
  have h1 := congr_arg swapXY hq
  rw [swapXY_sub, swapXY_mul, swapXY_mul, swapXY_mul, ← psDeriv0_swapXY, ← psDeriv1_swapXY] at h1
  linear_combination -h1

/-- `X 0 ∣ swapXY g ↔ X 1 ∣ g`, and `X 1 ∣ swapXY g ↔ X 0 ∣ g`. -/
lemma X0_dvd_swapXY_iff (g : MvPowerSeries (Fin 2) ℂ) :
    ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY g) ↔ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ g) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨swapXY q, ?_⟩
    have h := congr_arg swapXY hq
    rw [swapXY_swapXY, swapXY_mul, swapXY_X0] at h; exact h
  · rintro ⟨q, hq⟩
    refine ⟨swapXY q, ?_⟩
    rw [hq, swapXY_mul, swapXY_X1]

lemma X1_dvd_swapXY_iff (g : MvPowerSeries (Fin 2) ℂ) :
    ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY g) ↔ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨swapXY q, ?_⟩
    have h := congr_arg swapXY hq
    rw [swapXY_swapXY, swapXY_mul, swapXY_X1] at h; exact h
  · rintro ⟨q, hq⟩
    refine ⟨swapXY q, ?_⟩
    rw [hq, swapXY_mul, swapXY_X0]

/-- Exact `yOrder` of `swapXY g₁` where `subst (blowXC 0) (swapXY g) = X 0 ^ r * g₁` and
`¬ X 0 ∣ g` with `m = yOrder g ≥ r`: `yOrder (swapXY g₁) = m - r`! -/
lemma yOrder_swapXY_chart2 {g g₁ : MvPowerSeries (Fin 2) ℂ} {r : ℕ}
    (hg_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g))
    (hr_le : r ≤ yOrder g)
    (hg₁ : subst (blowXC 0) (swapXY g) = X 0 ^ r * g₁) :
    ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ g₁) ∧ yOrder (swapXY g₁) = yOrder g - r := by
  set m := yOrder g
  have hreg : IsYRegular g m := isYRegular_yOrder hg_ndX0
  -- For any `k`, `coeff (single 1 k) (swapXY g₁) = coeff (single 0 k) g₁ = coeff (single 0 (r + k)) (subst (blowXC 0) (swapXY g)) = coeff (single 1 (r + k)) g`!
  have hslice : ∀ k : ℕ, coeff (Finsupp.single 1 k) (swapXY g₁) = coeff (Finsupp.single 1 (r + k)) g := by
    intro k
    rw [coeff_swapXY]
    have hfmt0 : Finsupp.single (0 : Fin 2) ((Finsupp.single (1 : Fin 2) k) 1) +
        Finsupp.single 1 ((Finsupp.single (1 : Fin 2) k) 0) = Finsupp.single 0 k := by
      ext i; fin_cases i <;> simp
    rw [hfmt0]
    have h1 := congr_arg (coeff (Finsupp.single 0 (r + k))) hg₁
    rw [coeff_X0_pow_mul'] at h1
    have hle : r ≤ (Finsupp.single (0 : Fin 2) (r + k)) 0 := by simp
    have hsub : Finsupp.single (0 : Fin 2) (r + k) - Finsupp.single 0 r = Finsupp.single 0 k := by
      ext i; fin_cases i <;> simp
    rw [if_pos hle, hsub] at h1
    rw [← h1]
    have hfmt : Finsupp.single (0 : Fin 2) (r + k) = Finsupp.single 0 (r + k) + Finsupp.single 1 0 := by simp
    rw [hfmt, coeff_subst_blowXC_eq_poly_comp 0 (swapXY g) (r + k) 0]
    simp only [map_zero, zero_add, Polynomial.comp_X]
    rw [coeff_eval₂_homogPart, if_pos (Nat.zero_le _), Nat.sub_zero, Finsupp.single_zero, add_zero,
      coeff_swapXY]
    have hfmt1 : Finsupp.single (0 : Fin 2) ((Finsupp.single (0 : Fin 2) (r + k)) 1) +
        Finsupp.single 1 ((Finsupp.single (0 : Fin 2) (r + k)) 0) = Finsupp.single 1 (r + k) := by
      ext i; fin_cases i <;> simp
    rw [hfmt1]
  have hreg_sw : IsYRegular (swapXY g₁) (m - r) := by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [coeff_sliceX_zero_m, hslice k, ← coeff_sliceX_zero_m]; exact hreg.1 (r + k) (by omega)
    · rw [coeff_sliceX_zero_m, hslice (m - r), Nat.add_sub_cancel' hr_le, ← coeff_sliceX_zero_m]
      exact hreg.2
  have hndX0_sw : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY g₁) := fun hX0 ↦
    hreg_sw.2 (by rw [coeff_sliceX_zero_m]; exact (X0_dvd_iff _).mp hX0 (m - r))
  exact ⟨fun hX1 ↦ hndX0_sw ((X0_dvd_swapXY_iff g₁).mpr hX1), yOrder_eq_of_isYRegular hreg_sw⟩

/-- For `g` of order `r` (`HasOrder g r`), the `0`-root multiplicity of
`eval₂ C ![1, X] (homogPart r (swapXY g))` equals `r - (eval₂ C ![1, X] (homogPart r g)).natDegree`! -/
lemma rootMultiplicity_zero_swapXY_homogPart {g : MvPowerSeries (Fin 2) ℂ} {r : ℕ}
    (hg : HasOrder g r) :
    let Pg : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r g)
    let Qg : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r (swapXY g))
    Qg.rootMultiplicity 0 = r - Pg.natDegree := by
  intro Pg Qg
  have hQg_coeff : ∀ j : ℕ, Qg.coeff j = if j ≤ r then Pg.coeff (r - j) else 0 := by
    intro j
    dsimp only [Qg, Pg]
    rw [coeff_eval₂_homogPart, coeff_eval₂_homogPart]
    by_cases hj : j ≤ r
    · rw [if_pos hj, if_pos (Nat.sub_le r j), Nat.sub_sub_self hj, coeff_swapXY]
      have hfmt : Finsupp.single (0 : Fin 2) ((Finsupp.single (0 : Fin 2) (r - j) + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1) +
          Finsupp.single 1 ((Finsupp.single (0 : Fin 2) (r - j) + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0) =
          Finsupp.single 0 j + Finsupp.single 1 (r - j) := by
        ext i; fin_cases i <;> simp
      rw [hfmt]
    · rw [if_neg hj, if_neg hj]
  have hPg_ne : Pg ≠ 0 := by
    intro h0
    rcases hg.2 with ⟨e, he, hc⟩
    have he1 : e 1 ≤ r := by unfold totalDeg at he; omega
    have h1 := congr_arg (fun P : Polynomial ℂ ↦ P.coeff (e 1)) h0
    rw [Polynomial.coeff_zero, coeff_eval₂_homogPart, if_pos he1] at h1
    have hfmt : Finsupp.single (0 : Fin 2) (r - e 1) + Finsupp.single 1 (e 1) = e := by
      ext i; fin_cases i <;> simp <;> unfold totalDeg at he <;> omega
    rw [hfmt] at h1; exact hc h1
  have hQg_ne : Qg ≠ 0 := by
    intro h0
    have hdeg_le : Pg.natDegree ≤ r := natDegree_eval₂_homogPart_le r g
    have h1 := congr_arg (fun P : Polynomial ℂ ↦ P.coeff (r - Pg.natDegree)) h0
    rw [Polynomial.coeff_zero, hQg_coeff, if_pos (Nat.sub_le r _), Nat.sub_sub_self hdeg_le] at h1
    exact (Polynomial.leadingCoeff_ne_zero.mpr hPg_ne) h1
  set s := Pg.natDegree
  have hs_le : s ≤ r := natDegree_eval₂_homogPart_le r g
  -- Show `Qg.rootMultiplicity 0 = r - s` by checking `X ^ (r - s) ∣ Qg` and `¬ X ^ (r - s + 1) ∣ Qg`.
  have hge : r - s ≤ Qg.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hQg_ne, map_zero, sub_zero]
    refine ⟨∑ k ∈ Finset.range (s + 1),
        Polynomial.C (Qg.coeff (k + (r - s))) * Polynomial.X ^ k, ?_⟩
    ext j
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [Polynomial.finsetSum_coeff]
      by_cases hjr : j ≤ r
      · rw [Finset.sum_eq_single (j - (r - s))]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.sub_add_cancel hle]
        · intro k _ hk
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hk]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [hQg_coeff, if_neg hjr]
        symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show j - (r - s) ≠ k by omega]
    · rw [hQg_coeff]
      split_ifs with hj
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
  have hle : Qg.rootMultiplicity 0 ≤ r - s := by
    by_contra hgt; push Not at hgt
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.pow_rootMultiplicity_dvd Qg 0
    rw [map_zero, sub_zero] at hQ₁
    have hc := congr_arg (fun P : Polynomial ℂ ↦ P.coeff (r - s)) hQ₁
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega), hQg_coeff, if_pos (Nat.sub_le r s),
      Nat.sub_sub_self hs_le] at hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr hPg_ne) hc
  omega

/-! ## 2. Strong Carnicer Tangency Inequality (`carnicer_tangency_strong`) -/

set_option maxHeartbeats 800000 in
/-- **Strong Carnicer Tangency Inequality (Unconditional, Zero Custom Axioms)**:
Let `(A, B)` be a non-dicritical germ in `ℂ[[x, y]]` with `X 0 ∣ B` and `¬ X 0 ∣ A`, and let
`f ∈ ℂ[[x, y]]` be a squarefree invariant curve (`f ∣ A f_y - B f_x`) with `¬ X 0 ∣ f` and
`1 ≤ yOrder f`. Then:
1. `yOrder f ≤ yOrder A`.
2. If `X 1 ∣ A` and `¬ X 1 ∣ f`, then `yOrder f + 1 ≤ yOrder A`. -/
theorem carnicer_tangency_strong :
    ∀ m : ℕ, 1 ≤ m →
      ∀ δ : ℕ,
      ∀ (A B f : MvPowerSeries (Fin 2) ℂ),
        IsNonDicriticalGerm A B →
        (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ B →
        ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ A) →
        Squarefree f →
        ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f) →
        yOrder f = m →
        (∃ (u : MvPowerSeries (Fin 2) ℂ) (W : Polynomial (PowerSeries ℂ)),
          IsUnit u ∧ IsWeierstrassPoly W m ∧ f = u * polyToMvPS W ∧
          psOrder1D (discPoly W m) = δ) →
        f ∣ (A * psDeriv 1 f - B * psDeriv 0 f) →
        m ≤ yOrder A ∧
          (((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A) →
           ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ f) →
           m + 1 ≤ yOrder A) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih_m =>
    intro hm δ
    induction δ using Nat.strong_induction_on with
    | h δ ih_δ =>
      intro A B f hnd hB_X0 hA_ndX0 hf_sq hf_ndX0 hmf hW_ex hinv
      -- Helper to package `hW_ex` automatically for any squarefree `g` with `¬ X 0 ∣ g`.
      have mk_weierstrass : ∀ (g : MvPowerSeries (Fin 2) ℂ),
          Squarefree g → ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g) → 1 ≤ yOrder g →
          ∃ (u : MvPowerSeries (Fin 2) ℂ) (W : Polynomial (PowerSeries ℂ)),
            IsUnit u ∧ IsWeierstrassPoly W (yOrder g) ∧ g = u * polyToMvPS W := by
        intro g _ hg_nd _
        obtain ⟨u, W, hW, hgW⟩ := weierstrass_preparation (isYRegular_yOrder hg_nd)
        exact ⟨u, W, u.isUnit, hW, hgW⟩
      -- Base case `m = 1`
      by_cases hm1 : m = 1
      · subst hm1
        refine ⟨?_, fun hA_X1 hf_ndX1 ↦ ?_⟩
        · have hAcc := constantCoeff_A_eq_zero_of_invariant hB_X0 hf_ndX0 (by omega) hinv
          exact yOrder_pos_of_constantCoeff_zero hA_ndX0 hAcc
        · have hreg1 : IsYRegular f 1 := by rw [← hmf]; exact isYRegular_yOrder hf_ndX0
          exact carnicer_tangency_m1_corner hnd hB_X0 hA_ndX0 hA_X1 hf_ndX0 hf_ndX1 hreg1 hinv
      -- Inductive step `m ≥ 2`
      have hm2 : 2 ≤ m := by omega
      set k := yOrder A
      have hA_ne : A ≠ 0 := fun h0 ↦ hA_ndX0 (by rw [h0]; exact dvd_zero _)
      have hf_ne : f ≠ 0 := fun h0 ↦ hf_ndX0 (by rw [h0]; exact dvd_zero _)
      -- Order `ν` of the foliation `(A, B)`: `ν = psOrder A` if `B = 0`, else `min (psOrder A) (psOrder B)`.
      classical
      let ν : ℕ := if B = 0 then psOrder A else min (psOrder A) (psOrder B)
      have hA_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e A = 0 := by
        intro e he
        have hle : ν ≤ psOrder A := by dsimp only [ν]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
        exact (hasOrder_psOrder hA_ne).1 e (lt_of_lt_of_le he hle)
      have hB_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e B = 0 := by
        intro e he
        by_cases hB0 : B = 0
        · rw [hB0, map_zero]
        · have hle : ν ≤ psOrder B := by dsimp only [ν]; rw [if_neg hB0]; exact min_le_right _ _
          exact (hasOrder_psOrder hB0).1 e (lt_of_lt_of_le he hle)
      have hν_le_k : ν ≤ k := by
        have h1 : ν ≤ psOrder A := by dsimp only [ν]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
        exact le_trans h1 (psOrder_le_yOrder hA_ndX0)
      have hAB_hom_ne : homogPart ν A ≠ 0 ∨ homogPart ν B ≠ 0 := by
        by_cases hB0 : B = 0
        · left
          have hνA : ν = psOrder A := by dsimp only [ν]; rw [if_pos hB0]
          rw [hνA]; exact homogPart_ne_zero_of_hasOrder (hasOrder_psOrder hA_ne)
        · have hmin : ν = psOrder A ∨ ν = psOrder B := by
            dsimp only [ν]; rw [if_neg hB0]; exact min_choice _ _
          rcases hmin with h | h
          · left; rw [h]; exact homogPart_ne_zero_of_hasOrder (hasOrder_psOrder hA_ne)
          · right; rw [h]; exact homogPart_ne_zero_of_hasOrder (hasOrder_psOrder hB0)
      have htc_ne : tangentCone A B ν ≠ 0 :=
        tangentCone_ne_zero_of_isNonDicriticalGerm hnd hA_lo hB_lo hAB_hom_ne
      -- `G := X 0 * A + X 1 * B` has `HasOrder G (ν + 1)` and `homogPart (ν + 1) G = tangentCone A B ν`!
      let G : MvPowerSeries (Fin 2) ℂ := X 0 * A + X 1 * B
      have hG_hom : homogPart (ν + 1) G = tangentCone A B ν := by
        ext e
        rw [coeff_homogPart]
        unfold tangentCone
        rw [MvPolynomial.coeff_add, mul_comm (MvPolynomial.X 0), mul_comm (MvPolynomial.X 1),
          MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
        have hle_iff : ∀ j : Fin 2, Finsupp.single j 1 ≤ e ↔ j ∈ e.support := by
          intro j; rw [Finsupp.mem_support_iff]; constructor
          · intro h; have := h j; simp at this; omega
          · intro h i; by_cases hij : i = j
            · subst hij; simp; omega
            · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]; exact Nat.zero_le _
        simp only [coeff_homogPart, ← hle_iff]
        dsimp only [G]
        rw [map_add, mul_comm (X 0) A, mul_comm (X 1) B, coeff_mul_X_eq, coeff_mul_X_eq]
        by_cases he : totalDeg e = ν + 1
        · rw [if_pos he]
          by_cases h0 : Finsupp.single (0 : Fin 2) 1 ≤ e <;>
            by_cases h1 : Finsupp.single (1 : Fin 2) 1 ≤ e
          · have he0 : 1 ≤ e 0 := by simpa using h0 0
            have he1 : 1 ≤ e 1 := by simpa using h1 1
            have htd0 : totalDeg (e - Finsupp.single 0 1) = ν := by unfold totalDeg at he ⊢; simp; omega
            have htd1 : totalDeg (e - Finsupp.single 1 1) = ν := by unfold totalDeg at he ⊢; simp; omega
            simp [h0, h1, htd0, htd1]
          · have he0 : 1 ≤ e 0 := by simpa using h0 0
            have htd0 : totalDeg (e - Finsupp.single 0 1) = ν := by unfold totalDeg at he ⊢; simp; omega
            simp [h0, h1, htd0]
          · have he1 : 1 ≤ e 1 := by simpa using h1 1
            have htd1 : totalDeg (e - Finsupp.single 1 1) = ν := by unfold totalDeg at he ⊢; simp; omega
            simp [h0, h1, htd1]
          · simp [h0, h1]
        · rw [if_neg he]
          by_cases h0 : Finsupp.single (0 : Fin 2) 1 ≤ e <;>
            by_cases h1 : Finsupp.single (1 : Fin 2) 1 ≤ e
          · have he0 : 1 ≤ e 0 := by simpa using h0 0
            have he1 : 1 ≤ e 1 := by simpa using h1 1
            have htd0 : totalDeg (e - Finsupp.single 0 1) ≠ ν := by unfold totalDeg at he ⊢; simp; omega
            have htd1 : totalDeg (e - Finsupp.single 1 1) ≠ ν := by unfold totalDeg at he ⊢; simp; omega
            simp [h0, h1, htd0, htd1]
          · have he0 : 1 ≤ e 0 := by simpa using h0 0
            have htd0 : totalDeg (e - Finsupp.single 0 1) ≠ ν := by unfold totalDeg at he ⊢; simp; omega
            simp [h0, h1, htd0]
          · have he1 : 1 ≤ e 1 := by simpa using h1 1
            have htd1 : totalDeg (e - Finsupp.single 1 1) ≠ ν := by unfold totalDeg at he ⊢; simp; omega
            simp [h0, h1, htd1]
          · simp [h0, h1]
      have hG_ord : HasOrder G (ν + 1) := by
        refine ⟨fun e he ↦ ?_, ?_⟩
        · dsimp only [G]
          rw [map_add, mul_comm (X 0) A, mul_comm (X 1) B, coeff_mul_X_eq, coeff_mul_X_eq]
          by_cases h0 : Finsupp.single (0 : Fin 2) 1 ≤ e <;>
            by_cases h1 : Finsupp.single (1 : Fin 2) 1 ≤ e
          · have he0 : 1 ≤ e 0 := by simpa using h0 0
            have he1 : 1 ≤ e 1 := by simpa using h1 1
            rw [if_pos h0, if_pos h1, hA_lo _ (by unfold totalDeg at he ⊢; simp; omega),
              hB_lo _ (by unfold totalDeg at he ⊢; simp; omega), add_zero]
          · have he0 : 1 ≤ e 0 := by simpa using h0 0
            rw [if_pos h0, if_neg h1, hA_lo _ (by unfold totalDeg at he ⊢; simp; omega), add_zero]
          · have he1 : 1 ≤ e 1 := by simpa using h1 1
            rw [if_neg h0, if_pos h1, hB_lo _ (by unfold totalDeg at he ⊢; simp; omega), zero_add]
          · simp [h0, h1]
        · have hne : homogPart (ν + 1) G ≠ 0 := by rw [hG_hom]; exact htc_ne
          obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
          rw [MvPolynomial.mem_support_iff, coeff_homogPart] at he
          by_cases hdeg : totalDeg e = ν + 1
          · rw [if_pos hdeg] at he; exact ⟨e, hdeg, he⟩
          · rw [if_neg hdeg] at he; exact absurd rfl he
      let Pω : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart (ν + 1) G)
      -- Since `X 0 ∣ B`, `X 0 ∣ G`, so `coeff (single 1 (ν + 1)) G = 0`, hence `Pω.natDegree ≤ ν`!
      have hG_X0 : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ G :=
        dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hB_X0 _)
      have hPω_deg : Pω.natDegree ≤ ν := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
        dsimp only [Pω]
        rw [coeff_eval₂_homogPart]
        split_ifs with hle
        · have hj_eq : j = ν + 1 := by omega
          subst hj_eq
          rw [Nat.sub_self, Finsupp.single_zero, zero_add]
          exact (X0_dvd_iff G).mp hG_X0 (ν + 1)
        · rfl
      -- Order `r = psOrder f ≤ m` and `Pf = eval₂ C ![1, X] (homogPart r f)` of degree `s ≤ r`.
      set r := psOrder f
      have hf_ord : HasOrder f r := hasOrder_psOrder hf_ne
      have hr_le_m : r ≤ m := by rw [← hmf]; exact psOrder_le_yOrder hf_ndX0
      let Pf : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r f)
      set s := Pf.natDegree
      have hs_le_r : s ≤ r := natDegree_eval₂_homogPart_le r f
      -- For every `c : ℂ`, build the Chart 1 strict transforms `(A'_c, B'_c, f₁_c)`.
      have hchart1_step : ∀ c : ℂ, ∃ A' B' f₁ : MvPowerSeries (Fin 2) ℂ,
          IsNonDicriticalGerm A' B' ∧
          (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ B' ∧
          ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ A') ∧
          Squarefree f₁ ∧
          ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f₁) ∧
          f₁ ∣ (A' * psDeriv 1 f₁ - B' * psDeriv 0 f₁) ∧
          subst (blowXC c) f = X 0 ^ r * f₁ ∧
          Pω ≠ 0 ∧ Pf ≠ 0 ∧
          yOrder A' = Pω.rootMultiplicity c ∧
          yOrder f₁ = Pf.rootMultiplicity c ∧
          (c = 0 → ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A) → ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A')) ∧
          (c = 0 → ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ f) → ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ f₁)) := by
        intro c
        obtain ⟨A₁, hA₁, _⟩ := blowXC_factor c hA_lo
        obtain ⟨B₁, hB₁, _⟩ := blowXC_factor c hB_lo
        obtain ⟨f₁, hf₁, _⟩ := blowXC_factor c hf_ord.1
        let A' := A₁ + (C c + X 1) * B₁
        let B' := X 0 * B₁
        have hG₁ : subst (blowXC c) G = X 0 ^ (ν + 1) * A' := by
          dsimp only [G, A']
          rw [← substAlgHom_apply (hasSubst_blowXC c), map_add, map_mul, map_mul,
            substAlgHom_X, substAlgHom_X, substAlgHom_apply, substAlgHom_apply, hA₁, hB₁]
          simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ]
          ring
        obtain ⟨hPω_ne, hA'_ndX0, hA'_yord⟩ := yOrder_blowXC_eq_rootMultiplicity c hG_ord hG₁
        obtain ⟨hPf_ne, hf₁_ndX0, hf₁_yord⟩ := yOrder_blowXC_eq_rootMultiplicity c hf_ord hf₁
        refine ⟨A', B', f₁,
          isNonDicriticalGerm_blowXC c hnd hA₁ hB₁,
          dvd_mul_right _ _, hA'_ndX0,
          squarefree_strictTransform_blowXC c hf_sq hf₁ hf₁_ndX0,
          hf₁_ndX0,
          blowXC_strictTransform_invariance c hA₁ hB₁ hf₁ hf₁_ndX0 hinv,
          hf₁, hPω_ne, hPf_ne, hA'_yord, hf₁_yord, ?_, ?_⟩
        · rintro rfl ⟨q, hq⟩
          have hA₁_X1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A₁ := by
            have h1 : X 0 ^ ν * A₁ = X 0 * X 1 * subst (blowXC 0) q := by
              rw [← hA₁, hq, subst_blowXC_mul, subst_blowXC_X1, map_zero, zero_add]
            have hX1_dvd : X 1 ∣ X 0 ^ ν * A₁ := ⟨X 0 * subst (blowXC 0) q, by linear_combination h1⟩
            -- `¬ X 1 ∣ X 0 ^ ν` is not needed; use `swapXY` + `dvd_of_dvd_X0_pow_mul`? Even simpler:
            -- `subst (blowXC 0) q` is divisible by `X 0 ^ (ν - 1)` when `ν ≥ 1`, or directly:
            -- `X 1 ∣ A₁` iff `∀ n, coeff (single 0 n) A₁ = 0`!
            rw [← X0_dvd_swapXY_iff, X0_dvd_iff]
            intro n
            dsimp only [evalU0]
            rw [coeff_swapXY]
            have hfmt : Finsupp.single (0 : Fin 2) ((Finsupp.single (1 : Fin 2) n) 1) +
                Finsupp.single 1 ((Finsupp.single (1 : Fin 2) n) 0) = Finsupp.single 0 n := by
              ext i; fin_cases i <;> simp
            rw [hfmt]
            have h2 := congr_arg (coeff (Finsupp.single 0 (ν + n))) h1
            rw [coeff_X0_pow_mul'] at h2
            have hle : ν ≤ (Finsupp.single (0 : Fin 2) (ν + n)) 0 := by simp
            have hsub : Finsupp.single (0 : Fin 2) (ν + n) - Finsupp.single 0 ν = Finsupp.single 0 n := by
              ext i; fin_cases i <;> simp
            rw [if_pos hle, hsub] at h2
            rw [h2, show X 0 * X 1 * subst (blowXC 0) q = (X 0 * subst (blowXC 0) q) * X 1 by ring,
              coeff_mul_X_eq]
            have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 (ν + n)) := by
              intro h; have := h 1; simp at this
            rw [if_neg hnot]
          dsimp only [A']; rw [map_zero, zero_add]
          exact dvd_add hA₁_X1 (dvd_mul_right _ _)
        · rintro rfl hf_ndX1 ⟨q, hq⟩
          apply hf_ndX1
          -- If `X 1 ∣ f₁`, then `coeff (single 0 n) f = 0` for all `n` (from `coeff_subst_blowXC_eq_poly_comp 0 f n 0`), so `X 1 ∣ f`!
          rw [← X0_dvd_swapXY_iff, X0_dvd_iff]
          intro n
          dsimp only [evalU0]
          rw [coeff_swapXY]
          have hfmt : Finsupp.single (0 : Fin 2) ((Finsupp.single (1 : Fin 2) n) 1) +
              Finsupp.single 1 ((Finsupp.single (1 : Fin 2) n) 0) = Finsupp.single 0 n := by
            ext i; fin_cases i <;> simp
          rw [hfmt]
          by_cases hn : n < r
          · exact hf_ord.1 _ (by unfold totalDeg; simp; omega)
          · have h2 := congr_arg (coeff (Finsupp.single 0 n)) hf₁
            rw [hq, show X 0 ^ r * (X 1 * q) = (X 0 ^ r * q) * X 1 by ring, coeff_mul_X_eq] at h2
            have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 n) := by
              intro h; have := h 1; simp at this
            rw [if_neg hnot] at h2
            have h3 := coeff_subst_blowXC_eq_poly_comp 0 f n 0
            simp only [Finsupp.single_zero, add_zero, map_zero, zero_add, Polynomial.comp_X] at h3
            rw [h2, coeff_eval₂_homogPart, if_pos (Nat.zero_le _), Nat.sub_zero,
              Finsupp.single_zero, add_zero] at h3
            exact h3.symm
      -- Extract `hPω_ne` and `hPf_ne` from `c = 0`.
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hPω_ne, hPf_ne, _, _, _, _⟩ := hchart1_step 0
      -- Corner helper: if `X 1 ∣ A`, then `1 ≤ Pω.rootMultiplicity 0`.
      have hPω_root0 : ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A) → 1 ≤ Pω.rootMultiplicity 0 := by
        intro hA_X1
        rw [Polynomial.le_rootMultiplicity_iff hPω_ne, pow_one,
          Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]
        dsimp only [Pω]
        rw [coeff_eval₂_homogPart, if_pos (Nat.zero_le _), Nat.sub_zero, Finsupp.single_zero,
          add_zero]
        have hG_X1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ G :=
          dvd_add (dvd_mul_of_dvd_right hA_X1 _) (dvd_mul_right _ _)
        rcases hG_X1 with ⟨q, hq⟩
        rw [hq, mul_comm, coeff_mul_X_eq]
        have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 (ν + 1)) := by
          intro h; have := h 1; simp at this
        rw [if_neg hnot]
      -- Chart 1 bound: `s ≤ Pω.natDegree`, and if `X 1 ∣ A ∧ ¬ X 1 ∣ f`, then `s + 1 ≤ Pω.natDegree`!
      have hchart1_bound :
          s ≤ Pω.natDegree ∧
          (((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A) →
           ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ f) →
           s + 1 ≤ Pω.natDegree) := by
        -- For every root `c ∈ Pf.roots.toFinset`, apply IH (either outer `m_c < m` or inner `δ' < δ`).
        have hroot_le : ∀ c ∈ Pf.roots.toFinset,
            Pf.rootMultiplicity c ≤ Pω.rootMultiplicity c ∧
            (c = 0 → ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A) →
             ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ f) →
             Pf.rootMultiplicity 0 + 1 ≤ Pω.rootMultiplicity 0) := by
          intro c hc
          obtain ⟨A', B', f₁, hnd', hB'_X0, hA'_ndX0, hf₁_sq, hf₁_ndX0, hinv', hf₁,
            _, _, hA'_yord, hf₁_yord, hcornerA, hcornerf⟩ := hchart1_step c
          set mc := Pf.rootMultiplicity c
          have hmc_pos : 1 ≤ mc := by
            have hr : Pf.IsRoot c := (Polynomial.mem_roots hPf_ne).mp (Multiset.mem_toFinset.mp hc)
            exact (Polynomial.rootMultiplicity_pos hPf_ne).mpr hr
          have hmc_le_m : mc ≤ m := by
            have h1 : mc ≤ s := by
              dsimp only [s]; rw [← sum_rootMultiplicity_eq_natDegree hPf_ne]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc
            omega
          by_cases hlt : mc < m
          · obtain ⟨u₁, W₁, hu₁, hW₁, hf₁W₁⟩ := mk_weierstrass f₁ hf₁_sq hf₁_ndX0 (by omega)
            rw [hf₁_yord] at hW₁
            have hih := ih_m mc hlt hmc_pos (psOrder1D (discPoly W₁ mc)) A' B' f₁
              hnd' hB'_X0 hA'_ndX0 hf₁_sq hf₁_ndX0 hf₁_yord
              ⟨u₁, W₁, hu₁, hW₁, hf₁W₁, rfl⟩ hinv'
            rw [hA'_yord] at hih
            refine ⟨hih.1, fun hc0 hA_X1 hf_ndX1 ↦ ?_⟩
            subst hc0
            exact hih.2 (hcornerA rfl hA_X1) (hcornerf rfl hf_ndX1)
          · have hmc_eq : mc = m := by omega
            have hr_eq : r = m := by
              have h1 : mc ≤ s := by
                dsimp only [s]; rw [← sum_rootMultiplicity_eq_natDegree hPf_ne]
                exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc
              omega
            -- Apply `discPoly_blowXC_scale` to get `psOrder1D (discPoly W₁' m) < δ`!
            obtain ⟨u₀, W₀, hu₀, hW₀, hfW₀, hδ₀⟩ := hW_ex
            -- First express `subst (blowXC c) (polyToMvPS W₀) = X 0 ^ m * (u' * f₁)` with `u'` a unit.
            have hsu_unit : IsUnit (subst (blowXC c) u₀) := by
              rw [MvPowerSeries.isUnit_iff_constantCoeff]
              have hcc_eq : constantCoeff (subst (blowXC c) u₀) = constantCoeff u₀ := by
                rw [← coeff_zero_eq_constantCoeff, coeff_subst (hasSubst_blowXC c),
                  finsum_eq_single _ 0]
                · simp [coeff_zero_eq_constantCoeff]
                · intro e he
                  have hzero : constantCoeff (e.prod fun i n ↦ (blowXC c i) ^ n) = 0 := by
                    have hex : ∃ i : Fin 2, e i ≠ 0 := by
                      by_contra hall; push Not at hall; exact he (Finsupp.ext hall)
                    rcases hex with ⟨i, hi⟩
                    rw [fin2_finsupp_prod e _ (fun _ ↦ pow_zero _), map_mul, map_pow, map_pow]
                    fin_cases i
                    · have hi0 : e 0 ≠ 0 := hi
                      simp only [blowXC, Matrix.cons_val_zero, constantCoeff_X, zero_pow hi0,
                        zero_mul]
                    · have hi1 : e 1 ≠ 0 := hi
                      simp only [blowXC, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
                        constantCoeff_X, zero_mul, zero_pow hi1, mul_zero]
                  rw [coeff_zero_eq_constantCoeff, hzero, smul_zero]
              rw [hcc_eq]
              exact (MvPowerSeries.isUnit_iff_constantCoeff).mp hu₀
            rcases hsu_unit with ⟨suU, hsuU⟩
            have hsubW₀ : subst (blowXC c) (polyToMvPS W₀) =
                X 0 ^ m * ((↑(suU⁻¹) : MvPowerSeries (Fin 2) ℂ) * f₁) := by
              have h1 : (↑suU : MvPowerSeries (Fin 2) ℂ) * subst (blowXC c) (polyToMvPS W₀) =
                  X 0 ^ m * f₁ := by
                rw [hsuU, ← subst_blowXC_mul, ← hfW₀, hf₁, hr_eq]
              have h2 := congr_arg ((↑(suU⁻¹) : MvPowerSeries (Fin 2) ℂ) * ·) h1
              rw [← mul_assoc, Units.inv_mul, one_mul] at h2
              rw [h2]; ring
            -- Define `Wtilde = W₀.comp (C (C c * X) + C X * X)` and show `polyToMvPS Wtilde = subst (blowXC c) (polyToMvPS W₀)`.
            let Wtilde : Polynomial (PowerSeries ℂ) :=
              W₀.comp (Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                Polynomial.C PowerSeries.X * Polynomial.X)
            have hWtilde_ps : polyToMvPS Wtilde = subst (blowXC c) (polyToMvPS W₀) := by
              have hW₀_sum : W₀ = ∑ j ∈ Finset.range (m + 1),
                  Polynomial.C (W₀.coeff j) * Polynomial.X ^ j :=
                Polynomial.as_sum_range_C_mul_X_pow' (n := m + 1) W₀ (by rw [hW₀.2.1]; omega)
              have hem_sub : ∀ φ : PowerSeries ℂ,
                  subst (blowXC c) (embedX0 φ) = embedX0 φ := by
                intro φ; ext e
                rw [coeff_subst (hasSubst_blowXC c), coeff_embedX0]
                by_cases he1 : e 1 = 0
                · rw [if_pos he1, finsum_eq_single _ (Finsupp.single 0 (e 0))]
                  · rw [coeff_embedX0]
                    simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
                      Finsupp.single_eq_same, smul_eq_mul]
                    rw [fin2_finsupp_prod _ _ (fun _ ↦ pow_zero _)]
                    simp only [Finsupp.single_eq_same,
                      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
                      pow_zero, mul_one, blowXC, Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
                    have hfmt : Finsupp.single (0 : Fin 2) (e 0) = e := by
                      ext i; fin_cases i <;> simp [he1]
                    rw [hfmt]; simp
                  · intro a ha
                    by_cases ha1 : a 1 = 0
                    · have ha0 : a 0 ≠ e 0 := fun h0 ↦ ha (by ext i; fin_cases i <;> simp [h0, ha1])
                      rw [fin2_finsupp_prod a _ (fun _ ↦ pow_zero _), ha1, pow_zero, mul_one]
                      simp only [blowXC, Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
                      have hne' : e ≠ Finsupp.single (0 : Fin 2) (a 0) := fun h ↦
                        ha0 (by have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simpa using this.symm)
                      rw [if_neg hne', smul_zero]
                    · rw [coeff_embedX0, if_neg ha1, zero_smul]
                · rw [if_neg he1]
                  refine finsum_eq_zero_of_forall_eq_zero fun a ↦ ?_
                  by_cases ha1 : a 1 = 0
                  · rw [fin2_finsupp_prod a _ (fun _ ↦ pow_zero _), ha1, pow_zero, mul_one]
                    simp only [blowXC, Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
                    have hne' : e ≠ Finsupp.single (0 : Fin 2) (a 0) := fun h ↦ he1 (by rw [h]; simp)
                    rw [if_neg hne', smul_zero]
                  · rw [coeff_embedX0, if_neg ha1, zero_smul]
              have hlin : polyToMvPS (Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                  Polynomial.C PowerSeries.X * Polynomial.X) = X 0 * (C c + X 1) := by
                rw [map_add, map_mul, polyToMvPS_C, polyToMvPS_C, polyToMvPS_X]
                have hemX : embedX0 (PowerSeries.X : PowerSeries ℂ) = X 0 := by
                  ext e; rw [coeff_embedX0, coeff_X_eq]
                  by_cases he1 : e 1 = 0
                  · rw [if_pos he1, PowerSeries.coeff_X]
                    by_cases he0 : e 0 = 1
                    · have hfmt : e = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [he0, he1]
                      rw [if_pos he0, hfmt, if_pos rfl]
                    · have hne : e ≠ Finsupp.single 0 1 := fun h ↦ he0 (by rw [h]; simp)
                      rw [if_neg he0, if_neg hne]
                  · have hne : e ≠ Finsupp.single 0 1 := fun h ↦ he1 (by rw [h]; simp)
                    rw [if_neg he1, if_neg hne]
                have hemC : embedX0 (PowerSeries.C c : PowerSeries ℂ) = C c := by
                  ext e; rw [coeff_embedX0, coeff_C]
                  by_cases he1 : e 1 = 0
                  · rw [if_pos he1, PowerSeries.coeff_C]
                    by_cases he0 : e 0 = 0
                    · have hfmt : e = 0 := by ext i; fin_cases i <;> simp [he0, he1]
                      rw [if_pos he0, hfmt, if_pos rfl]
                    · have hne : e ≠ 0 := fun h ↦ he0 (by rw [h]; simp)
                      rw [if_neg he0, if_neg hne]
                  · have hne : e ≠ 0 := fun h ↦ he1 (by rw [h]; simp)
                    rw [if_neg he1, if_neg hne]
                rw [embedX0_mul, hemC, hemX]; ring
              dsimp only [Wtilde]
              conv_lhs => rw [hW₀_sum]
              conv_rhs => rw [hW₀_sum]
              rw [Polynomial.sum_comp, map_sum, map_sum, ← substAlgHom_apply (hasSubst_blowXC c),
                map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
                map_mul, map_pow, polyToMvPS_C, hlin, map_mul, map_mul, polyToMvPS_C,
                polyToMvPS_X_pow, map_pow, substAlgHom_apply, substAlgHom_apply, hem_sub,
                subst_blowXC_X1]
            -- Every coefficient of `Wtilde` has `PowerSeries.coeff n = 0` for `n < m`, and `Wtilde.natDegree ≤ m`.
            have hWtilde_deg : Wtilde.natDegree ≤ m := by
              dsimp only [Wtilde]
              refine le_trans Polynomial.natDegree_comp_le ?_
              rw [hW₀.2.1]
              have hlin_deg : (Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                  Polynomial.C PowerSeries.X * Polynomial.X).natDegree ≤ 1 := by
                refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
                exact le_trans Polynomial.natDegree_mul_le (by simp)
              exact le_trans (Nat.mul_le_mul_left m hlin_deg) (by omega)
            have hWtilde_lo : ∀ j n, n < m → PowerSeries.coeff n (Wtilde.coeff j) = 0 := by
              intro j n hn
              have hc1 := congr_arg (coeff (Finsupp.single 0 n + Finsupp.single 1 j))
                (hWtilde_ps.trans hsubW₀)
              rw [coeff_polyToMvPS, coeff_X0_pow_mul'] at hc1
              have hlt' : ¬ (m ≤ (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0) := by
                simp; omega
              rw [if_neg hlt'] at hc1
              simpa using hc1
            let W₁' : Polynomial (PowerSeries ℂ) :=
              ∑ j ∈ Finset.range (m + 1),
                Polynomial.C (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + m) (Wtilde.coeff j)) *
                  Polynomial.X ^ j
            have hW₁'_coeff : ∀ j, W₁'.coeff j =
                if j ≤ m then PowerSeries.mk fun n ↦ PowerSeries.coeff (n + m) (Wtilde.coeff j)
                else 0 := by
              intro j; dsimp only [W₁']; rw [Polynomial.finsetSum_coeff]
              by_cases hj : j ≤ m
              · rw [if_pos hj, Finset.sum_eq_single j]
                · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                · intro b _ hb; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hb]
                · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
              · rw [if_neg hj]; refine Finset.sum_eq_zero fun b hb ↦ ?_
                rw [Finset.mem_range] at hb
                simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show j ≠ b by omega]
            have hcomp : Wtilde = Polynomial.C (PowerSeries.X ^ m) * W₁' := by
              ext j n
              rw [Polynomial.coeff_C_mul, hW₁'_coeff j]
              by_cases hj : j ≤ m
              · rw [if_pos hj, PowerSeries.coeff_X_pow_mul']
                split_ifs with hn
                · simp [Nat.sub_add_cancel hn]
                · exact hWtilde_lo j n (by omega)
              · rw [if_neg hj, mul_zero,
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Wtilde.natDegree < j),
                  map_zero]
            have hW₁'_ps : polyToMvPS W₁' = (↑(suU⁻¹) : MvPowerSeries (Fin 2) ℂ) * f₁ := by
              apply X0_pow_mul_cancel (k := m)
              have h1 : X 0 ^ m * polyToMvPS W₁' = polyToMvPS Wtilde := by
                rw [hcomp, map_mul, polyToMvPS_C, embedX0_pow]
                have hemX : embedX0 (PowerSeries.X : PowerSeries ℂ) = X 0 := by
                  ext e; rw [coeff_embedX0, coeff_X_eq]
                  by_cases he1 : e 1 = 0
                  · rw [if_pos he1, PowerSeries.coeff_X]
                    by_cases he0 : e 0 = 1
                    · have hfmt : e = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [he0, he1]
                      rw [if_pos he0, hfmt, if_pos rfl]
                    · have hne : e ≠ Finsupp.single 0 1 := fun h ↦ he0 (by rw [h]; simp)
                      rw [if_neg he0, if_neg hne]
                  · have hne : e ≠ Finsupp.single 0 1 := fun h ↦ he1 (by rw [h]; simp)
                    rw [if_neg he1, if_neg hne]
                rw [hemX]
              rw [h1, hWtilde_ps, hsubW₀]
            have hW₁'_deg_le : W₁'.natDegree ≤ m := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
              rw [hW₁'_coeff, if_neg (by omega)]
            have hW₁'_cm : W₁'.coeff m = 1 := by
              -- From `hcomp`, `Wtilde.coeff m = X ^ m * W₁'.coeff m`. And `W₀` is monic of degree `m`,
              -- so `Wtilde.coeff m = X ^ m`!
              have hWt_m : Wtilde.coeff m = PowerSeries.X ^ m := by
                dsimp only [Wtilde]
                have hW₀_sum : W₀ = ∑ j ∈ Finset.range (m + 1),
                    Polynomial.C (W₀.coeff j) * Polynomial.X ^ j :=
                  Polynomial.as_sum_range_C_mul_X_pow' (n := m + 1) W₀ (by rw [hW₀.2.1]; omega)
                conv_lhs => rw [hW₀_sum]
                rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
                · have hWm : W₀.coeff m = 1 := by rw [← hW₀.2.1]; exact hW₀.1.leadingCoeff
                  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
                    Polynomial.X_comp, hWm, map_one, one_mul]
                  -- Leading coefficient of `(C (C c * X) + C X * X) ^ m` at `X ^ m` is `X ^ m`.
                  have hlead : ∀ n : ℕ,
                      ((Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                        Polynomial.C PowerSeries.X * Polynomial.X) ^ n).coeff n =
                        PowerSeries.X ^ n := by
                    intro n; induction n with
                    | zero => simp
                    | succ n ih =>
                      rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
                        show _ * (Polynomial.C PowerSeries.X * Polynomial.X) =
                          (_ * Polynomial.C PowerSeries.X) * Polynomial.X by ring,
                        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih]
                      have hdeg_n : ((Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                          Polynomial.C PowerSeries.X * Polynomial.X) ^ n).natDegree ≤ n := by
                        refine le_trans Polynomial.natDegree_pow_le ?_
                        have h1 : (Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                            Polynomial.C PowerSeries.X * Polynomial.X).natDegree ≤ 1 := by
                          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
                          exact le_trans Polynomial.natDegree_mul_le (by simp)
                        exact le_trans (Nat.mul_le_mul_left n h1) (by omega)
                      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < n + 1),
                        zero_mul, zero_add, pow_succ]
                  exact hlead m
                · intro j hj hne
                  rw [Finset.mem_range] at hj
                  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
                    Polynomial.X_comp, Polynomial.coeff_C_mul]
                  have hdeg_j : ((Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                      Polynomial.C PowerSeries.X * Polynomial.X) ^ j).natDegree ≤ j := by
                    refine le_trans Polynomial.natDegree_pow_le ?_
                    have h1 : (Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                        Polynomial.C PowerSeries.X * Polynomial.X).natDegree ≤ 1 := by
                      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
                      exact le_trans Polynomial.natDegree_mul_le (by simp)
                    exact le_trans (Nat.mul_le_mul_left j h1) (by omega)
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < m), mul_zero]
                · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
              ext n
              have hc_eq := congr_arg (fun P : Polynomial (PowerSeries ℂ) ↦
                PowerSeries.coeff (n + m) (P.coeff m)) hcomp
              rw [hWt_m, Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at hc_eq
              simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hc_eq
              rw [← hc_eq, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
              by_cases hn : n = 0
              · subst hn; simp
              · simp [hn, show n + m ≠ m by omega]
            have hW₁'_deg : W₁'.natDegree = m :=
              le_antisymm hW₁'_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hW₁'_cm]; exact one_ne_zero))
            have hW₁' : IsWeierstrassPoly W₁' m := by
              refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hW₁'_deg, hW₁'_cm],
                hW₁'_deg, fun j hj ↦ ?_⟩
              have hreg_f₁ : IsYRegular f₁ m := by
                have := isYRegular_yOrder hf₁_ndX0; rwa [hf₁_yord, hmc_eq] at this
              have h1 := congr_arg (coeff (Finsupp.single (1 : Fin 2) j)) hW₁'_ps
              rw [coeff_polyToMvPS] at h1
              simp only [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                Finsupp.single_eq_same, PowerSeries.coeff_zero_eq_constantCoeff] at h1
              rw [h1, coeff_mul]
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
              have hx20 : x.2 0 = 0 := by
                have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hx; simp at this; omega
              have hx21 : x.2 1 < m := by
                have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) hx; simp at this; omega
              have hfmt : x.2 = Finsupp.single 1 (x.2 1) := by ext i; fin_cases i <;> simp [hx20]
              rw [hfmt, ← coeff_sliceX_zero_m, hreg_f₁.1 (x.2 1) hx21, mul_zero]
            have hscale := discPoly_blowXC_scale hm2 c (le_of_eq hW₀.2.1) (le_of_eq hW₁'.2.1) hcomp
            -- `discPoly W₀ m ≠ 0` by `discPoly_ne_zero_of_squarefree`!
            have hW₀_sq : Squarefree (polyToMvPS W₀) := by
              intro g ⟨q, hq⟩
              exact hf_sq g ⟨u₀ * q, by rw [hfW₀, hq]; ring⟩
            have hd0_ne : discPoly W₀ m ≠ 0 := discPoly_ne_zero_of_squarefree hm2 hW₀ hW₀_sq
            have hd1_ne : discPoly W₁' m ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hscale; exact hd0_ne hscale
            have hord_eq : psOrder1D (discPoly W₀ m) = m * (m - 1) + psOrder1D (discPoly W₁' m) := by
              rw [hscale, psOrder1D_X_pow_mul (m * (m - 1)) hd1_ne]
            have hdrop : psOrder1D (discPoly W₁' m) < δ := by
              rw [← hδ₀, hord_eq]
              have hpos : 2 ≤ m * (m - 1) := by nlinarith
              omega
            have hf₁W₁' : f₁ = (↑suU : MvPowerSeries (Fin 2) ℂ) * polyToMvPS W₁' := by
              rw [hW₁'_ps, ← mul_assoc, Units.mul_inv, one_mul]
            have hih := ih_δ (psOrder1D (discPoly W₁' m)) hdrop A' B' f₁
              hnd' hB'_X0 hA'_ndX0 hf₁_sq hf₁_ndX0 (hf₁_yord.trans hmc_eq)
              ⟨(↑suU : MvPowerSeries (Fin 2) ℂ), W₁', suU.isUnit, hW₁', hf₁W₁', rfl⟩ hinv'
            rw [hA'_yord] at hih
            refine ⟨by rw [hmc_eq]; exact hih.1, fun hc0 hA_X1 hf_ndX1 ↦ ?_⟩
            subst hc0
            rw [show Pf.rootMultiplicity 0 = m from hmc_eq]
            exact hih.2 (hcornerA rfl hA_X1) (hcornerf rfl hf_ndX1)
        refine ⟨?_, fun hA_X1 hf_ndX1 ↦ ?_⟩
        · calc s = ∑ c ∈ Pf.roots.toFinset, Pf.rootMultiplicity c :=
                (sum_rootMultiplicity_eq_natDegree hPf_ne).symm
            _ ≤ ∑ c ∈ Pf.roots.toFinset, Pω.rootMultiplicity c :=
                Finset.sum_le_sum fun c hc ↦ (hroot_le c hc).1
            _ ≤ Pω.natDegree := sum_rootMultiplicity_le_natDegree hPω_ne _
        · by_cases h0mem : (0 : ℂ) ∈ Pf.roots.toFinset
          · have hsplit_Pf := Finset.add_sum_erase Pf.roots.toFinset (fun c ↦ Pf.rootMultiplicity c) h0mem
            have hsplit_Pω := Finset.add_sum_erase Pf.roots.toFinset (fun c ↦ Pω.rootMultiplicity c) h0mem
            have hrest : ∑ c ∈ Pf.roots.toFinset.erase 0, Pf.rootMultiplicity c ≤
                ∑ c ∈ Pf.roots.toFinset.erase 0, Pω.rootMultiplicity c :=
              Finset.sum_le_sum fun c hc ↦ (hroot_le c (Finset.mem_of_mem_erase hc)).1
            have h0le := (hroot_le 0 h0mem).2 rfl hA_X1 hf_ndX1
            have hsum_le := sum_rootMultiplicity_le_natDegree hPω_ne Pf.roots.toFinset
            have hs_eq := sum_rootMultiplicity_eq_natDegree hPf_ne
            omega
          · have hsum_le := sum_rootMultiplicity_le_natDegree hPω_ne (insert (0 : ℂ) Pf.roots.toFinset)
            rw [Finset.sum_insert h0mem] at hsum_le
            have hrest : s ≤ ∑ c ∈ Pf.roots.toFinset, Pω.rootMultiplicity c := by
              dsimp only [s]; rw [← sum_rootMultiplicity_eq_natDegree hPf_ne]
              exact Finset.sum_le_sum fun c hc ↦ (hroot_le c hc).1
            have h0pos := hPω_root0 hA_X1
            omega
      -- Now split into Case 1 (`r = m`) vs Case 2 (`r < m`).
      by_cases hrm : r = m
      · -- Case 1: `r = m`. Then `s = m` since `coeff (single 1 m) f ≠ 0`!
        have hs_eq_m : s = m := by
          apply le_antisymm (by omega)
          have hcoeff_m : Pf.coeff m ≠ 0 := by
            dsimp only [Pf]
            rw [coeff_eval₂_homogPart, if_pos (by omega), hrm, Nat.sub_self, Finsupp.single_zero,
              zero_add, ← hmf, ← coeff_sliceX_zero_m]
            exact (isYRegular_yOrder hf_ndX0).2
          exact Polynomial.le_natDegree_of_ne_zero hcoeff_m
        refine ⟨by omega, fun hA_X1 hf_ndX1 ↦ ?_⟩
        have := hchart1_bound.2 hA_X1 hf_ndX1; omega
      · -- Case 2: `r < m`. Combine Chart 1 with Chart 2 (`swapXY ∘ blowXC 0 ∘ swapXY`)!
        have hr_lt_m : r < m := by omega
        have hr_pos : 1 ≤ r := by
          by_contra h0; have hr0 : r = 0 := by omega
          have hcc_f : constantCoeff f = 0 := by
            rw [← coeff_zero_eq_constantCoeff, show (0 : Fin 2 →₀ ℕ) = Finsupp.single 1 0 by simp,
              ← coeff_sliceX_zero_m]
            exact (isYRegular_yOrder hf_ndX0).1 0 (by omega)
          rcases hf_ord.2 with ⟨e, he, hc⟩
          have he0 : e = 0 := by ext i; fin_cases i <;> unfold totalDeg at he <;> simp <;> omega
          subst he0; rw [coeff_zero_eq_constantCoeff] at hc; exact hc hcc_f
        -- Swap `(x, y)` and blow up at `c = 0`: `(u, v) ↦ (u v, u)`.
        let As := swapXY B
        let Bs := swapXY A
        let fs := swapXY f
        have hnd_s : IsNonDicriticalGerm As Bs := isNonDicriticalGerm_swapXY hnd
        have hAs_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e As = 0 := fun e he ↦ by
          dsimp only [As]; rw [coeff_swapXY]; exact hB_lo _ (by unfold totalDeg at he ⊢; simp; omega)
        have hBs_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e Bs = 0 := fun e he ↦ by
          dsimp only [Bs]; rw [coeff_swapXY]; exact hA_lo _ (by unfold totalDeg at he ⊢; simp; omega)
        have hfs_ord : HasOrder fs r := hasOrder_swapXY hf_ord
        obtain ⟨As₁, hAs₁, _⟩ := blowXC_factor 0 hAs_lo
        obtain ⟨Bs₁, hBs₁, _⟩ := blowXC_factor 0 hBs_lo
        obtain ⟨fs₁, hfs₁, _⟩ := blowXC_factor 0 hfs_ord.1
        let At := As₁ + (C (0 : ℂ) + X 1) * Bs₁
        let Bt := X 0 * Bs₁
        have hnd_t : IsNonDicriticalGerm At Bt := isNonDicriticalGerm_blowXC 0 hnd_s hAs₁ hBs₁
        have hBt_X0 : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ Bt := dvd_mul_right _ _
        -- `Gs := swapXY G = X 0 * As + X 1 * Bs` has `subst (blowXC 0) Gs = X 0 ^ (ν + 1) * At`.
        have hGs_eq : swapXY G = X 0 * As + X 1 * Bs := by
          dsimp only [G, As, Bs]
          rw [swapXY_add, swapXY_mul, swapXY_mul, swapXY_X0, swapXY_X1, add_comm]
        have hGs₁ : subst (blowXC 0) (swapXY G) = X 0 ^ (ν + 1) * At := by
          rw [hGs_eq]
          dsimp only [At]
          rw [← substAlgHom_apply (hasSubst_blowXC 0), map_add, map_mul, map_mul,
            substAlgHom_X, substAlgHom_X, substAlgHom_apply, substAlgHom_apply, hAs₁, hBs₁]
          simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ]
          ring
        obtain ⟨_, hAt_ndX0, hAt_yord⟩ := yOrder_blowXC_eq_rootMultiplicity 0 (hasOrder_swapXY hG_ord) hGs₁
        obtain ⟨_, hfs₁_ndX0, hfs₁_yord⟩ := yOrder_blowXC_eq_rootMultiplicity 0 hfs_ord hfs₁
        have hfs₁_sq : Squarefree fs₁ :=
          squarefree_strictTransform_blowXC 0 (squarefree_swapXY hf_sq) hfs₁ hfs₁_ndX0
        have hfs₁_inv : fs₁ ∣ (At * psDeriv 1 fs₁ - Bt * psDeriv 0 fs₁) :=
          blowXC_strictTransform_invariance 0 hAs₁ hBs₁ hfs₁ hfs₁_ndX0 (invariant_swapXY hinv)
        -- `X 1 ∣ At` (since `X 1 ∣ As = swapXY B`!), `¬ X 1 ∣ fs₁`, and `yOrder (swapXY fs₁) = m - r`!
        have hAs_X1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ As := (X1_dvd_swapXY_iff B).mpr hB_X0
        have hAt_X1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ At := by
          rcases hAs_X1 with ⟨q, hq⟩
          have hAs₁_X1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ As₁ := by
            have h1 : X 0 ^ ν * As₁ = X 0 * X 1 * subst (blowXC 0) q := by
              rw [← hAs₁, hq, subst_blowXC_mul, subst_blowXC_X1, map_zero, zero_add]
            rw [← X0_dvd_swapXY_iff, X0_dvd_iff]; intro n; dsimp only [evalU0]; rw [coeff_swapXY]
            have hfmt : Finsupp.single (0 : Fin 2) ((Finsupp.single (1 : Fin 2) n) 1) +
                Finsupp.single 1 ((Finsupp.single (1 : Fin 2) n) 0) = Finsupp.single 0 n := by
              ext i; fin_cases i <;> simp
            rw [hfmt]
            have h2 := congr_arg (coeff (Finsupp.single 0 (ν + n))) h1
            rw [coeff_X0_pow_mul'] at h2
            have hle : ν ≤ (Finsupp.single (0 : Fin 2) (ν + n)) 0 := by simp
            have hsub : Finsupp.single (0 : Fin 2) (ν + n) - Finsupp.single 0 ν = Finsupp.single 0 n := by
              ext i; fin_cases i <;> simp
            rw [if_pos hle, hsub] at h2
            rw [h2, show X 0 * X 1 * subst (blowXC 0) q = (X 0 * subst (blowXC 0) q) * X 1 by ring,
              coeff_mul_X_eq]
            have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 (ν + n)) := by
              intro h; have := h 1; simp at this
            rw [if_neg hnot]
          dsimp only [At]; rw [map_zero, zero_add]
          exact dvd_add hAs₁_X1 (dvd_mul_right _ _)
        obtain ⟨hfs₁_ndX1, hfs₁_sw_yord⟩ := yOrder_swapXY_chart2 hf_ndX0 (by omega) hfs₁
        rw [hmf] at hfs₁_sw_yord
        -- Compute `yOrder At = ν + 1 - Pω.natDegree` and `yOrder fs₁ = r - s`!
        have hAt_yord_eq : yOrder At = ν + 1 - Pω.natDegree := by
          rw [hAt_yord]; exact rootMultiplicity_zero_swapXY_homogPart hG_ord
        have hfs₁_yord_eq : yOrder fs₁ = r - s := by
          rw [hfs₁_yord]; exact rootMultiplicity_zero_swapXY_homogPart hf_ord
        -- Compute `yOrder (swapXY Bt) = k - ν + 1`!
        obtain ⟨hBs₁_ndX1, hBs₁_sw_yord⟩ := yOrder_swapXY_chart2 hA_ndX0 hν_le_k hBs₁
        have hBt_sw_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY Bt) := by
          dsimp only [Bt]; rw [swapXY_mul, swapXY_X0]
          intro hX0
          have h1 : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ 1 ∣ swapXY Bs₁ :=
            X0_pow_dvd_mul_of_not_dvd (by
              intro h; have := (X0_dvd_iff _).mp h 1; dsimp only [evalU0] at this; simp [coeff_X_eq] at this)
              (by simpa [pow_one] using hX0)
          exact hBs₁_ndX1 ((X0_dvd_swapXY_iff Bs₁).mp (by simpa using h1))
        have hBt_sw_yord : yOrder (swapXY Bt) = k - ν + 1 := by
          dsimp only [Bt]; rw [swapXY_mul, swapXY_X0]
          have hX1_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ (X 1 : MvPowerSeries (Fin 2) ℂ)) := by
            intro h; have := (X0_dvd_iff _).mp h 1; dsimp only [evalU0] at this; simp [coeff_X_eq] at this
          have hBs₁_sw_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY Bs₁) := fun h ↦
            hBs₁_ndX1 ((X0_dvd_swapXY_iff Bs₁).mp h)
          rw [yOrder_mul hX1_ndX0 hBs₁_sw_ndX0, hBs₁_sw_yord]
          have hX1_yord : yOrder (X 1 : MvPowerSeries (Fin 2) ℂ) = 1 := by
            apply yOrder_eq_of_isYRegular
            refine ⟨fun j hj ↦ ?_, by rw [coeff_sliceX_zero_m]; simp⟩
            have hj0 : j = 0 := by omega
            subst hj0; rw [coeff_sliceX_zero_m, Finsupp.single_zero, coeff_X_eq]
            have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
              have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) h; simp at this
            simp [h01]
          rw [hX1_yord]; omega
        -- Inequality (A) along `E'`: `r - s ≤ ν - Pω.natDegree`.
        have hineq_A : r - s ≤ ν - Pω.natDegree := by
          by_cases hrs : r - s = 0
          · omega
          · have hpos : 1 ≤ r - s := by omega
            obtain ⟨u₁, W₁, hu₁, hW₁, hf₁W₁⟩ := mk_weierstrass fs₁ hfs₁_sq hfs₁_ndX0 (by omega)
            rw [hfs₁_yord_eq] at hW₁
            have hih := ih_m (r - s) (by omega) hpos (psOrder1D (discPoly W₁ (r - s))) At Bt fs₁
              hnd_t hBt_X0 hAt_ndX0 hfs₁_sq hfs₁_ndX0 hfs₁_yord_eq
              ⟨u₁, W₁, hu₁, hW₁, hf₁W₁, rfl⟩ hfs₁_inv
            have hcorner := hih.2 hAt_X1 hfs₁_ndX1
            rw [hAt_yord_eq] at hcorner
            omega
        -- Inequality (B) along `\tilde E` (via `swapXY` of Chart 2): `m - r ≤ k - ν`.
        have hineq_B : m - r ≤ k - ν := by
          have hpos : 1 ≤ m - r := by omega
          have hlt' : m - r < m := by omega
          have hfs₁_sw_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY fs₁) := fun h ↦
            hfs₁_ndX1 ((X0_dvd_swapXY_iff fs₁).mp h)
          obtain ⟨u₂, W₂, hu₂, hW₂, hf₂W₂⟩ :=
            mk_weierstrass (swapXY fs₁) (squarefree_swapXY hfs₁_sq) hfs₁_sw_ndX0 (by omega)
          rw [hfs₁_sw_yord] at hW₂
          have hih := ih_m (m - r) hlt' hpos (psOrder1D (discPoly W₂ (m - r)))
            (swapXY Bt) (swapXY At) (swapXY fs₁)
            (isNonDicriticalGerm_swapXY hnd_t)
            ((X0_dvd_swapXY_iff At).mpr hAt_X1)
            hBt_sw_ndX0
            (squarefree_swapXY hfs₁_sq)
            hfs₁_sw_ndX0
            hfs₁_sw_yord
            ⟨u₂, W₂, hu₂, hW₂, hf₂W₂, rfl⟩
            (invariant_swapXY hfs₁_inv)
          have hcorner := hih.2 ((X1_dvd_swapXY_iff Bt).mpr hBt_X0)
            (fun h ↦ hfs₁_ndX0 ((X1_dvd_swapXY_iff fs₁).mp h))
          rw [hBt_sw_yord] at hcorner
          omega
        -- Sum the three inequalities!
        refine ⟨by have := hchart1_bound.1; omega, fun hA_X1 hf_ndX1 ↦ ?_⟩
        have := hchart1_bound.2 hA_X1 hf_ndX1
        omega

/-- Clean wrapper for `carnicer_tangency_strong` without the existential Weierstrass witness. -/
theorem carnicer_tangency {A B f : MvPowerSeries (Fin 2) ℂ}
    (hnd : IsNonDicriticalGerm A B)
    (hB_X0 : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ B)
    (hA_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ A))
    (hf_sq : Squarefree f)
    (hf_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f))
    (hm : 1 ≤ yOrder f)
    (hinv : f ∣ (A * psDeriv 1 f - B * psDeriv 0 f)) :
    yOrder f ≤ yOrder A := by
  obtain ⟨u, W, hW, hfW⟩ := weierstrass_preparation (isYRegular_yOrder hf_ndX0)
  exact (carnicer_tangency_strong (yOrder f) hm (psOrder1D (discPoly W (yOrder f)))
    A B f hnd hB_X0 hA_ndX0 hf_sq hf_ndX0 rfl ⟨u, W, u.isUnit, hW, hfW, rfl⟩ hinv).1

/-! ## 3. Local Carnicer Order Bound (`local_carnicer_order_le`: `r ≤ ν + 1`) -/

/-- **Local Carnicer Order Bound (Carnicer 1994, Unconditional, Zero Custom Axioms)**:
For any non-dicritical germ `(A, B)` vanishing in total degree `< ν` with `tangentCone A B ν ≠ 0`,
and any squarefree invariant curve `f` (`f ∣ A f_y - B f_x`) of order `r` (`HasOrder f r`),
we have `r ≤ ν + 1`. -/
theorem local_carnicer_order_le {A B f : MvPowerSeries (Fin 2) ℂ} {ν r : ℕ}
    (hnd : IsNonDicriticalGerm A B)
    (hA_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e A = 0)
    (hB_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e B = 0)
    (htc_ne : tangentCone A B ν ≠ 0)
    (hf_sq : Squarefree f)
    (hf_ord : HasOrder f r)
    (hinv : f ∣ (A * psDeriv 1 f - B * psDeriv 0 f)) :
    r ≤ ν + 1 := by
  let G : MvPowerSeries (Fin 2) ℂ := X 0 * A + X 1 * B
  have hG_hom : homogPart (ν + 1) G = tangentCone A B ν := by
    ext e
    rw [coeff_homogPart]
    unfold tangentCone
    rw [MvPolynomial.coeff_add, mul_comm (MvPolynomial.X 0), mul_comm (MvPolynomial.X 1),
      MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
    have hle_iff : ∀ j : Fin 2, Finsupp.single j 1 ≤ e ↔ j ∈ e.support := by
      intro j; rw [Finsupp.mem_support_iff]; constructor
      · intro h; have := h j; simp at this; omega
      · intro h i; by_cases hij : i = j
        · subst hij; simp; omega
        · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]; exact Nat.zero_le _
    simp only [coeff_homogPart, ← hle_iff]
    dsimp only [G]
    rw [map_add, mul_comm (X 0) A, mul_comm (X 1) B, coeff_mul_X_eq, coeff_mul_X_eq]
    by_cases he : totalDeg e = ν + 1
    · rw [if_pos he]
      by_cases h0 : Finsupp.single (0 : Fin 2) 1 ≤ e <;>
        by_cases h1 : Finsupp.single (1 : Fin 2) 1 ≤ e
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        have he1 : 1 ≤ e 1 := by simpa using h1 1
        have htd0 : totalDeg (e - Finsupp.single 0 1) = ν := by unfold totalDeg at he ⊢; simp; omega
        have htd1 : totalDeg (e - Finsupp.single 1 1) = ν := by unfold totalDeg at he ⊢; simp; omega
        simp [h0, h1, htd0, htd1]
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        have htd0 : totalDeg (e - Finsupp.single 0 1) = ν := by unfold totalDeg at he ⊢; simp; omega
        simp [h0, h1, htd0]
      · have he1 : 1 ≤ e 1 := by simpa using h1 1
        have htd1 : totalDeg (e - Finsupp.single 1 1) = ν := by unfold totalDeg at he ⊢; simp; omega
        simp [h0, h1, htd1]
      · simp [h0, h1]
    · rw [if_neg he]
      by_cases h0 : Finsupp.single (0 : Fin 2) 1 ≤ e <;>
        by_cases h1 : Finsupp.single (1 : Fin 2) 1 ≤ e
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        have he1 : 1 ≤ e 1 := by simpa using h1 1
        have htd0 : totalDeg (e - Finsupp.single 0 1) ≠ ν := by unfold totalDeg at he ⊢; simp; omega
        have htd1 : totalDeg (e - Finsupp.single 1 1) ≠ ν := by unfold totalDeg at he ⊢; simp; omega
        simp [h0, h1, htd0, htd1]
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        have htd0 : totalDeg (e - Finsupp.single 0 1) ≠ ν := by unfold totalDeg at he ⊢; simp; omega
        simp [h0, h1, htd0]
      · have he1 : 1 ≤ e 1 := by simpa using h1 1
        have htd1 : totalDeg (e - Finsupp.single 1 1) ≠ ν := by unfold totalDeg at he ⊢; simp; omega
        simp [h0, h1, htd1]
      · simp [h0, h1]
  have hG_ord : HasOrder G (ν + 1) := by
    refine ⟨fun e he ↦ ?_, ?_⟩
    · dsimp only [G]
      rw [map_add, mul_comm (X 0) A, mul_comm (X 1) B, coeff_mul_X_eq, coeff_mul_X_eq]
      by_cases h0 : Finsupp.single (0 : Fin 2) 1 ≤ e <;>
        by_cases h1 : Finsupp.single (1 : Fin 2) 1 ≤ e
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        have he1 : 1 ≤ e 1 := by simpa using h1 1
        rw [if_pos h0, if_pos h1, hA_lo _ (by unfold totalDeg at he ⊢; simp; omega),
          hB_lo _ (by unfold totalDeg at he ⊢; simp; omega), add_zero]
      · have he0 : 1 ≤ e 0 := by simpa using h0 0
        rw [if_pos h0, if_neg h1, hA_lo _ (by unfold totalDeg at he ⊢; simp; omega), add_zero]
      · have he1 : 1 ≤ e 1 := by simpa using h1 1
        rw [if_neg h0, if_pos h1, hB_lo _ (by unfold totalDeg at he ⊢; simp; omega), zero_add]
      · simp [h0, h1]
    · have hne : homogPart (ν + 1) G ≠ 0 := by rw [hG_hom]; exact htc_ne
      obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
      rw [MvPolynomial.mem_support_iff, coeff_homogPart] at he
      by_cases hdeg : totalDeg e = ν + 1
      · rw [if_pos hdeg] at he; exact ⟨e, hdeg, he⟩
      · rw [if_neg hdeg] at he; exact absurd rfl he
  let Pω : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart (ν + 1) G)
  let Pf : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r f)
  -- Chart 1: `Pf.natDegree ≤ Pω.natDegree`.
  have hPω_deg_le : Pω.natDegree ≤ ν + 1 := natDegree_eval₂_homogPart_le (ν + 1) G
  have hPf_deg_le : Pf.natDegree ≤ r := natDegree_eval₂_homogPart_le r f
  have hchart1_c : ∀ c : ℂ, Pω ≠ 0 ∧ Pf ≠ 0 ∧
      (1 ≤ Pf.rootMultiplicity c → Pf.rootMultiplicity c ≤ Pω.rootMultiplicity c) := by
    intro c
    obtain ⟨A₁, hA₁, _⟩ := blowXC_factor c hA_lo
    obtain ⟨B₁, hB₁, _⟩ := blowXC_factor c hB_lo
    obtain ⟨f₁, hf₁, _⟩ := blowXC_factor c hf_ord.1
    let A' := A₁ + (C c + X 1) * B₁
    let B' := X 0 * B₁
    have hG₁ : subst (blowXC c) G = X 0 ^ (ν + 1) * A' := by
      dsimp only [G, A']
      rw [← substAlgHom_apply (hasSubst_blowXC c), map_add, map_mul, map_mul,
        substAlgHom_X, substAlgHom_X, substAlgHom_apply, substAlgHom_apply, hA₁, hB₁]
      simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ]
      ring
    obtain ⟨hPω_ne, hA'_ndX0, hA'_yord⟩ := yOrder_blowXC_eq_rootMultiplicity c hG_ord hG₁
    obtain ⟨hPf_ne, hf₁_ndX0, hf₁_yord⟩ := yOrder_blowXC_eq_rootMultiplicity c hf_ord hf₁
    refine ⟨hPω_ne, hPf_ne, fun hpos ↦ ?_⟩
    have hle := carnicer_tangency (isNonDicriticalGerm_blowXC c hnd hA₁ hB₁)
      (dvd_mul_right _ _) hA'_ndX0
      (squarefree_strictTransform_blowXC c hf_sq hf₁ hf₁_ndX0)
      hf₁_ndX0 (by rw [hf₁_yord]; exact hpos)
      (blowXC_strictTransform_invariance c hA₁ hB₁ hf₁ hf₁_ndX0 hinv)
    rwa [hf₁_yord, hA'_yord] at hle
  obtain ⟨hPω_ne, hPf_ne, _⟩ := hchart1_c 0
  have hChart1 : Pf.natDegree ≤ Pω.natDegree := by
    calc Pf.natDegree = ∑ c ∈ Pf.roots.toFinset, Pf.rootMultiplicity c :=
          (sum_rootMultiplicity_eq_natDegree hPf_ne).symm
      _ ≤ ∑ c ∈ Pf.roots.toFinset, Pω.rootMultiplicity c := by
          refine Finset.sum_le_sum fun c hc ↦ (hchart1_c c).2.2 ?_
          exact (Polynomial.rootMultiplicity_pos hPf_ne).mpr
            ((Polynomial.mem_roots hPf_ne).mp (Multiset.mem_toFinset.mp hc))
      _ ≤ Pω.natDegree := sum_rootMultiplicity_le_natDegree hPω_ne _
  -- Chart 2 at `c = 0`: `r - Pf.natDegree ≤ ν + 1 - Pω.natDegree`.
  have hChart2 : r - Pf.natDegree ≤ ν + 1 - Pω.natDegree := by
    by_cases h0 : r - Pf.natDegree = 0
    · omega
    · let As := swapXY B
      let Bs := swapXY A
      let fs := swapXY f
      have hAs_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e As = 0 := fun e he ↦ by
        dsimp only [As]; rw [coeff_swapXY]; exact hB_lo _ (by unfold totalDeg at he ⊢; simp; omega)
      have hBs_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e Bs = 0 := fun e he ↦ by
        dsimp only [Bs]; rw [coeff_swapXY]; exact hA_lo _ (by unfold totalDeg at he ⊢; simp; omega)
      have hfs_ord : HasOrder fs r := hasOrder_swapXY hf_ord
      obtain ⟨As₁, hAs₁, _⟩ := blowXC_factor 0 hAs_lo
      obtain ⟨Bs₁, hBs₁, _⟩ := blowXC_factor 0 hBs_lo
      obtain ⟨fs₁, hfs₁, _⟩ := blowXC_factor 0 hfs_ord.1
      let At := As₁ + (C (0 : ℂ) + X 1) * Bs₁
      let Bt := X 0 * Bs₁
      have hGs₁ : subst (blowXC 0) (swapXY G) = X 0 ^ (ν + 1) * At := by
        have hGs_eq : swapXY G = X 0 * As + X 1 * Bs := by
          dsimp only [G, As, Bs]
          rw [swapXY_add, swapXY_mul, swapXY_mul, swapXY_X0, swapXY_X1, add_comm]
        rw [hGs_eq]; dsimp only [At]
        rw [← substAlgHom_apply (hasSubst_blowXC 0), map_add, map_mul, map_mul,
          substAlgHom_X, substAlgHom_X, substAlgHom_apply, substAlgHom_apply, hAs₁, hBs₁]
        simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ]
        ring
      obtain ⟨_, hAt_ndX0, hAt_yord⟩ := yOrder_blowXC_eq_rootMultiplicity 0 (hasOrder_swapXY hG_ord) hGs₁
      obtain ⟨_, hfs₁_ndX0, hfs₁_yord⟩ := yOrder_blowXC_eq_rootMultiplicity 0 hfs_ord hfs₁
      have hAt_eq : yOrder At = ν + 1 - Pω.natDegree := by
        rw [hAt_yord]; exact rootMultiplicity_zero_swapXY_homogPart hG_ord
      have hfs₁_eq : yOrder fs₁ = r - Pf.natDegree := by
        rw [hfs₁_yord]; exact rootMultiplicity_zero_swapXY_homogPart hf_ord
      have hle := carnicer_tangency
        (isNonDicriticalGerm_blowXC 0 (isNonDicriticalGerm_swapXY hnd) hAs₁ hBs₁)
        (dvd_mul_right _ _) hAt_ndX0
        (squarefree_strictTransform_blowXC 0 (squarefree_swapXY hf_sq) hfs₁ hfs₁_ndX0)
        hfs₁_ndX0 (by omega)
        (blowXC_strictTransform_invariance 0 hAs₁ hBs₁ hfs₁ hfs₁_ndX0 (invariant_swapXY hinv))
      rwa [hfs₁_eq, hAt_eq] at hle
  omega

end LogarithmicRigidity
