/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section3Discriminant

/-!
# Section 3 Carnicer Tangency Inequality & Local Carnicer Bound (`r ≤ ν + 1`)

This module proves **Carnicer's Tangency Inequality** (strong form with corner sharpening)
and its immediate corollary, the **Local Carnicer Order Bound** (`local_carnicer_order_le`),
with **zero custom axioms** on top of Mathlib `v4.35.0`:

1. **Strong Carnicer Tangency Inequality** (`carnicer_tangency_strong`):
   Let `(A, B)` be a non-dicritical germ in `ℂ[[x, y]]` with `X 0 ∣ B`, `¬ X 0 ∣ A`, and let
   `f ∈ ℂ[[x, y]]` be a squarefree invariant curve (`f ∣ A f_y - B f_x`) with `¬ X 0 ∣ f` and
   `m := yOrder f ≥ 1`. Writing `k := yOrder A`:
   - Always: `m ≤ k`.
   - Corner sharpening: if `X 1 ∣ A` and `¬ X 1 ∣ f`, then `m + 1 ≤ k`.
2. **Local Carnicer Order Bound** (`local_carnicer_order_le`):
   For any non-dicritical germ `(A, B)` of order `ν` and any squarefree invariant `f` of order `r`
   with `constantCoeff f = 0`, blowing up `(0, 0)` once and applying `carnicer_tangency_strong`
   across all tangent directions yields `r ≤ ν + 1`.
-/

namespace LogarithmicRigidity

open MvPowerSeries

private lemma psDeriv_X_self (j : Fin 2) :
    psDeriv j (X j : MvPowerSeries (Fin 2) ℂ) = 1 := by
  ext e; rw [coeff_psDeriv, coeff_X_eq, coeff_one]
  by_cases h : e = 0
  · subst h; simp
  · rw [ite_eq_right h]
    have hne : e + Finsupp.single j 1 ≠ Finsupp.single j 1 := by
      intro hEq; apply h
      have h0 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hEq
      have h1 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) hEq
      fin_cases j <;> (simp at h0 h1; ext i; fin_cases i <;> simp <;> omega)
    rw [ite_eq_right hne, mul_zero]

/-! ## 1. `yOrder` Basic API and `1 ≤ yOrder A` -/

private lemma coeff_sliceX_zero (f : MvPowerSeries (Fin 2) ℂ) (k : ℕ) :
    PowerSeries.coeff k (sliceX f 0) = coeff (Finsupp.single (1 : Fin 2) k) f := by
  rw [coeff_sliceX, Finsupp.single_zero, zero_add]

/-- Exact `y`-order of `f(0, y)` for `f ∈ ℂ[[x, y]]` (and `0` if `X 0 ∣ f`). -/
noncomputable def yOrder (f : MvPowerSeries (Fin 2) ℂ) : ℕ :=
  sInf { n : ℕ | coeff (Finsupp.single 1 n) f ≠ 0 }

lemma isYRegular_yOrder {f : MvPowerSeries (Fin 2) ℂ} (hnd : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f)) :
    IsYRegular f (yOrder f) := by
  have hne : { n : ℕ | coeff (Finsupp.single 1 n) f ≠ 0 }.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hnd; rw [X0_dvd_iff]; intro n
    by_contra hc; exact (Set.eq_empty_iff_forall_notMem.mp hemp n) hc
  refine ⟨fun j hj ↦ ?_, by rw [coeff_sliceX_zero]; exact Nat.sInf_mem hne⟩
  rw [coeff_sliceX_zero]
  by_contra hc
  exact not_lt_of_ge (Nat.sInf_le (hc : j ∈ { n : ℕ | coeff (Finsupp.single 1 n) f ≠ 0 })) hj

lemma yOrder_eq_of_isYRegular {f : MvPowerSeries (Fin 2) ℂ} {m : ℕ} (hreg : IsYRegular f m) :
    yOrder f = m := by
  have hreg2 : coeff (Finsupp.single (1 : Fin 2) m) f ≠ 0 := by
    rw [← coeff_sliceX_zero]; exact hreg.2
  have hreg1 : ∀ n < m, coeff (Finsupp.single (1 : Fin 2) n) f = 0 := fun n hn ↦ by
    rw [← coeff_sliceX_zero]; exact hreg.1 n hn
  apply le_antisymm
  · exact Nat.sInf_le (hreg2 : m ∈ { n : ℕ | coeff (Finsupp.single 1 n) f ≠ 0 })
  · refine le_csInf ⟨m, hreg2⟩ fun n hn ↦ ?_
    by_contra hlt; push Not at hlt
    exact hn (hreg1 n hlt)

lemma yOrder_pos_of_constantCoeff_zero {f : MvPowerSeries (Fin 2) ℂ}
    (hnd : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f)) (hcc : constantCoeff f = 0) :
    1 ≤ yOrder f := by
  have hreg := isYRegular_yOrder hnd
  by_contra h0; have hm0 : yOrder f = 0 := by omega
  have hc := hreg.2
  rw [coeff_sliceX_zero, hm0, Finsupp.single_zero, coeff_zero_eq_constantCoeff] at hc
  exact hc hcc

lemma psOrder_le_yOrder {f : MvPowerSeries (Fin 2) ℂ}
    (hnd : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f)) :
    psOrder f ≤ yOrder f := by
  have hreg := isYRegular_yOrder hnd
  have hreg2 : coeff (Finsupp.single (1 : Fin 2) (yOrder f)) f ≠ 0 := by
    rw [← coeff_sliceX_zero]; exact hreg.2
  exact Nat.sInf_le (⟨Finsupp.single 1 (yOrder f), by simp [totalDeg], hreg2⟩ :
    yOrder f ∈ { n : ℕ | ∃ e : Fin 2 →₀ ℕ, totalDeg e = n ∧ coeff e f ≠ 0 })

lemma yOrder_mul {f g : MvPowerSeries (Fin 2) ℂ}
    (hf : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f))
    (hg : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g)) :
    yOrder (f * g) = yOrder f + yOrder g := by
  have hrf := isYRegular_yOrder hf
  have hrg := isYRegular_yOrder hg
  have hslice : ∀ n, coeff (Finsupp.single 1 n) (f * g) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff (Finsupp.single 1 p.1) f * coeff (Finsupp.single 1 p.2) g := by
    intro n
    rw [coeff_mul]
    refine Finset.sum_bij (fun x _ ↦ (x.1 1, x.2 1)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hx; simpa using this
    · intro x hx y hy hxy
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      have hx0 : x.1 0 = 0 ∧ x.2 0 = 0 := by
        have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx; simp at this; omega
      have hy0 : y.1 0 = 0 ∧ y.2 0 = 0 := by
        have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hy; simp at this; omega
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext (by ext i; fin_cases i <;> simp [hx0.1, hy0.1, h1])
        (by ext i; fin_cases i <;> simp [hx0.2, hy0.2, h2])
    · intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      refine ⟨(Finsupp.single 1 p.1, Finsupp.single 1 p.2), ?_, by simp⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext i; fin_cases i <;> simp [hp]
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hx0 : x.1 0 = 0 ∧ x.2 0 = 0 := by
        have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx; simp at this; omega
      have h1 : x.1 = Finsupp.single 1 (x.1 1) := by ext i; fin_cases i <;> simp [hx0.1]
      have h2 : x.2 = Finsupp.single 1 (x.2 1) := by ext i; fin_cases i <;> simp [hx0.2]
      rw [← h1, ← h2]
  have hrf1 : ∀ j < yOrder f, coeff (Finsupp.single (1 : Fin 2) j) f = 0 := fun j hj ↦ by
    rw [← coeff_sliceX_zero]; exact hrf.1 j hj
  have hrf2 : coeff (Finsupp.single (1 : Fin 2) (yOrder f)) f ≠ 0 := by
    rw [← coeff_sliceX_zero]; exact hrf.2
  have hrg1 : ∀ j < yOrder g, coeff (Finsupp.single (1 : Fin 2) j) g = 0 := fun j hj ↦ by
    rw [← coeff_sliceX_zero]; exact hrg.1 j hj
  have hrg2 : coeff (Finsupp.single (1 : Fin 2) (yOrder g)) g ≠ 0 := by
    rw [← coeff_sliceX_zero]; exact hrg.2
  apply yOrder_eq_of_isYRegular
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [coeff_sliceX_zero, hslice j]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 < yOrder f
    · rw [hrf1 p.1 hp1, zero_mul]
    · rw [hrg1 p.2 (by omega), mul_zero]
  · rw [coeff_sliceX_zero, hslice (yOrder f + yOrder g), Finset.sum_eq_single (yOrder f, yOrder g)]
    · exact mul_ne_zero hrf2 hrg2
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp1 : p.1 < yOrder f
      · rw [hrf1 p.1 hp1, zero_mul]
      · have hp2 : p.2 < yOrder g := by
          by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [hrg1 p.2 hp2, mul_zero]
    · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

/-- If `X 0 ∣ B`, `¬ X 0 ∣ A`, `¬ X 0 ∣ f`, `1 ≤ yOrder f`, and `f ∣ A f_y - B f_x`,
then `constantCoeff A = 0` (hence `1 ≤ yOrder A`). -/
lemma constantCoeff_A_eq_zero_of_invariant {A B f : MvPowerSeries (Fin 2) ℂ}
    (hB : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ B)
    (hf : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f))
    (hm : 1 ≤ yOrder f)
    (hinv : f ∣ (A * psDeriv 1 f - B * psDeriv 0 f)) :
    constantCoeff A = 0 := by
  set m := yOrder f
  have hrf : IsYRegular f m := isYRegular_yOrder hf
  have hrf1 : ∀ j < m, coeff (Finsupp.single (1 : Fin 2) j) f = 0 := fun j hj ↦ by
    rw [← coeff_sliceX_zero]; exact hrf.1 j hj
  have hrf2 : coeff (Finsupp.single (1 : Fin 2) m) f ≠ 0 := by
    rw [← coeff_sliceX_zero]; exact hrf.2
  rcases hinv with ⟨q, hq⟩
  have hc := congr_arg (coeff (Finsupp.single 1 (m - 1))) hq
  -- LHS: `coeff (single 1 (m - 1)) (A * psDeriv 1 f - B * psDeriv 0 f) = constantCoeff A * (m * f_{0,m})`.
  have hB0 : coeff (Finsupp.single 1 (m - 1)) (B * psDeriv 0 f) = 0 :=
    (X0_dvd_iff _).mp (dvd_mul_of_dvd_left hB _) (m - 1)
  have hfq0 : coeff (Finsupp.single 1 (m - 1)) (f * q) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx0 : x.1 0 = 0 := by
      have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hx; simp at this; omega
    have hx1 : x.1 1 < m := by
      have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) hx; simp at this; omega
    have hfmt : x.1 = Finsupp.single 1 (x.1 1) := by ext i; fin_cases i <;> simp [hx0]
    rw [hfmt, hrf1 (x.1 1) hx1, zero_mul]
  have hAf : coeff (Finsupp.single 1 (m - 1)) (A * psDeriv 1 f) =
      constantCoeff A * ((m : ℂ) * coeff (Finsupp.single 1 m) f) := by
    rw [coeff_mul, Finset.sum_eq_single (0, Finsupp.single 1 (m - 1))]
    · rw [coeff_zero_eq_constantCoeff, coeff_psDeriv]
      have hadd : Finsupp.single (1 : Fin 2) (m - 1) + Finsupp.single 1 1 = Finsupp.single 1 m := by
        ext i; fin_cases i <;> simp ; omega
      rw [hadd]
      have hcast : ((Finsupp.single (1 : Fin 2) (m - 1) 1 + 1 : ℕ) : ℂ) = (m : ℂ) := by
        simp only [Finsupp.single_eq_same]; exact_mod_cast (by omega : m - 1 + 1 = m)
      rw [hcast]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hx20 : x.2 0 = 0 := by
        have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hx; simp at this; omega
      have hx10 : x.1 0 = 0 := by
        have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hx; simp at this; omega
      have hx21_lt : x.2 1 < m - 1 := by
        by_contra hge
        have hx21_eq : x.2 1 = m - 1 := by
          have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) hx; simp at this; omega
        have hx11_eq : x.1 1 = 0 := by
          have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) hx; simp at this; omega
        exact hne (Prod.ext (by ext i; fin_cases i <;> simp [hx10, hx11_eq])
          (by ext i; fin_cases i <;> simp [hx20, hx21_eq]))
      rw [coeff_psDeriv]
      have hfmt : x.2 + Finsupp.single 1 1 = Finsupp.single 1 (x.2 1 + 1) := by
        ext i; fin_cases i <;> simp [hx20]
      rw [hfmt, hrf1 (x.2 1 + 1) (by omega), mul_zero, mul_zero]
    · intro hnot; exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]
  rw [map_sub, hAf, hB0, sub_zero, hfq0] at hc
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hc).resolve_right (mul_ne_zero hm_ne hrf2)

/-! ## 2. Base Case `m = 1` Corner Sharpening (`carnicer_tangency_m1_corner`) -/


/-- **Corner Sharpening at `m = 1`**: If `(A, B)` is non-dicritical with `X 0 ∣ B`, `¬ X 0 ∣ A`,
`X 1 ∣ A`, and `f` is an invariant curve with `¬ X 0 ∣ f`, `¬ X 1 ∣ f`, and `IsYRegular f 1`,
then `2 ≤ yOrder A`. -/
theorem carnicer_tangency_m1_corner {A B f : MvPowerSeries (Fin 2) ℂ}
    (hnd : IsNonDicriticalGerm A B)
    (hB_X0 : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ B)
    (hA_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ A))
    (hA_X1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A)
    (_hf_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f))
    (hf_ndX1 : ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ f))
    (hf_reg : IsYRegular f 1)
    (hinv : f ∣ (A * psDeriv 1 f - B * psDeriv 0 f)) :
    2 ≤ yOrder A := by
  have hA_cc : constantCoeff A = 0 := by
    rcases hA_X1 with ⟨q, hq⟩; rw [hq, map_mul, constantCoeff_X, zero_mul]
  have hk_ge1 : 1 ≤ yOrder A := yOrder_pos_of_constantCoeff_zero hA_ndX0 hA_cc
  by_contra hlt
  have hk1 : yOrder A = 1 := by omega
  set α : ℂ := coeff (Finsupp.single 1 1) A
  set β : ℂ := coeff (Finsupp.single 0 1) B
  have hα_ne : α ≠ 0 := by
    have hregA := isYRegular_yOrder hA_ndX0
    rw [hk1] at hregA
    have := hregA.2
    rwa [coeff_sliceX_zero] at this
  -- By Weierstrass preparation, `f = u * (X 1 - embedX0 φ)` with `φ(0) = 0` and `φ ≠ 0`.
  obtain ⟨u_unit, W, hW, hf_eq⟩ := weierstrass_preparation hf_reg
  let u : MvPowerSeries (Fin 2) ℂ := u_unit
  have hu : IsUnit u := u_unit.isUnit
  let φ : PowerSeries ℂ := -W.coeff 0
  have hφ0 : PowerSeries.constantCoeff φ = 0 := by simp [φ, hW.2.2 0 (by omega)]
  have hW_eq : W = Polynomial.X - Polynomial.C φ := by
    apply Polynomial.ext
    intro j
    rcases j with _ | _ | j
    · simp [φ]
    · simp only [Nat.zero_add, Polynomial.coeff_sub, Polynomial.coeff_X_one,
        Polynomial.coeff_C_succ, sub_zero]
      rw [← hW.2.1]; exact hW.1.leadingCoeff
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C_succ, sub_zero]
      rw [ite_eq_right (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hW.2.1]; omega)]
  have hf_eq' : f = u * (X 1 - embedX0 φ) := by
    rw [hf_eq, hW_eq, polyToMvPS_X_sub_C]
  have hφ_ne : φ ≠ 0 := by
    intro h0
    apply hf_ndX1
    have hem0 : embedX0 (0 : PowerSeries ℂ) = 0 := by ext e; simp [coeff_embedX0]
    exact ⟨u, by rw [hf_eq', h0, hem0, sub_zero, mul_comm]⟩
  -- Write `a = psOrder1D φ ≥ 1`, `d = coeff a φ ≠ 0`.
  set a := psOrder1D φ
  set d : ℂ := PowerSeries.coeff a φ
  have hd_ne : d ≠ 0 := coeff_psOrder1D_ne_zero hφ_ne
  have ha_pos : 1 ≤ a := by
    by_contra h0; have ha0 : a = 0 := by omega
    dsimp only [d] at hd_ne
    rw [ha0, PowerSeries.coeff_zero_eq_constantCoeff] at hd_ne
    exact hd_ne hφ0
  -- Invariance of `f = u * (X 1 - embedX0 φ)` implies `evalCurve A φ + evalCurve B φ * psDeriv1D φ = 0`.
  have hode : evalCurve A φ + evalCurve B φ * psDeriv1D φ = 0 := by
    rcases hinv with ⟨q, hq⟩
    have h1 := congr_arg (fun g ↦ evalCurve g φ) hq
    have hlin0 : evalCurve (X 1 - embedX0 φ) φ = 0 := by
      rw [evalCurve_sub _ _ hφ0, evalCurve_X1 _ hφ0, evalCurve_embedX0 _ _ hφ0, sub_self]
    have hpd1 : evalCurve (psDeriv 1 f) φ = evalCurve u φ := by
      rw [hf_eq', psDeriv_mul, psDeriv_sub, psDeriv_X_self, psDeriv1_embedX0, sub_zero, mul_one,
        evalCurve_add _ _ hφ0, evalCurve_mul _ _ hφ0, hlin0, mul_zero, zero_add]
    have hpd0 : evalCurve (psDeriv 0 f) φ = -evalCurve u φ * psDeriv1D φ := by
      rw [hf_eq', psDeriv_mul, psDeriv_sub, psDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        psDeriv0_embedX0, zero_sub, evalCurve_add _ _ hφ0, evalCurve_mul _ _ hφ0, hlin0,
        mul_zero, zero_add, evalCurve_mul _ _ hφ0, show evalCurve (-embedX0 (psDeriv1D φ)) φ =
          -psDeriv1D φ by
            have := evalCurve_sub 0 (embedX0 (psDeriv1D φ)) hφ0
            rw [zero_sub, ← map_zero C, evalCurve_C 0 hφ0, map_zero, zero_sub,
              evalCurve_embedX0 _ _ hφ0] at this; exact this]
      ring
    rw [evalCurve_sub _ _ hφ0, evalCurve_mul _ _ hφ0, evalCurve_mul _ _ hφ0,
      evalCurve_mul _ _ hφ0, show evalCurve f φ = 0 by
        rw [hf_eq', evalCurve_mul _ _ hφ0, hlin0, mul_zero],
      zero_mul, hpd1, hpd0] at h1
    have h2 : evalCurve u φ * (evalCurve A φ + evalCurve B φ * psDeriv1D φ) = 0 := by
      linear_combination h1
    have hu_ne : evalCurve u φ ≠ 0 := by
      intro h0
      have hcc := congr_arg (PowerSeries.coeff 0) h0
      rw [map_zero, coeff_evalCurve, Finsupp.single_zero,
        coeff_subst (hasSubst_curve hφ0), finsum_eq_single _ 0] at hcc
      · simp only [Finsupp.prod_zero_index, coeff_zero_eq_constantCoeff, map_one,
          smul_eq_mul, mul_one] at hcc
        exact ((MvPowerSeries.isUnit_iff_constantCoeff).mp hu).ne_zero hcc
      · intro e he
        have hzero : constantCoeff (e.prod fun i n ↦ (![X 0, embedX0 φ] i) ^ n) = 0 := by
          have hex : ∃ i : Fin 2, e i ≠ 0 := by
            by_contra hall; push Not at hall; exact he (Finsupp.ext hall)
          rcases hex with ⟨i, hi⟩
          rw [fin2_finsupp_prod e _ (fun _ ↦ pow_zero _), map_mul, map_pow, map_pow]
          fin_cases i
          · have hi0 : e 0 ≠ 0 := hi
            simp only [Matrix.cons_val_zero, constantCoeff_X, zero_pow hi0, zero_mul]
          · have hi1 : e 1 ≠ 0 := hi
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, constantCoeff_embedX0, hφ0,
              zero_pow hi1, mul_zero]
        rw [coeff_zero_eq_constantCoeff, hzero, smul_zero]
    exact (mul_eq_zero.mp h2).resolve_left hu_ne
  -- Compute coefficient of `x^a` in `evalCurve A φ + evalCurve B φ * psDeriv1D φ = 0`:
  -- yields `(α + a * β) * d = 0`, hence `α + a * β = 0`!
  have hφ_pow_lo : ∀ (m k : ℕ), k < m * a → PowerSeries.coeff k (φ ^ m) = 0 := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp2 : p.2 < a
      · rw [coeff_eq_zero_of_lt_psOrder1D hp2, mul_zero]
      · rw [ih p.1 (by nlinarith), zero_mul]
  have hA_eval_a : PowerSeries.coeff a (evalCurve A φ) = α * d := by
    rw [coeff_evalCurve, coeff_subst (hasSubst_curve hφ0)]
    rw [finsum_eq_single _ (Finsupp.single 1 1)]
    · rw [fin2_finsupp_prod _ _ (fun _ ↦ pow_zero _)]
      simp only [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Finsupp.single_eq_same,
        pow_zero, pow_one, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero, coeff_embedX0,
        ↓reduceIte, smul_eq_mul, α, d]
    · intro e he
      by_cases he1 : e 1 = 0
      · -- Since `X 1 ∣ A`, `coeff e A = 0`!
        rcases hA_X1 with ⟨q, hq⟩
        have h0 : coeff e A = 0 := by
          rw [hq, mul_comm, coeff_mul_X_eq]
          have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ e) := by
            intro h; have := h 1; simp [he1] at this
          rw [ite_eq_right hnot]
        rw [h0, zero_smul]
      · rw [fin2_finsupp_prod e _ (fun _ ↦ pow_zero _)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← embedX0_pow, coeff_X0_pow_mul']
        split_ifs with hle
        · have hsub : Finsupp.single (0 : Fin 2) a - Finsupp.single 0 (e 0) =
              Finsupp.single 0 (a - e 0) := by ext i; fin_cases i <;> simp
          rw [hsub, coeff_embedX0]
          simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
            Finsupp.single_eq_same]
          have hlt' : a - e 0 < e 1 * a := by
            by_cases he1_eq : e 1 = 1
            · have he0_pos : 1 ≤ e 0 := by
                by_contra h0; apply he; ext i; fin_cases i <;> simp <;> omega
              rw [he1_eq, one_mul]; omega
            · have he1_ge2 : 2 ≤ e 1 := by omega
              have h2a : 2 * a ≤ e 1 * a := Nat.mul_le_mul_right a he1_ge2
              omega
          rw [hφ_pow_lo (e 1) (a - e 0) hlt', smul_zero]
        · rw [smul_zero]
  have hB_eval_0 : PowerSeries.coeff 0 (evalCurve B φ) = 0 := by
    rw [coeff_evalCurve, Finsupp.single_zero, coeff_zero_eq_constantCoeff]
    apply constantCoeff_subst_zero
    · intro j; fin_cases j <;> simp [constantCoeff_X, constantCoeff_embedX0, hφ0]
    · rcases hB_X0 with ⟨q, hq⟩; rw [hq, map_mul, constantCoeff_X, zero_mul]
  have hB_eval_1 : PowerSeries.coeff 1 (evalCurve B φ) = β := by
    rw [coeff_evalCurve, coeff_subst (hasSubst_curve hφ0)]
    rw [finsum_eq_single _ (Finsupp.single 0 1)]
    · rw [fin2_finsupp_prod _ _ (fun _ ↦ pow_zero _)]
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pow_one, pow_zero, mul_one, Matrix.cons_val_zero, coeff_X_eq, ↓reduceIte, smul_eq_mul,
        mul_one, β]
    · intro e he
      by_cases he0 : e 0 = 0
      · rcases hB_X0 with ⟨q, hq⟩
        have h0 : coeff e B = 0 := by
          rw [hq, mul_comm, coeff_mul_X_eq]
          have hnot : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ e) := by
            intro h; have := h 0; simp [he0] at this
          rw [ite_eq_right hnot]
        rw [h0, zero_smul]
      · rw [fin2_finsupp_prod e _ (fun _ ↦ pow_zero _)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← embedX0_pow, coeff_X0_pow_mul']
        split_ifs with hle
        · have he0_eq : e 0 = 1 := by simp at hle; omega
          have he1_pos : 1 ≤ e 1 := by
            by_contra h0; apply he; ext i; fin_cases i <;> simp <;> omega
          have hsub : Finsupp.single (0 : Fin 2) 1 - Finsupp.single 0 (e 0) = 0 := by
            ext i; fin_cases i <;> simp [he0_eq]
          rw [hsub, coeff_embedX0]
          simp only [Finsupp.coe_zero, Pi.zero_apply, ↓reduceIte]
          rw [hφ_pow_lo (e 1) 0 (by nlinarith), smul_zero]
        · rw [smul_zero]
  have hBφ'_a : PowerSeries.coeff a (evalCurve B φ * psDeriv1D φ) = (a : ℂ) * β * d := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, a - 1)]
    · rw [hB_eval_1, coeff_psDeriv1D, show a - 1 + 1 = a by omega]; ring
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, hB_eval_0, zero_mul]
      · have hp2_lt : p.2 + 1 < a := by
          by_contra hge
          have hp2_eq : p.2 = a - 1 := by omega
          have hp1_eq : p.1 = 1 := by omega
          exact hne (Prod.ext hp1_eq hp2_eq)
        rw [coeff_psDeriv1D, coeff_eq_zero_of_lt_psOrder1D hp2_lt, mul_zero, mul_zero]
    · intro hnot; exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  have hrel_αβ : α + (a : ℂ) * β = 0 := by
    have hc := congr_arg (PowerSeries.coeff a) hode
    rw [map_add, map_zero, hA_eval_a, hBφ'_a] at hc
    have hmul : (α + (a : ℂ) * β) * d = 0 := by linear_combination hc
    exact (mul_eq_zero.mp hmul).resolve_right hd_ne
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0, mul_zero, add_zero] at hrel_αβ; exact hα_ne hrel_αβ
  -- Iterate `blowXC 0` `j` times (`0 ≤ j ≤ a - 1`):
  -- `(A_j, B_j)` stays non-dicritical with `X 0 ∣ B_j`, `X 1 ∣ A_j`,
  -- `coeff (single 1 1) A_j = α + j * β`, `coeff (single 0 1) B_j = β`.
  have hiter : ∀ j : ℕ, ∃ A' B' : MvPowerSeries (Fin 2) ℂ,
      IsNonDicriticalGerm A' B' ∧
      (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ B' ∧
      (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A' ∧
      coeff (Finsupp.single 1 1) A' = α + (j : ℂ) * β ∧
      coeff (Finsupp.single 0 1) B' = β := by
    intro j
    induction j with
    | zero => exact ⟨A, B, hnd, hB_X0, hA_X1, by simp [α], rfl⟩
    | succ j ih =>
      rcases ih with ⟨Aj, Bj, hndj, hBj_X0, hAj_X1, hAj_α, hBj_β⟩
      have hAj_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < 1 → coeff e Aj = 0 := by
        intro e he
        have he0 : e = 0 := by ext i; fin_cases i <;> unfold totalDeg at he <;> simp <;> omega
        subst he0; rw [coeff_zero_eq_constantCoeff]
        rcases hAj_X1 with ⟨q, hq⟩; rw [hq, map_mul, constantCoeff_X, zero_mul]
      have hBj_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < 1 → coeff e Bj = 0 := by
        intro e he
        have he0 : e = 0 := by ext i; fin_cases i <;> unfold totalDeg at he <;> simp <;> omega
        subst he0; rw [coeff_zero_eq_constantCoeff]
        rcases hBj_X0 with ⟨q, hq⟩; rw [hq, map_mul, constantCoeff_X, zero_mul]
      obtain ⟨A₁, hA₁, _⟩ := blowXC_factor 0 hAj_lo
      obtain ⟨B₁, hB₁, hB₁_cc⟩ := blowXC_factor 0 hBj_lo
      have hnd' : IsNonDicriticalGerm (A₁ + (C (0 : ℂ) + X 1) * B₁) (X 0 * B₁) :=
        isNonDicriticalGerm_blowXC 0 hndj hA₁ hB₁
      rw [map_zero, zero_add] at hnd'
      have hA₁_X1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ A₁ := by
        rcases hAj_X1 with ⟨q, hq⟩
        have h1 : X 0 * A₁ = X 0 * (X 1 * subst (blowXC 0) q) := by
          rw [← pow_one (X 0), ← hA₁, hq, subst_blowXC_mul, subst_blowXC_X1, map_zero, zero_add]
          ring
        have hX0_ne : (X 0 : MvPowerSeries (Fin 2) ℂ) ≠ 0 := fun h0 ↦ by
          have hc0 := congr_arg (coeff (Finsupp.single (0 : Fin 2) 1)) h0
          simp only [coeff_X, map_zero] at hc0
          exact one_ne_zero hc0
        exact ⟨subst (blowXC 0) q, mul_left_cancel₀ hX0_ne h1⟩
      have hB₁_val : constantCoeff B₁ = β := by
        rw [hB₁_cc]
        unfold homogPart
        rw [map_sum, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.sub_self, Finsupp.single_zero, zero_add, add_zero,
          MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one, mul_one, mul_zero,
          zero_add]
        exact hBj_β
      have hA₁_c11 : coeff (Finsupp.single 1 1) A₁ = α + (j : ℂ) * β := by
        -- Compare `coeff (single 0 1 + single 1 1)` of `subst (blowXC 0) Aj = X 0 * A₁`.
        have hc := congr_arg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hA₁
        rw [coeff_X0_pow_mul'] at hc
        have hle : 1 ≤ ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ)) 0 := by simp
        rw [ite_eq_left hle] at hc
        have hsub : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 - Finsupp.single 0 1 =
            Finsupp.single 1 1 := by ext i; fin_cases i <;> simp
        rw [hsub] at hc
        rw [← hc, coeff_subst (hasSubst_blowXC 0), finsum_eq_single _ (Finsupp.single 1 1)]
        · rw [fin2_finsupp_prod _ _ (fun _ ↦ pow_zero _)]
          simp only [blowXC, map_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Finsupp.single_eq_same,
            pow_zero, one_mul, smul_eq_mul, hAj_α]
          have h11 : coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
              (X 0 ^ 1 * X 1 ^ 1 : MvPowerSeries (Fin 2) ℂ) = 1 := by
            rw [coeff_X0_pow_mul_X1_pow]
            simp
          rw [pow_one, pow_one] at h11
          rw [pow_one, h11, mul_one]
        · intro d hd
          rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
          simp only [blowXC, map_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_pow, ← mul_assoc, ← pow_add, coeff_X0_pow_mul_X1_pow]
          have hne : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠
              Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (d 1) := by
            intro hEq; apply hd
            have h0 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hEq
            have h1 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) hEq
            simp at h0 h1
            ext i; fin_cases i <;> simp <;> omega
          rw [ite_eq_right hne, smul_zero]
      refine ⟨A₁ + X 1 * B₁, X 0 * B₁, hnd', dvd_mul_right _ _,
        dvd_add hA₁_X1 (dvd_mul_right _ _), ?_, ?_⟩
      · rw [map_add, hA₁_c11, mul_comm (X 1) B₁, coeff_mul_X_eq]
        simp only [le_refl, ↓reduceIte, tsub_self, coeff_zero_eq_constantCoeff, hB₁_val]
        push_cast; ring
      · rw [mul_comm (X 0) B₁, coeff_mul_X_eq]
        simp only [le_refl, ↓reduceIte, tsub_self, coeff_zero_eq_constantCoeff, hB₁_val]
  -- At `j = a - 1`, `tangentCone A' B' 1 = 0` while `homogPart 1 B' ≠ 0`, contradiction!
  obtain ⟨A', B', hnd', hB'_X0, hA'_X1, hA'_c, hB'_c⟩ := hiter (a - 1)
  have hA'_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < 1 → coeff e A' = 0 := by
    intro e he
    have he0 : e = 0 := by ext i; fin_cases i <;> unfold totalDeg at he <;> simp <;> omega
    subst he0; rw [coeff_zero_eq_constantCoeff]
    rcases hA'_X1 with ⟨q, hq⟩; rw [hq, map_mul, constantCoeff_X, zero_mul]
  have hB'_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < 1 → coeff e B' = 0 := by
    intro e he
    have he0 : e = 0 := by ext i; fin_cases i <;> unfold totalDeg at he <;> simp <;> omega
    subst he0; rw [coeff_zero_eq_constantCoeff]
    rcases hB'_X0 with ⟨q, hq⟩; rw [hq, map_mul, constantCoeff_X, zero_mul]
  have hB'_hom_ne : homogPart 1 B' ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : MvPolynomial (Fin 2) ℂ ↦ P.coeff (Finsupp.single 0 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_homogPart, ite_eq_left (by simp [totalDeg]), hB'_c] at hc
    exact hβ_ne hc
  have htc0 : tangentCone A' B' 1 = 0 := by
    have hA'_c10 : coeff (Finsupp.single 0 1) A' = 0 := by
      rcases hA'_X1 with ⟨q, hq⟩; rw [hq, mul_comm, coeff_mul_X_eq]
      have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 1) := by
        intro h; have := h 1; simp at this
      rw [ite_eq_right hnot]
    have hB'_c01 : coeff (Finsupp.single 1 1) B' = 0 := by
      rcases hB'_X0 with ⟨q, hq⟩; rw [hq, mul_comm, coeff_mul_X_eq]
      have hnot : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single 1 1) := by
        intro h; have := h 0; simp at this
      rw [ite_eq_right hnot]
    have hA'_hom : homogPart 1 A' = MvPolynomial.C (-β) * MvPolynomial.X 1 := by
      ext e; rw [coeff_homogPart, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases he : totalDeg e = 1
      · rw [ite_eq_left he]
        have hcases : e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
          unfold totalDeg at he
          have : e 0 = 1 ∧ e 1 = 0 ∨ e 0 = 0 ∧ e 1 = 1 := by omega
          rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · left; ext i; fin_cases i <;> simp [h0, h1]
          · right; ext i; fin_cases i <;> simp [h0, h1]
        rcases hcases with rfl | rfl
        · have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
            intro h; have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simp at this
          rw [hA'_c10, ite_eq_right hne, mul_zero]
        · rw [ite_eq_left rfl, mul_one, hA'_c]
          have hcast : ((a - 1 : ℕ) : ℂ) + 1 = (a : ℂ) := by exact_mod_cast (by omega : a - 1 + 1 = a)
          linear_combination hrel_αβ + β * hcast
      · rw [ite_eq_right he]
        have hne : Finsupp.single (1 : Fin 2) 1 ≠ e := by
          intro h; apply he; rw [← h]; simp [totalDeg]
        rw [ite_eq_right hne, mul_zero]
    have hB'_hom : homogPart 1 B' = MvPolynomial.C β * MvPolynomial.X 0 := by
      ext e; rw [coeff_homogPart, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases he : totalDeg e = 1
      · rw [ite_eq_left he]
        have hcases : e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
          unfold totalDeg at he
          have : e 0 = 1 ∧ e 1 = 0 ∨ e 0 = 0 ∧ e 1 = 1 := by omega
          rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · left; ext i; fin_cases i <;> simp [h0, h1]
          · right; ext i; fin_cases i <;> simp [h0, h1]
        rcases hcases with rfl | rfl
        · rw [ite_eq_left rfl, mul_one, hB'_c]
        · have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
            intro h; have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simp at this
          rw [hB'_c01, ite_eq_right hne, mul_zero]
      · rw [ite_eq_right he]
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ e := by
          intro h; apply he; rw [← h]; simp [totalDeg]
        rw [ite_eq_right hne, mul_zero]
    unfold tangentCone
    rw [hA'_hom, hB'_hom, map_neg]
    ring
  exact tangentCone_ne_zero_of_isNonDicriticalGerm hnd' hA'_lo hB'_lo (Or.inr hB'_hom_ne) htc0


/-! ## 3. Strict Transform Invariance, Squarefreeness, and `yOrder = rootMultiplicity` -/

/-- If `¬ (X 0 ∣ f)` and `f ∣ X 0 ^ k * g`, then `f ∣ g`. -/
lemma dvd_of_dvd_X0_pow_mul {f g : MvPowerSeries (Fin 2) ℂ} {k : ℕ}
    (hf : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f))
    (hdvd : f ∣ X 0 ^ k * g) : f ∣ g := by
  rcases hdvd with ⟨q, hq⟩
  have hX0q : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ k ∣ q :=
    X0_pow_dvd_mul_of_not_dvd hf ⟨g, hq.symm⟩
  rcases hX0q with ⟨q', hq'⟩
  refine ⟨q', X0_pow_mul_cancel (k := k) ?_⟩
  rw [hq, hq']; ring

/-- **Strict Transform Invariance under `blowXC c`**:
If `f` is invariant under `(A, B)` (`f ∣ A ∂_y f - B ∂_x f`), `subst (blowXC c) A = X 0 ^ ν * A₁`,
`subst (blowXC c) B = X 0 ^ ν * B₁`, `subst (blowXC c) f = X 0 ^ r * f₁`, and `¬ (X 0 ∣ f₁)`, then
`f₁` is invariant under the strict-transform foliation `(A₁ + (C c + X 1) * B₁, X 0 * B₁)`. -/
theorem blowXC_strictTransform_invariance (c : ℂ) {A B f A₁ B₁ f₁ : MvPowerSeries (Fin 2) ℂ}
    {ν r : ℕ}
    (hA₁ : subst (blowXC c) A = X 0 ^ ν * A₁)
    (hB₁ : subst (blowXC c) B = X 0 ^ ν * B₁)
    (hf₁ : subst (blowXC c) f = X 0 ^ r * f₁)
    (hf₁_notX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f₁))
    (hinv : f ∣ (A * psDeriv 1 f - B * psDeriv 0 f)) :
    f₁ ∣ ((A₁ + (C c + X 1) * B₁) * psDeriv 1 f₁ - (X 0 * B₁) * psDeriv 0 f₁) := by
  rcases hinv with ⟨Q, hQ⟩
  have hsub := congr_arg (fun h ↦ X 0 * subst (blowXC c) h) hQ
  simp only [← substAlgHom_apply (hasSubst_blowXC c)] at hsub
  simp only [map_sub, map_mul, substAlgHom_apply] at hsub
  rw [hA₁, hB₁, hf₁] at hsub
  have hd1_f : psDeriv 1 (X 0 ^ r * f₁) = X 0 ^ r * psDeriv 1 f₁ := by
    rw [psDeriv_mul, psDeriv_pow, psDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp
  have hd0_f : X 0 * psDeriv 0 (X 0 ^ r * f₁) =
      C (r : ℂ) * X 0 ^ r * f₁ + X 0 ^ r * (X 0 * psDeriv 0 f₁) := by
    rw [psDeriv_mul, psDeriv_pow, psDeriv_X_self, mul_one]
    cases r with
    | zero => simp
    | succ r' =>
      rw [Nat.add_sub_cancel]
      have hp : (X 0 : MvPowerSeries (Fin 2) ℂ) * X 0 ^ r' = X 0 ^ (r' + 1) := (pow_succ' _ _).symm
      linear_combination C ((r' + 1 : ℕ) : ℂ) * f₁ * hp
  have hd1 : X 0 * subst (blowXC c) (psDeriv 1 f) = X 0 ^ r * psDeriv 1 f₁ := by
    have h := psDeriv1_subst_blowXC c f
    rw [hf₁, hd1_f] at h
    exact h.symm
  have hd0 : X 0 * subst (blowXC c) (psDeriv 0 f) =
      X 0 * psDeriv 0 (X 0 ^ r * f₁) - (C c + X 1) * (X 0 ^ r * psDeriv 1 f₁) := by
    have h := psDeriv0_subst_blowXC c f
    rw [hf₁] at h
    linear_combination -X 0 * h - (C c + X 1) * hd1
  have hmul_sub : X 0 ^ (ν + r) *
      ((A₁ + (C c + X 1) * B₁) * psDeriv 1 f₁ - (X 0 * B₁) * psDeriv 0 f₁) =
      f₁ * (X 0 * X 0 ^ r * subst (blowXC c) Q + X 0 ^ (ν + r) * (C (r : ℂ) * B₁)) := by
    have hA_term : X 0 * (X 0 ^ ν * A₁ * subst (blowXC c) (psDeriv 1 f)) =
        X 0 ^ (ν + r) * (A₁ * psDeriv 1 f₁) := by
      calc X 0 * (X 0 ^ ν * A₁ * subst (blowXC c) (psDeriv 1 f))
          = X 0 ^ ν * A₁ * (X 0 * subst (blowXC c) (psDeriv 1 f)) := by ring
        _ = X 0 ^ ν * A₁ * (X 0 ^ r * psDeriv 1 f₁) := by rw [hd1]
        _ = X 0 ^ (ν + r) * (A₁ * psDeriv 1 f₁) := by rw [pow_add]; ring
    have hB_term : X 0 * (X 0 ^ ν * B₁ * subst (blowXC c) (psDeriv 0 f)) =
        X 0 ^ (ν + r) * (C (r : ℂ) * B₁ * f₁ + (X 0 * B₁) * psDeriv 0 f₁ -
          (C c + X 1) * B₁ * psDeriv 1 f₁) := by
      calc X 0 * (X 0 ^ ν * B₁ * subst (blowXC c) (psDeriv 0 f))
          = X 0 ^ ν * B₁ * (X 0 * subst (blowXC c) (psDeriv 0 f)) := by ring
        _ = X 0 ^ ν * B₁ * (X 0 * psDeriv 0 (X 0 ^ r * f₁) -
              (C c + X 1) * (X 0 ^ r * psDeriv 1 f₁)) := by rw [hd0]
        _ = X 0 ^ ν * B₁ * (C (r : ℂ) * X 0 ^ r * f₁ + X 0 ^ r * (X 0 * psDeriv 0 f₁) -
              (C c + X 1) * (X 0 ^ r * psDeriv 1 f₁)) := by rw [hd0_f]
        _ = X 0 ^ (ν + r) * (C (r : ℂ) * B₁ * f₁ + (X 0 * B₁) * psDeriv 0 f₁ -
              (C c + X 1) * B₁ * psDeriv 1 f₁) := by rw [pow_add]; ring
    have hsub' : X 0 * (X 0 ^ ν * A₁ * subst (blowXC c) (psDeriv 1 f)) -
        X 0 * (X 0 ^ ν * B₁ * subst (blowXC c) (psDeriv 0 f)) =
        X 0 * (X 0 ^ r * f₁ * subst (blowXC c) Q) := by
      linear_combination hsub
    rw [hA_term, hB_term] at hsub'
    linear_combination hsub'
  exact dvd_of_dvd_X0_pow_mul hf₁_notX0 ⟨_, hmul_sub⟩

/-- Helper: `coeff (Finsupp.single 1 k) ((C c + X 1)^m)` equals `(Polynomial.C c + Polynomial.X)^m`
at coefficient `k`. -/
lemma coeff_C_add_X1_pow_eq_poly (c : ℂ) (m k : ℕ) :
    coeff (Finsupp.single 1 k) ((C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ m) =
      ((Polynomial.C c + Polynomial.X) ^ m).coeff k := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one, Polynomial.coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · have hne : Finsupp.single (1 : Fin 2) k ≠ 0 := by
        intro h; exact hk (by simpa using congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) h)
      simp [hk, hne]
  | succ m ih =>
    rw [pow_succ, pow_succ, mul_add, mul_add, map_add, Polynomial.coeff_add,
      coeff_mul_C, Polynomial.coeff_mul_C, ih k, coeff_mul_X_eq]
    congr 1
    cases k with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero]
      have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 1 0) := by
        intro h; have := h 1; simp at this
      simp
    | succ k =>
      rw [Polynomial.coeff_mul_X]
      have hle : Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 1 (k + 1) := by
        intro i; fin_cases i <;> simp
      have hsub : Finsupp.single (1 : Fin 2) (k + 1) - Finsupp.single 1 1 = Finsupp.single 1 k := by
        ext i; fin_cases i <;> simp
      rw [ite_eq_left hle, hsub, ih k]

/-- For any `g ∈ ℂ[[x, y]]` and `n : ℕ`, the `x^n` slice of `subst (blowXC c) g` in `y₁` is the
univariate polynomial `(eval₂ C ![1, X] (homogPart n g)).comp (C c + X)`. -/
lemma coeff_subst_blowXC_eq_poly_comp (c : ℂ) (g : MvPowerSeries (Fin 2) ℂ) (n k : ℕ) :
    coeff (Finsupp.single 0 n + Finsupp.single 1 k) (subst (blowXC c) g) =
      ((MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart n g)).comp
        (Polynomial.C c + Polynomial.X)).coeff k := by
  have hprod : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun s m ↦ (blowXC c s) ^ m) =
        X 0 ^ (d 0 + d 1) * (C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ (d 1) := by
    intro d
    rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
    simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [pow_add]; ring
  rw [coeff_subst (hasSubst_blowXC c)]
  let S : Finset (Fin 2 →₀ ℕ) :=
    (Finset.range (n + 1)).image (fun i ↦ Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (n - i))
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    intro d hd
    rw [Function.mem_support] at hd
    rw [hprod d, coeff_X0_pow_mul_C_add_X1_pow] at hd
    have hdeg : d 0 + d 1 = n := by
      by_contra hne
      have hne' : ((Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k : Fin 2 →₀ ℕ)) 0 ≠ d 0 + d 1 := by
        simp; omega
      simp at hd
      exact hne hd.1.symm
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨d 0, Finset.mem_range.mpr (by omega), ?_⟩
    ext i; fin_cases i <;> simp ; omega)]
  rw [Finset.sum_image (by
    intro i _ j _ hEq
    have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
    simpa using this)]
  have hpoly : MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart n g) =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (n - i)) g) *
          Polynomial.X ^ (n - i) := by
    unfold homogPart
    rw [MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hpoly, Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := by rw [Finset.mem_range] at hi; omega
  set d : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (n - i)
  have hd0 : d 0 = i := by simp [d]
  have hd1 : d 1 = n - i := by simp [d]
  rw [hprod d, coeff_X0_pow_mul_C_add_X1_pow]
  have hsum : ((Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k : Fin 2 →₀ ℕ)) 0 = d 0 + d 1 := by
    simp [hd0, hd1]; omega
  have he1 : ((Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k : Fin 2 →₀ ℕ)) 1 = k := by simp
  rw [ite_eq_left hsum, he1, hd1, coeff_C_add_X1_pow_eq_poly, smul_eq_mul,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul]

/-- Injectivity of the shifted blow-up substitution `subst (blowXC c)` on `ℂ[[x, y]]`. -/
theorem subst_blowXC_injective (c : ℂ) : Function.Injective (subst (blowXC c) : MvPowerSeries (Fin 2) ℂ → MvPowerSeries (Fin 2) ℂ) := by
  intro f g hEq
  have hsub0 : subst (blowXC c) (f - g) = 0 := by
    rw [← substAlgHom_apply (hasSubst_blowXC c), map_sub, substAlgHom_apply, substAlgHom_apply,
      hEq, sub_self]
  suffices h : f - g = 0 from sub_eq_zero.mp h
  ext e
  rw [map_zero]
  set n := totalDeg e
  let P : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart n (f - g))
  have hPcomp0 : P.comp (Polynomial.C c + Polynomial.X) = 0 := by
    ext k
    rw [Polynomial.coeff_zero, ← coeff_subst_blowXC_eq_poly_comp c (f - g) n k, hsub0, map_zero]
  have hP0 : P = 0 := by
    have h1 := congr_arg (fun Q : Polynomial ℂ ↦ Q.comp (Polynomial.X - Polynomial.C c)) hPcomp0
    rw [Polynomial.zero_comp, Polynomial.comp_assoc] at h1
    have hid : (Polynomial.C c + Polynomial.X).comp (Polynomial.X - Polynomial.C c) = Polynomial.X := by
      simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
    rwa [hid, Polynomial.comp_X] at h1
  have hcP : P.coeff (e 1) = coeff e (f - g) := by
    have hpoly : P = ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (n - i)) (f - g)) *
          Polynomial.X ^ (n - i) := by
      dsimp only [P]; unfold homogPart
      rw [MvPolynomial.eval₂_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hpoly, Polynomial.finsetSum_coeff]
    have he0_le : e 0 ≤ n := by unfold n totalDeg; omega
    rw [Finset.sum_eq_single (e 0)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hsub : n - e 0 = e 1 := by unfold n totalDeg; omega
      have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (n - e 0) = e := by
        ext i; fin_cases i <;> simp ; omega
      rw [hfmt, hsub]; simp
    · intro i hi hne
      have hi_le : i ≤ n := by rw [Finset.mem_range] at hi; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne' : e 1 ≠ n - i := by intro hEq'; apply hne; unfold n totalDeg at *; omega
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [← hcP, hP0, Polynomial.coeff_zero]

/-- **Squarefreeness Preservation under `blowXC c`**:
If `f ∈ ℂ[[x, y]]` is squarefree, `subst (blowXC c) f = X 0 ^ r * f₁`, and `¬ (X 0 ∣ f₁)`,
then `f₁` is squarefree. -/
theorem squarefree_strictTransform_blowXC (c : ℂ) {f f₁ : MvPowerSeries (Fin 2) ℂ} {r : ℕ}
    (hsq : Squarefree f)
    (hf₁ : subst (blowXC c) f = X 0 ^ r * f₁)
    (hf₁_notX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ f₁)) :
    Squarefree f₁ := by
  intro g hg
  by_contra hnu
  have hgcc : constantCoeff g = 0 := by
    by_contra h0
    exact hnu ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr h0))
  have hg_notX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g) := fun hX0 ↦
    hf₁_notX0 (dvd_trans hX0 (dvd_trans (dvd_mul_left g g) hg))
  set d := yOrder g
  have hd_pos : 1 ≤ d := yOrder_pos_of_constantCoeff_zero hg_notX0 hgcc
  have hreg_g : IsYRegular g d := isYRegular_yOrder hg_notX0
  obtain ⟨u_unit, W, hW, hguW⟩ := weierstrass_preparation hreg_g
  let u : MvPowerSeries (Fin 2) ℂ := u_unit
  have hu : IsUnit u := u_unit.isUnit
  -- Blow down the Weierstrass polynomial `W(x, y₁)` to `H(x, y) = ∑_{j ≤ d} x^{d-j} a_j(x) (y - c x)^j`.
  let H : MvPowerSeries (Fin 2) ℂ :=
    ∑ j ∈ Finset.range (d + 1),
      X 0 ^ (d - j) * embedX0 (W.coeff j) * (X 1 - C c * X 0) ^ j
  have hH_sub : subst (blowXC c) H = X 0 ^ d * polyToMvPS W := by
    dsimp only [H]
    rw [← substAlgHom_apply (hasSubst_blowXC c), map_sum]
    have hW_sum : polyToMvPS W =
        ∑ j ∈ Finset.range (d + 1), embedX0 (W.coeff j) * X 1 ^ j := by
      have hW_eq : W = ∑ j ∈ Finset.range (d + 1), Polynomial.C (W.coeff j) * Polynomial.X ^ j := by
        exact Polynomial.as_sum_range_C_mul_X_pow' (n := d + 1) W (by rw [hW.2.1]; omega)
      conv_lhs => rw [hW_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, polyToMvPS_C, polyToMvPS_X_pow]
    rw [hW_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d := by rw [Finset.mem_range] at hj; omega
    have hem_sub : substAlgHom (hasSubst_blowXC c) (embedX0 (W.coeff j)) = embedX0 (W.coeff j) := by
      rw [substAlgHom_apply]
      ext e
      rw [coeff_subst (hasSubst_blowXC c), coeff_embedX0]
      by_cases he1 : e 1 = 0
      · rw [ite_eq_left he1, finsum_eq_single _ (Finsupp.single 0 (e 0))]
        · rw [coeff_embedX0]
          simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
            Finsupp.single_eq_same, smul_eq_mul]
          rw [fin2_finsupp_prod _ _ (fun _ ↦ pow_zero _)]
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            pow_zero, mul_one, blowXC, Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
          have hfmt : Finsupp.single (0 : Fin 2) (e 0) = e := by ext i; fin_cases i <;> simp [he1]
          rw [hfmt]; simp
        · intro a ha
          by_cases ha1 : a 1 = 0
          · have ha0 : a 0 ≠ e 0 := fun h0 ↦ ha (by ext i; fin_cases i <;> simp [h0, ha1])
            rw [fin2_finsupp_prod a _ (fun _ ↦ pow_zero _), ha1, pow_zero, mul_one]
            simp only [blowXC, Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
            have hne' : e ≠ Finsupp.single (0 : Fin 2) (a 0) := fun h ↦
              ha0 (by have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simpa using this.symm)
            rw [ite_eq_right hne', smul_zero]
          · rw [coeff_embedX0, ite_eq_right ha1, zero_smul]
      · rw [ite_eq_right he1]
        refine finsum_eq_zero_of_forall_eq_zero fun a ↦ ?_
        by_cases ha1 : a 1 = 0
        · rw [fin2_finsupp_prod a _ (fun _ ↦ pow_zero _), ha1, pow_zero, mul_one]
          simp only [blowXC, Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
          have hne' : e ≠ Finsupp.single (0 : Fin 2) (a 0) := fun h ↦ he1 (by rw [h]; simp)
          rw [ite_eq_right hne', smul_zero]
        · rw [coeff_embedX0, ite_eq_right ha1, zero_smul]
    simp only [map_mul, map_pow, map_sub, substAlgHom_X, hem_sub,
      show C c = algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c from rfl, AlgHom.commutes]
    simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff : X 0 * (C c + X 1) - (algebraMap ℂ (MvPowerSeries (Fin 2) ℂ)) c * X 0 = X 0 * X 1 := by
      change X 0 * (C c + X 1) - C c * X 0 = X 0 * X 1; ring
    rw [hdiff, mul_pow]
    have hpow : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ (d - j) * X 0 ^ j = X 0 ^ d := by rw [← pow_add, Nat.sub_add_cancel hj_le]
    linear_combination embedX0 (W.coeff j) * X 1 ^ j * hpow
  have hH_reg : IsYRegular H d := by
    -- Along `x = 0`, only the `j = d` term survives, and `W.coeff d = 1`, giving `X 1 ^ d`!
    have hH_slice : ∀ k : ℕ, coeff (Finsupp.single 1 k) H = if k = d then 1 else 0 := by
      intro k
      dsimp only [H]
      rw [map_sum, Finset.sum_eq_single d]
      · rw [Nat.sub_self, pow_zero, one_mul]
        have hWd : W.coeff d = 1 := by rw [← hW.2.1]; exact hW.1.leadingCoeff
        have hem1 : embedX0 (1 : PowerSeries ℂ) = 1 := by
          ext e; rw [coeff_embedX0, coeff_one]
          by_cases he : e = 0
          · subst he; simp
          · rw [ite_eq_right he]
            by_cases he1 : e 1 = 0
            · rw [ite_eq_left he1]
              have he0 : e 0 ≠ 0 := fun h0 ↦ he (by ext i; fin_cases i <;> simp [h0, he1])
              simp [PowerSeries.coeff_one, he0]
            · rw [ite_eq_right he1]
        rw [hWd, hem1, one_mul]
        -- `coeff (single 1 k) ((X 1 - C c * X 0) ^ d) = if k = d then 1 else 0`
        have hsub0 : ∀ m k', coeff (Finsupp.single 1 k') ((X 1 - C c * X 0 : MvPowerSeries (Fin 2) ℂ) ^ m) =
            if k' = m then 1 else 0 := by
          intro m
          induction m with
          | zero =>
            intro k'; rw [pow_zero, coeff_one]
            by_cases hk' : k' = 0
            · subst hk'; simp
            · have hne : Finsupp.single (1 : Fin 2) k' ≠ 0 := by
                intro h; exact hk' (by simpa using congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) h)
              simp [hk', hne]
          | succ m ih =>
            intro k'
            rw [pow_succ, mul_sub, map_sub, coeff_mul_X_eq]
            have hX0_zero : coeff (Finsupp.single 1 k')
                ((X 1 - C c * X 0 : MvPowerSeries (Fin 2) ℂ) ^ m * (C c * X 0)) = 0 := by
              rw [show (X 1 - C c * X 0 : MvPowerSeries (Fin 2) ℂ) ^ m * (C c * X 0) =
                  ((X 1 - C c * X 0) ^ m * C c) * X 0 by ring, coeff_mul_X_eq]
              have hnot : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single 1 k') := by
                intro h; have := h 0; simp at this
              rw [ite_eq_right hnot]
            rw [hX0_zero, sub_zero]
            by_cases hk' : k' = 0
            · subst hk'
              have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 1 0) := by
                intro h; have := h 1; simp at this
              simp
            · have hle : Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 1 k' := by
                intro i; fin_cases i <;> simp ; omega
              have hsub : Finsupp.single (1 : Fin 2) k' - Finsupp.single 1 1 = Finsupp.single 1 (k' - 1) := by
                ext i; fin_cases i <;> simp
              rw [ite_eq_left hle, hsub, ih (k' - 1)]
              by_cases hEq : k' - 1 = m <;> simp [hEq, show k' = m + 1 ↔ k' - 1 = m by omega]
        exact hsub0 d k
      · intro j hj hne
        have hj_lt : j < d := by rw [Finset.mem_range] at hj; omega
        rw [mul_assoc, coeff_X0_pow_mul']
        have hnot : ¬ (d - j ≤ (Finsupp.single (1 : Fin 2) k) 0) := by simp; omega
        rw [ite_eq_right hnot]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    refine ⟨fun k hk ↦ by rw [coeff_sliceX_zero, hH_slice k, ite_eq_right (by omega)],
      by rw [coeff_sliceX_zero, hH_slice d, ite_eq_left rfl]; exact one_ne_zero⟩
  have hH_notX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ H) := fun hX0 ↦
    hH_reg.2 (by rw [coeff_sliceX_zero]; exact (X0_dvd_iff H).mp hX0 d)
  have hH2_notX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ H * H) := fun hX0 ↦
    hH_notX0 (by simpa using X0_pow_dvd_mul_of_not_dvd (k := 1) hH_notX0 (by simpa using hX0))
  have hH2_reg : IsYRegular (H * H) (d + d) := by
    have h := isYRegular_yOrder hH2_notX0
    rwa [yOrder_mul hH_notX0 hH_notX0, yOrder_eq_of_isYRegular hH_reg] at h
  obtain ⟨q, R, hdiv, hR_deg⟩ := weierstrass_division hH2_reg f
  have hsub_div : X 0 ^ r * f₁ =
      subst (blowXC c) q * (X 0 ^ (d + d) * polyToMvPS (W * W)) + subst (blowXC c) R := by
    have h1 := congr_arg (subst (blowXC c)) hdiv
    rw [hf₁, ← substAlgHom_apply (hasSubst_blowXC c), map_add, map_mul, map_mul,
      substAlgHom_apply, substAlgHom_apply, substAlgHom_apply, hH_sub] at h1
    rw [h1, map_mul, pow_add]; ring
  have hW2_dvd_f₁ : polyToMvPS (W * W) ∣ f₁ := by
    rw [map_mul]
    have hW_dvd_g : polyToMvPS W ∣ g := ⟨u, by rw [hguW, mul_comm]⟩
    exact dvd_trans (mul_dvd_mul hW_dvd_g hW_dvd_g) hg
  have hW2_dvd_R : polyToMvPS (W * W) ∣ subst (blowXC c) R := by
    have h1 : subst (blowXC c) R =
        X 0 ^ r * f₁ - subst (blowXC c) q * (X 0 ^ (d + d) * polyToMvPS (W * W)) := by
      linear_combination -hsub_div
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_right hW2_dvd_f₁ _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dvd_rfl _) _)
  -- `subst (blowXC c) R` still has `y₁`-degree `< d + d`!
  have hsubR_deg : ∀ e : Fin 2 →₀ ℕ, d + d ≤ e 1 → coeff e (subst (blowXC c) R) = 0 := by
    intro e he
    have hfmt : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
      ext i; fin_cases i <;> simp
    rw [hfmt, coeff_subst_blowXC_eq_poly_comp c R (e 0) (e 1)]
    -- Every term in `homogPart (e 0) R` has `y`-degree `< d + d`, so `eval₂ C ![1, X]` has `natDegree < d + d`.
    let PR := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart (e 0) R)
    have hPR_deg : ∀ j, d + d ≤ j → PR.coeff j = 0 := by
      intro j hj
      have hpoly : PR = ∑ i ∈ Finset.range (e 0 + 1),
          Polynomial.C (coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (e 0 - i)) R) *
            Polynomial.X ^ (e 0 - i) := by
        dsimp only [PR]; unfold homogPart
        rw [MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hpoly, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hEq
      · rw [hR_deg _ (by simp; omega), zero_mul]
      · rw [mul_zero]
    have hcomp_zero : ∀ Q : Polynomial ℂ, (∀ j, d + d ≤ j → Q.coeff j = 0) →
        (Q.comp (Polynomial.C c + Polynomial.X)).coeff (e 1) = 0 := by
      intro Q hQ
      have hQ_sum : Q = ∑ j ∈ Finset.range (d + d), Polynomial.C (Q.coeff j) * Polynomial.X ^ j := by
        ext j
        rw [Polynomial.finsetSum_coeff]
        by_cases hj : j < d + d
        · rw [Finset.sum_eq_single j]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro b _ hb; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hb]
          · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
        · rw [hQ j (by omega)]
          symm; refine Finset.sum_eq_zero fun b hb ↦ ?_
          rw [Finset.mem_range] at hb
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show j ≠ b by omega]
      rw [hQ_sum, Polynomial.sum_comp, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul]
      have hdeg_le : ((Polynomial.C c + Polynomial.X) ^ j).natDegree ≤ j := by
        calc ((Polynomial.C c + Polynomial.X) ^ j).natDegree
            ≤ j * (Polynomial.C c + Polynomial.X).natDegree := Polynomial.natDegree_pow_le
          _ ≤ j * 1 := by
              have h1 : (Polynomial.C c + Polynomial.X).natDegree ≤ 1 := by
                refine le_trans (Polynomial.natDegree_add_le _ _) ?_
                simp
              exact Nat.mul_le_mul_left j h1
          _ = j := mul_one j
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := (Polynomial.C c + Polynomial.X) ^ j) (by omega), mul_zero]
    exact hcomp_zero PR hPR_deg
  have hW2_wp : IsWeierstrassPoly (W * W) (d + d) := by
    refine ⟨hW.1.mul hW.1, ?_, ?_⟩
    · rw [Polynomial.natDegree_mul' (by rw [hW.1.leadingCoeff, mul_one]; exact one_ne_zero), hW.2.1]
    · intro j hj
      rw [Polynomial.coeff_mul, map_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [map_mul]
      by_cases hp1 : p.1 < d
      · rw [hW.2.2 p.1 hp1, zero_mul]
      · rw [hW.2.2 p.2 (by omega), mul_zero]
  have hsubR_zero : subst (blowXC c) R = 0 :=
    eq_zero_of_weierstrass_dvd_of_yDeg_lt hW2_wp hsubR_deg hW2_dvd_R
  have hR_zero : R = 0 := subst_blowXC_injective c (by
    rw [hsubR_zero, ← substAlgHom_apply (hasSubst_blowXC c), map_zero])
  have hH2_dvd_f : H * H ∣ f := ⟨q, by rw [hdiv, hR_zero, add_zero, mul_comm]⟩
  have hH_unit : IsUnit H := hsq H hH2_dvd_f
  have hH_cc : constantCoeff H = 0 := by
    rw [← coeff_zero_eq_constantCoeff, show (0 : Fin 2 →₀ ℕ) = Finsupp.single 1 0 by simp,
      ← coeff_sliceX_zero]
    exact hH_reg.1 0 (by omega)
  have h0 := (MvPowerSeries.isUnit_iff_constantCoeff).mp hH_unit
  rw [hH_cc] at h0
  exact zero_ne_one (isUnit_zero_iff.mp h0)

/-- **Multiplicity–Order Identity under `blowXC c`**:
If `g ∈ ℂ[[x, y]]` has order `r` (`HasOrder g r`), `subst (blowXC c) g = X 0 ^ r * g₁`,
and `P_g := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r g)`, then
`P_g ≠ 0`, `¬ (X 0 ∣ g₁)`, and `yOrder g₁ = P_g.rootMultiplicity c`. -/
theorem yOrder_blowXC_eq_rootMultiplicity (c : ℂ) {g g₁ : MvPowerSeries (Fin 2) ℂ} {r : ℕ}
    (hg : HasOrder g r)
    (hg₁ : subst (blowXC c) g = X 0 ^ r * g₁) :
    let Pg : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r g)
    Pg ≠ 0 ∧ ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g₁) ∧ yOrder g₁ = Pg.rootMultiplicity c := by
  intro Pg
  have hPg_ne : Pg ≠ 0 := by
    intro h0
    apply homogPart_ne_zero_of_hasOrder hg
    ext e
    rw [AddMonoidAlgebra.coeff_zero, coeff_homogPart]
    split_ifs with he
    · have hpoly : Pg = ∑ i ∈ Finset.range (r + 1),
          Polynomial.C (coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (r - i)) g) *
            Polynomial.X ^ (r - i) := by
        dsimp only [Pg]; unfold homogPart
        rw [MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc : Pg.coeff (e 1) = coeff e g := by
        rw [hpoly, Polynomial.finsetSum_coeff]
        have he0_le : e 0 ≤ r := by unfold totalDeg at he; omega
        rw [Finset.sum_eq_single (e 0)]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hsub : r - e 0 = e 1 := by unfold totalDeg at he; omega
          have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (r - e 0) = e := by
            ext i; fin_cases i <;> simp ; omega
          rw [hfmt, hsub]; simp
        · intro i hi hne
          have hi_le : i ≤ r := by rw [Finset.mem_range] at hi; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hne' : e 1 ≠ r - i := by intro hEq; apply hne; unfold totalDeg at he; omega
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [h0, Polynomial.coeff_zero] at hc; exact hc.symm
    · rfl
  have hcoeff_g₁ : ∀ k : ℕ,
      coeff (Finsupp.single 1 k) g₁ = (Pg.comp (Polynomial.C c + Polynomial.X)).coeff k := by
    intro k
    have h1 := congr_arg (coeff (Finsupp.single 0 r + Finsupp.single 1 k)) hg₁
    rw [coeff_X0_pow_mul'] at h1
    have hle : r ≤ ((Finsupp.single (0 : Fin 2) r + Finsupp.single 1 k : Fin 2 →₀ ℕ)) 0 := by simp
    have hsub : Finsupp.single (0 : Fin 2) r + Finsupp.single 1 k - Finsupp.single 0 r =
        Finsupp.single 1 k := by ext i; fin_cases i <;> simp
    rw [ite_eq_left hle, hsub] at h1
    rw [← h1, coeff_subst_blowXC_eq_poly_comp c g r k]
  -- Write `Q := Pg.comp (C c + X)`. Then `Q ≠ 0`, and `Q = X ^ m * Q₀` with `Q₀(0) ≠ 0` where
  -- `m = Pg.rootMultiplicity c`.
  let Q : Polynomial ℂ := Pg.comp (Polynomial.C c + Polynomial.X)
  set m := Pg.rootMultiplicity c
  obtain ⟨P₀, hP₀⟩ := Polynomial.pow_rootMultiplicity_dvd Pg c
  have hP₀_eval : P₀.eval c ≠ 0 := by
    intro h0
    obtain ⟨P₁, hP₁⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd : (Polynomial.X - Polynomial.C c) ^ (m + 1) ∣ Pg :=
      ⟨P₁, by rw [hP₀, hP₁, pow_succ]; ring⟩
    have := (Polynomial.le_rootMultiplicity_iff hPg_ne).mpr hdvd
    omega
  have hQ_fac : Q = Polynomial.X ^ m * P₀.comp (Polynomial.C c + Polynomial.X) := by
    dsimp only [Q]
    rw [hP₀, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    have hsub : Polynomial.C c + Polynomial.X - Polynomial.C c = Polynomial.X := by ring
    rw [hsub]
  have hQ_reg : IsYRegular g₁ m := by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [coeff_sliceX_zero, hcoeff_g₁ k,
        show Pg.comp (Polynomial.C c + Polynomial.X) = Q from rfl, hQ_fac,
        Polynomial.coeff_X_pow_mul']
      rw [ite_eq_right (by omega)]
    · rw [coeff_sliceX_zero, hcoeff_g₁ m,
        show Pg.comp (Polynomial.C c + Polynomial.X) = Q from rfl, hQ_fac,
        Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
      simpa using hP₀_eval
  have hg₁_notX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g₁) := fun hX0 ↦
    hQ_reg.2 (by rw [coeff_sliceX_zero]; exact (X0_dvd_iff g₁).mp hX0 m)
  exact ⟨hPg_ne, hg₁_notX0, yOrder_eq_of_isYRegular hQ_reg⟩

end LogarithmicRigidity
