/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section3LocalCarnicer
import LogarithmicRigidity.ProjectiveBezout

/-!
# Section 3 Blow-Up Rigidity: Chain Rules and Blow-Up Stability of Non-Dicriticality

This module proves the shifted blow-up chain rules and **blow-up stability of non-dicriticality**
(`isNonDicriticalGerm_blowXC`), with zero custom axioms:

1. `psDeriv1_subst_blowXC` and `psDeriv0_subst_blowXC`: exact partial-derivative chain rules
   for `subst (blowXC c) H`.
2. `blowDownWeierstrass`: given a degree-`k` Weierstrass polynomial `W ∈ ℂ[[x]][y₁]`, constructs
   the degree-`k` Weierstrass polynomial `P(x, y) = x^k W(x, (y - c x)/x)` satisfying
   `subst (blowXC c) (polyToMvPS P) = X 0 ^ k * polyToMvPS W`.
3. `irreducible_polyToMvPS_blowDownWeierstrass`: if `polyToMvPS W` is irreducible, then so is
   `polyToMvPS (blowDownWeierstrass c k W)`.
4. `isNonDicriticalGerm_blowXC`: if `(A, B)` is a non-dicritical germ of order `ν` with
   `subst (blowXC c) A = X 0 ^ ν * A₁` and `subst (blowXC c) B = X 0 ^ ν * B₁`, then the
   strict-transform germ `(A₁ + (C c + X 1) * B₁, X 0 * B₁)` is non-dicritical.
-/

namespace LogarithmicRigidity

open MvPowerSeries

private lemma X0_ne_zero : (X 0 : MvPowerSeries (Fin 2) ℂ) ≠ 0 := by
  intro h
  have h1 := congr_arg (coeff (Finsupp.single (0 : Fin 2) 1)) h
  rw [coeff_X_eq, map_zero] at h1
  simp at h1

/-! ## 1. Partial Derivative Chain Rules for `blowXC c` -/

lemma subst_blowXC_C (c a : ℂ) : subst (blowXC c) (C a) = C a := by
  rw [← substAlgHom_apply (hasSubst_blowXC c)]
  exact AlgHom.commutes (substAlgHom (R := ℂ) (hasSubst_blowXC c)) a

private lemma coeff_sliceX0 (f : MvPowerSeries (Fin 2) ℂ) (j : ℕ) :
    PowerSeries.coeff j (sliceX f 0) = coeff (Finsupp.single 1 j) f := by
  rw [coeff_sliceX, Finsupp.single_zero, zero_add]

private lemma psDeriv_X_self (j : Fin 2) : psDeriv j (X j) = 1 := by
  simp [psDeriv_X]

lemma subst_blowXC_X0 (c : ℂ) :
    subst (blowXC c) (X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) = X 0 := by
  rw [subst_X (hasSubst_blowXC c) (0 : Fin 2)]; rfl

lemma subst_blowXC_X1 (c : ℂ) :
    subst (blowXC c) (X (1 : Fin 2) : MvPowerSeries (Fin 2) ℂ) = X 0 * (C c + X 1) := by
  rw [subst_X (hasSubst_blowXC c) (1 : Fin 2)]; rfl

lemma subst_blowXC_add (c : ℂ) (f g : MvPowerSeries (Fin 2) ℂ) :
    subst (blowXC c) (f + g) = subst (blowXC c) f + subst (blowXC c) g := by
  rw [← substAlgHom_apply (hasSubst_blowXC c), map_add, substAlgHom_apply, substAlgHom_apply]

lemma subst_blowXC_sub (c : ℂ) (f g : MvPowerSeries (Fin 2) ℂ) :
    subst (blowXC c) (f - g) = subst (blowXC c) f - subst (blowXC c) g := by
  rw [← substAlgHom_apply (hasSubst_blowXC c), map_sub, substAlgHom_apply, substAlgHom_apply]

lemma subst_blowXC_mul (c : ℂ) (f g : MvPowerSeries (Fin 2) ℂ) :
    subst (blowXC c) (f * g) = subst (blowXC c) f * subst (blowXC c) g := by
  rw [← substAlgHom_apply (hasSubst_blowXC c), map_mul, substAlgHom_apply, substAlgHom_apply]

lemma subst_blowXC_pow (c : ℂ) (f : MvPowerSeries (Fin 2) ℂ) (k : ℕ) :
    subst (blowXC c) (f ^ k) = (subst (blowXC c) f) ^ k := by
  rw [← substAlgHom_apply (hasSubst_blowXC c), map_pow, substAlgHom_apply]

lemma psDeriv1_subst_blowXC (c : ℂ) (H : MvPowerSeries (Fin 2) ℂ) :
    psDeriv 1 (subst (blowXC c) H) = X 0 * subst (blowXC c) (psDeriv 1 H) := by
  ext e
  set N := totalDeg e + 1
  let S : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  let H_lo : MvPowerSeries (Fin 2) ℂ :=
    ∑ p ∈ S, C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) * X 0 ^ p.1 * X 1 ^ p.2
  let H_hi : MvPowerSeries (Fin 2) ℂ := H - H_lo
  have hH_hi : ∀ d : Fin 2 →₀ ℕ, totalDeg d < N + 1 → coeff d H_hi = 0 := by
    intro d hd
    have hd0 : d 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by unfold totalDeg at hd; omega)
    have hd1 : d 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by unfold totalDeg at hd; omega)
    have hlo : coeff d H_lo = coeff d H := by
      simp only [H_lo, map_sum]
      rw [Finset.sum_eq_single (d 0, d 1)]
      · rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
        have hfmt : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d := by
          ext i; fin_cases i <;> simp
        rw [hfmt]; simp
      · intro p _ hne
        rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
        have hne' : d ≠ Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 := by
          intro hEq; apply hne
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
          simp at h0 h1; exact Prod.ext h0.symm h1.symm
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_product.mpr ⟨hd0, hd1⟩) hnot
    simp [H_hi, hlo]
  have hsplit : H = H_lo + H_hi := (add_sub_cancel H_lo H).symm
  have hlo_eq : psDeriv 1 (subst (blowXC c) H_lo) = X 0 * subst (blowXC c) (psDeriv 1 H_lo) := by
    have hsum_sub : ∀ (T : Finset (ℕ × ℕ)) (F : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ),
        subst (blowXC c) (∑ p ∈ T, F p) = ∑ p ∈ T, subst (blowXC c) (F p) := fun T F ↦ by
      rw [← substAlgHom_apply (hasSubst_blowXC c), map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ substAlgHom_apply _ _
    have hsum_pd : ∀ (T : Finset (ℕ × ℕ)) (F : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ),
        psDeriv 1 (∑ p ∈ T, F p) = ∑ p ∈ T, psDeriv 1 (F p) := fun T F ↦ by
      induction T using Finset.cons_induction with
      | empty => simp [psDeriv_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, psDeriv_add, ih]
    dsimp only [H_lo]
    rw [hsum_sub, hsum_pd, hsum_pd, hsum_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [subst_blowXC_mul, subst_blowXC_mul, subst_blowXC_C, subst_blowXC_pow, subst_blowXC_pow,
      subst_blowXC_X0, subst_blowXC_X1]
    have hpd_lhs : psDeriv 1 (C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) *
        X 0 ^ p.1 * (X 0 * (C c + X 1)) ^ p.2) =
        C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) * X 0 ^ p.1 *
          (C (p.2 : ℂ) * (X 0 * (C c + X 1)) ^ (p.2 - 1) * X 0) := by
      rw [psDeriv_mul, psDeriv_mul, psDeriv_C, psDeriv_pow, psDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        psDeriv_pow, psDeriv_mul, psDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), psDeriv_add,
        psDeriv_C, psDeriv_X_self]
      ring
    have hpd_rhs : psDeriv 1 (C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) *
        X 0 ^ p.1 * X 1 ^ p.2) =
        C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) * X 0 ^ p.1 *
          (C (p.2 : ℂ) * X 1 ^ (p.2 - 1)) := by
      rw [psDeriv_mul, psDeriv_mul, psDeriv_C, psDeriv_pow, psDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        psDeriv_pow, psDeriv_X_self]
      ring
    rw [hpd_lhs, hpd_rhs, subst_blowXC_mul, subst_blowXC_mul, subst_blowXC_mul,
      subst_blowXC_C, subst_blowXC_C, subst_blowXC_pow, subst_blowXC_pow,
      subst_blowXC_X0, subst_blowXC_X1]
    ring
  have hhi_lhs : coeff e (psDeriv 1 (subst (blowXC c) H_hi)) = 0 := by
    obtain ⟨h₁, hh₁, _⟩ := blowXC_factor c hH_hi
    rw [hh₁, coeff_psDeriv, coeff_X0_pow_mul']
    have hlt : ¬ (N + 1 ≤ ((e + Finsupp.single (1 : Fin 2) 1) : Fin 2 →₀ ℕ) 0) := by
      simp [N]; unfold totalDeg; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), mul_zero]
  have hhi_rhs : coeff e (X 0 * subst (blowXC c) (psDeriv 1 H_hi)) = 0 := by
    have hpd_hi : ∀ d : Fin 2 →₀ ℕ, totalDeg d < N → coeff d (psDeriv 1 H_hi) = 0 := by
      intro d hd
      rw [coeff_psDeriv, hH_hi _ (by unfold totalDeg at hd ⊢; simp; omega), mul_zero]
    obtain ⟨h₂, hh₂, _⟩ := blowXC_factor c hpd_hi
    rw [hh₂, ← mul_assoc, ← pow_succ', coeff_X0_pow_mul']
    have hlt : ¬ (N + 1 ≤ e 0) := by dsimp only [N]; unfold totalDeg; omega
    simp [hlt]
  conv_lhs => rw [hsplit, subst_blowXC_add, psDeriv_add, map_add, hhi_lhs, add_zero]
  conv_rhs => rw [hsplit, psDeriv_add, subst_blowXC_add, mul_add, map_add, hhi_rhs, add_zero]
  rw [hlo_eq]

lemma psDeriv0_subst_blowXC (c : ℂ) (H : MvPowerSeries (Fin 2) ℂ) :
    psDeriv 0 (subst (blowXC c) H) =
      subst (blowXC c) (psDeriv 0 H) + (C c + X 1) * subst (blowXC c) (psDeriv 1 H) := by
  ext e
  set N := totalDeg e + 1
  let S : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  let H_lo : MvPowerSeries (Fin 2) ℂ :=
    ∑ p ∈ S, C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) * X 0 ^ p.1 * X 1 ^ p.2
  let H_hi : MvPowerSeries (Fin 2) ℂ := H - H_lo
  have hH_hi : ∀ d : Fin 2 →₀ ℕ, totalDeg d < N + 1 → coeff d H_hi = 0 := by
    intro d hd
    have hd0 : d 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by unfold totalDeg at hd; omega)
    have hd1 : d 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by unfold totalDeg at hd; omega)
    have hlo : coeff d H_lo = coeff d H := by
      simp only [H_lo, map_sum]
      rw [Finset.sum_eq_single (d 0, d 1)]
      · rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
        have hfmt : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d := by
          ext i; fin_cases i <;> simp
        rw [hfmt]; simp
      · intro p _ hne
        rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
        have hne' : d ≠ Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 := by
          intro hEq; apply hne
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
          simp at h0 h1; exact Prod.ext h0.symm h1.symm
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_product.mpr ⟨hd0, hd1⟩) hnot
    simp [H_hi, hlo]
  have hsplit : H = H_lo + H_hi := (add_sub_cancel H_lo H).symm
  have hlo_eq : psDeriv 0 (subst (blowXC c) H_lo) =
      subst (blowXC c) (psDeriv 0 H_lo) + (C c + X 1) * subst (blowXC c) (psDeriv 1 H_lo) := by
    have hsum_sub : ∀ (T : Finset (ℕ × ℕ)) (F : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ),
        subst (blowXC c) (∑ p ∈ T, F p) = ∑ p ∈ T, subst (blowXC c) (F p) := fun T F ↦ by
      rw [← substAlgHom_apply (hasSubst_blowXC c), map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ substAlgHom_apply _ _
    have hsum_pd : ∀ (j : Fin 2) (T : Finset (ℕ × ℕ)) (F : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ),
        psDeriv j (∑ p ∈ T, F p) = ∑ p ∈ T, psDeriv j (F p) := fun j T F ↦ by
      induction T using Finset.cons_induction with
      | empty => simp [psDeriv_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, psDeriv_add, ih]
    dsimp only [H_lo]
    rw [hsum_sub, hsum_pd, hsum_pd, hsum_pd, hsum_sub, hsum_sub, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [subst_blowXC_mul, subst_blowXC_mul, subst_blowXC_C, subst_blowXC_pow, subst_blowXC_pow,
      subst_blowXC_X0, subst_blowXC_X1]
    have hpd_lhs : psDeriv 0 (C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) *
        X 0 ^ p.1 * (X 0 * (C c + X 1)) ^ p.2) =
        C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) *
          (C (p.1 : ℂ) * X 0 ^ (p.1 - 1) * (X 0 * (C c + X 1)) ^ p.2 +
            X 0 ^ p.1 * (C (p.2 : ℂ) * (X 0 * (C c + X 1)) ^ (p.2 - 1) * (C c + X 1))) := by
      rw [psDeriv_mul, psDeriv_mul, psDeriv_C, psDeriv_pow, psDeriv_X_self,
        psDeriv_pow, psDeriv_mul, psDeriv_X_self, psDeriv_add, psDeriv_C,
        psDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    have hpd0_rhs : psDeriv 0 (C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) *
        X 0 ^ p.1 * X 1 ^ p.2) =
        C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) *
          (C (p.1 : ℂ) * X 0 ^ (p.1 - 1)) * X 1 ^ p.2 := by
      rw [psDeriv_mul, psDeriv_mul, psDeriv_C, psDeriv_pow, psDeriv_X_self,
        psDeriv_pow, psDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    have hpd1_rhs : psDeriv 1 (C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) *
        X 0 ^ p.1 * X 1 ^ p.2) =
        C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) H) * X 0 ^ p.1 *
          (C (p.2 : ℂ) * X 1 ^ (p.2 - 1)) := by
      rw [psDeriv_mul, psDeriv_mul, psDeriv_C, psDeriv_pow, psDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        psDeriv_pow, psDeriv_X_self]
      ring
    rw [hpd_lhs, hpd0_rhs, hpd1_rhs, subst_blowXC_mul, subst_blowXC_mul, subst_blowXC_mul,
      subst_blowXC_mul, subst_blowXC_mul, subst_blowXC_mul,
      subst_blowXC_C, subst_blowXC_C, subst_blowXC_C, subst_blowXC_C,
      subst_blowXC_pow, subst_blowXC_pow, subst_blowXC_pow, subst_blowXC_pow,
      subst_blowXC_X0, subst_blowXC_X1]
    ring
  have hhi_lhs : coeff e (psDeriv 0 (subst (blowXC c) H_hi)) = 0 := by
    obtain ⟨h₁, hh₁, _⟩ := blowXC_factor c hH_hi
    rw [hh₁, coeff_psDeriv, coeff_X0_pow_mul']
    have hlt : ¬ (N + 1 ≤ ((e + Finsupp.single (0 : Fin 2) 1) : Fin 2 →₀ ℕ) 0) := by
      simp [N]; unfold totalDeg; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), mul_zero]
  have hhi_rhs0 : coeff e (subst (blowXC c) (psDeriv 0 H_hi)) = 0 := by
    have hpd_hi : ∀ d : Fin 2 →₀ ℕ, totalDeg d < N → coeff d (psDeriv 0 H_hi) = 0 := by
      intro d hd
      rw [coeff_psDeriv, hH_hi _ (by unfold totalDeg at hd ⊢; simp; omega), mul_zero]
    obtain ⟨h₂, hh₂, _⟩ := blowXC_factor c hpd_hi
    rw [hh₂, coeff_X0_pow_mul']
    have hlt : ¬ (N ≤ e 0) := by dsimp only [N]; unfold totalDeg; omega
    simp [hlt]
  have hhi_rhs1 : coeff e ((C c + X 1) * subst (blowXC c) (psDeriv 1 H_hi)) = 0 := by
    have hpd_hi : ∀ d : Fin 2 →₀ ℕ, totalDeg d < N → coeff d (psDeriv 1 H_hi) = 0 := by
      intro d hd
      rw [coeff_psDeriv, hH_hi _ (by unfold totalDeg at hd ⊢; simp; omega), mul_zero]
    obtain ⟨h₂, hh₂, _⟩ := blowXC_factor c hpd_hi
    rw [hh₂, mul_left_comm, coeff_X0_pow_mul']
    have hlt : ¬ (N ≤ e 0) := by dsimp only [N]; unfold totalDeg; omega
    simp [hlt]
  conv_lhs => rw [hsplit, subst_blowXC_add, psDeriv_add, map_add, hhi_lhs, add_zero]
  conv_rhs =>
    rw [hsplit, psDeriv_add, psDeriv_add, subst_blowXC_add, subst_blowXC_add, mul_add]
    rw [show subst (blowXC c) (psDeriv 0 H_lo) + subst (blowXC c) (psDeriv 0 H_hi) +
        ((C c + X 1) * subst (blowXC c) (psDeriv 1 H_lo) +
          (C c + X 1) * subst (blowXC c) (psDeriv 1 H_hi)) =
        (subst (blowXC c) (psDeriv 0 H_lo) + (C c + X 1) * subst (blowXC c) (psDeriv 1 H_lo)) +
        (subst (blowXC c) (psDeriv 0 H_hi) + (C c + X 1) * subst (blowXC c) (psDeriv 1 H_hi)) by ring]
    rw [map_add, map_add, map_add, hhi_rhs0, hhi_rhs1, add_zero, add_zero]
  rw [hlo_eq, map_add]

/-! ## 2. Blow-Down of Weierstrass Polynomials -/

/-- Given `W ∈ ℂ[[x]][y₁]` of degree `k`, its blow-down polynomial
`P(x, y) = x^k W(x, (y - c x)/x) = ∑_{j=0}^k x^{k-j} W_j(x) (y - c x)^j ∈ ℂ[[x]][y]`. -/
noncomputable def blowDownWeierstrass (c : ℂ) (k : ℕ) (W : Polynomial (PowerSeries ℂ)) :
    Polynomial (PowerSeries ℂ) :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C (PowerSeries.X ^ (k - j) * W.coeff j) *
      (Polynomial.X - Polynomial.C (PowerSeries.C c * PowerSeries.X)) ^ j

lemma isWeierstrassPoly_blowDownWeierstrass {c : ℂ} {k : ℕ} {W : Polynomial (PowerSeries ℂ)}
    (hW : IsWeierstrassPoly W k) :
    IsWeierstrassPoly (blowDownWeierstrass c k W) k := by
  let L : Polynomial (PowerSeries ℂ) :=
    Polynomial.X - Polynomial.C (PowerSeries.C c * PowerSeries.X)
  have hL_monic : L.Monic := Polynomial.monic_X_sub_C _
  have hL_deg : L.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hLk_monic : (L ^ k).Monic := hL_monic.pow k
  have hLk_deg : (L ^ k).natDegree = k := by rw [hL_monic.natDegree_pow, hL_deg, mul_one]
  let R : Polynomial (PowerSeries ℂ) :=
    ∑ j ∈ Finset.range k, Polynomial.C (PowerSeries.X ^ (k - j) * W.coeff j) * L ^ j
  have hsplit : blowDownWeierstrass c k W = L ^ k + R := by
    unfold blowDownWeierstrass
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hWk : W.coeff k = 1 := by
      rw [← hW.2.1]; exact hW.1.leadingCoeff
    rw [hWk, map_one, one_mul, add_comm]
  have hR_deg : ∀ j ∈ Finset.range k,
      (Polynomial.C (PowerSeries.X ^ (k - j) * W.coeff j) * L ^ j).natDegree < k := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : (Polynomial.C (PowerSeries.X ^ (k - j) * W.coeff j) * L ^ j).natDegree ≤
        (L ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
    have h2 : (L ^ j).natDegree = j := by rw [hL_monic.natDegree_pow, hL_deg, mul_one]
    omega
  have hR_lt : R.natDegree < k ∨ R = 0 := by
    by_cases hR0 : R = 0
    · exact Or.inr hR0
    · left
      by_cases hk0 : k = 0
      · subst hk0; simp [R] at hR0
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨by omega, fun j hj ↦ hR_deg j hj⟩
  have hdeg : (blowDownWeierstrass c k W).natDegree = k := by
    rw [hsplit]
    rcases hR_lt with hlt | hR0
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hLk_deg]
    · rw [hR0, add_zero, hLk_deg]
  have hmonic : (blowDownWeierstrass c k W).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hsplit, Polynomial.coeff_add]
    have hRk : R.coeff k = 0 := by
      rcases hR_lt with hlt | hR0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      · rw [hR0, Polynomial.coeff_zero]
    rw [hRk, add_zero]
    have hlc : (L ^ k).coeff k = (L ^ k).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hLk_deg]
    rw [hlc]
    exact hLk_monic.leadingCoeff
  refine ⟨hmonic, hdeg, ?_⟩
  intro j hj
  rw [hsplit, Polynomial.coeff_add, map_add]
  have hR_cc : PowerSeries.constantCoeff (R.coeff j) = 0 := by
    dsimp only [R]
    rw [Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul, map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega : k - i ≠ 0), zero_mul, zero_mul]
  have hLk_cc : PowerSeries.constantCoeff ((L ^ k).coeff j) = 0 := by
    -- Reducing `L ^ k` under `PowerSeries.constantCoeff` maps `L ↦ Polynomial.X`, so `L^k ↦ X^k`.
    have hmap : (L ^ k).map PowerSeries.constantCoeff = Polynomial.X ^ k := by
      rw [Polynomial.map_pow]
      congr 1
      simp [L, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, PowerSeries.constantCoeff_X]
    have h1 := congr_arg (fun q : Polynomial ℂ ↦ q.coeff j) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow] at h1
    rw [h1, if_neg (by omega)]
  rw [hLk_cc, hR_cc, add_zero]

lemma subst_blowXC_embedX0 (c : ℂ) (φ : PowerSeries ℂ) :
    subst (blowXC c) (embedX0 φ) = embedX0 φ := by
  ext e
  rw [coeff_subst (hasSubst_blowXC c), coeff_embedX0]
  by_cases he1 : e 1 = 0
  · rw [if_pos he1, finsum_eq_single _ (Finsupp.single 0 (e 0))]
    · rw [coeff_embedX0]
      simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        Finsupp.single_eq_same, smul_eq_mul]
      rw [fin2_finsupp_prod _ _ (fun _ ↦ pow_zero _)]
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pow_zero, mul_one]
      simp only [blowXC, Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
      have hfmt : e = Finsupp.single 0 (e 0) := by ext i; fin_cases i <;> simp [he1]
      rw [← hfmt]; simp
    · intro d hd
      by_cases hd1 : d 1 = 0
      · have hne : d 0 ≠ e 0 := fun h0 ↦ hd (by ext i; fin_cases i <;> simp [h0, hd1])
        rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _), hd1, pow_zero, mul_one]
        simp only [blowXC, Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
        have hne' : e ≠ Finsupp.single 0 (d 0) := fun h ↦
          hne (by have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simpa using this.symm)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), smul_zero]
      · rw [coeff_embedX0, ite_eq_right_iff.mpr (fun h ↦ absurd h hd1), zero_smul]
  · rw [if_neg he1]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    by_cases hd1 : d 1 = 0
    · rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _), hd1, pow_zero, mul_one]
      simp only [blowXC, Matrix.cons_val_zero, X_pow_eq, coeff_monomial]
      have hne : e ≠ Finsupp.single 0 (d 0) := fun h ↦ he1 (by rw [h]; simp)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]
    · rw [coeff_embedX0, ite_eq_right_iff.mpr (fun h ↦ absurd h hd1), zero_smul]

lemma embedX0_X : embedX0 PowerSeries.X = (X 0 : MvPowerSeries (Fin 2) ℂ) := by
  ext e; rw [coeff_embedX0, coeff_X]
  by_cases he1 : e 1 = 0
  · simp only [he1, ↓reduceIte, PowerSeries.coeff_X]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; ext i; fin_cases i <;> simp [he1, h1]
    · exfalso; apply h1; rw [h2]; simp
    · rfl
  · simp only [he1, ↓reduceIte]
    have hne : e ≠ Finsupp.single 0 1 := fun h ↦ he1 (by rw [h]; simp)
    simp [hne]

lemma embedX0_C (a : ℂ) : embedX0 (PowerSeries.C a) = (C a : MvPowerSeries (Fin 2) ℂ) := by
  ext e; rw [coeff_embedX0, coeff_C]
  by_cases he : e = 0
  · subst he; simp
  · rw [if_neg he]
    by_cases he1 : e 1 = 0
    · simp only [he1, ↓reduceIte, PowerSeries.coeff_C]
      have he0 : e 0 ≠ 0 := fun h0 ↦ he (by ext i; fin_cases i <;> simp [h0, he1])
      simp [he0]
    · simp [he1]

lemma embedX0_pow (φ : PowerSeries ℂ) (n : ℕ) : embedX0 (φ ^ n) = (embedX0 φ) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one PowerSeries.C, embedX0_C, map_one]
  | succ k ih => rw [pow_succ, pow_succ, embedX0_mul, ih]

lemma polyToMvPS_eq_sum (P : Polynomial (PowerSeries ℂ)) (k : ℕ) (hk : P.natDegree ≤ k) :
    polyToMvPS P = ∑ j ∈ Finset.range (k + 1), embedX0 (P.coeff j) * X 1 ^ j := by
  have hP : P = ∑ j ∈ Finset.range (k + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    refine Polynomial.ext fun j ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j ≤ k
    · rw [Finset.sum_eq_single j (fun b _ hbj ↦ by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hbj), mul_zero])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      refine Finset.sum_eq_zero (f := fun b ↦ (Polynomial.C (P.coeff b) * Polynomial.X ^ b).coeff j)
        fun b hb ↦ ?_
      rw [Finset.mem_range] at hb
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega),
        mul_zero]
  conv_lhs => rw [hP]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, polyToMvPS_C, polyToMvPS_X_pow]

/-- Exact blow-up identity: `subst (blowXC c) (polyToMvPS (blowDownWeierstrass c k W)) = X 0 ^ k * polyToMvPS W`. -/
theorem subst_blowXC_blowDownWeierstrass (c : ℂ) {k : ℕ} {W : Polynomial (PowerSeries ℂ)}
    (hW : W.natDegree ≤ k) :
    subst (blowXC c) (polyToMvPS (blowDownWeierstrass c k W)) = X 0 ^ k * polyToMvPS W := by
  unfold blowDownWeierstrass
  rw [map_sum, ← substAlgHom_apply (hasSubst_blowXC c), map_sum]
  rw [polyToMvPS_eq_sum W k hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [substAlgHom_apply, map_mul, map_pow, map_sub, polyToMvPS_C,
    show polyToMvPS (Polynomial.X : Polynomial (PowerSeries ℂ)) = X 1 by
      simpa using polyToMvPS_X_pow 1,
    polyToMvPS_C, embedX0_mul, embedX0_pow, embedX0_X, embedX0_mul, embedX0_C, embedX0_X]
  rw [subst_blowXC_mul, subst_blowXC_mul, subst_blowXC_pow, subst_blowXC_X0,
    subst_blowXC_embedX0, subst_blowXC_pow, subst_blowXC_sub, subst_blowXC_X1,
    subst_blowXC_mul, subst_blowXC_C, subst_blowXC_X0]
  have hsub : X 0 * (C c + X 1) - C c * X 0 = X 0 * X 1 := by ring
  rw [hsub, mul_pow]
  have hpow : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ (k - j) * X 0 ^ j = X 0 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc X 0 ^ (k - j) * embedX0 (W.coeff j) * (X 0 ^ j * X 1 ^ j)
      = (X 0 ^ (k - j) * X 0 ^ j) * (embedX0 (W.coeff j) * X 1 ^ j) := by ring
    _ = X 0 ^ k * (embedX0 (W.coeff j) * X 1 ^ j) := by rw [hpow]

/-! ## 3. Irreducibility of the Blow-Down Weierstrass Polynomial -/

/-- Exact `X 0`-power factorization of any nonzero `g ∈ ℂ[[x, y]]`: `g = X 0 ^ s * u` with `¬ X 0 ∣ u`. -/
lemma exists_X0_pow_mul_not_dvd {g : MvPowerSeries (Fin 2) ℂ} (hg : g ≠ 0) :
    ∃ (s : ℕ) (u : MvPowerSeries (Fin 2) ℂ), g = X 0 ^ s * u ∧ ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ u) := by
  have hne : { n : ℕ | ∃ j : ℕ, coeff (Finsupp.single 0 n + Finsupp.single 1 j) g ≠ 0 }.Nonempty := by
    obtain ⟨_, e, _, he⟩ := exists_totalDeg_coeff_ne_zero g hg
    refine ⟨e 0, e 1, ?_⟩
    have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
      ext i; fin_cases i <;> simp
    rwa [hfmt]
  set s := sInf { n : ℕ | ∃ j : ℕ, coeff (Finsupp.single 0 n + Finsupp.single 1 j) g ≠ 0 }
  obtain ⟨j₀, hj₀⟩ := Nat.sInf_mem hne
  let u : MvPowerSeries (Fin 2) ℂ :=
    fun e ↦ coeff (e + Finsupp.single 0 s) g
  refine ⟨s, u, ?_, ?_⟩
  · ext e
    rw [coeff_X0_pow_mul']
    split_ifs with hle
    · have hadd : e - Finsupp.single (0 : Fin 2) s + Finsupp.single 0 s = e := by
        ext i; fin_cases i <;> simp <;> omega
      change coeff e g = coeff (e - Finsupp.single 0 s + Finsupp.single 0 s) g
      rw [hadd]
    · by_contra h0
      have hmem : e 0 ∈ { n : ℕ | ∃ j : ℕ, coeff (Finsupp.single 0 n + Finsupp.single 1 j) g ≠ 0 } := by
        refine ⟨e 1, ?_⟩
        have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
          ext i; fin_cases i <;> simp
        rwa [hfmt]
      exact hle (Nat.sInf_le hmem)
  · intro hX0
    have h0 := (X0_dvd_iff u).mp hX0 j₀
    change coeff (Finsupp.single 1 j₀ + Finsupp.single 0 s) g = 0 at h0
    rw [add_comm] at h0
    exact hj₀ h0

/-- If `g ∈ ℂ[[x, y]]` is `y`-regular of order `k`, then `coeff (single 0 k + single 1 k) (subst (blowXC c) g)`
equals `coeff (single 1 k) g ≠ 0`, and `coeff (single 0 k + single 1 j) (subst (blowXC c) g) = 0` for `j > k`. -/
lemma coeff_subst_blowXC_yRegular (c : ℂ) {g : MvPowerSeries (Fin 2) ℂ} {k : ℕ}
    (hreg : IsYRegular g k) :
    coeff (Finsupp.single 0 k + Finsupp.single 1 k) (subst (blowXC c) g) =
      coeff (Finsupp.single 1 k) g ∧
    ∀ j : ℕ, k < j → coeff (Finsupp.single 0 k + Finsupp.single 1 j) (subst (blowXC c) g) = 0 := by
  have hprod : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun s m ↦ (blowXC c s) ^ m) =
        X 0 ^ (d 0 + d 1) * (C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ (d 1) := by
    intro d
    rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
    simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [pow_add]; ring
  have hpow_deg : ∀ (m j : ℕ), m < j →
      coeff (Finsupp.single 1 j) ((C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ m) = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj; rw [pow_zero, coeff_one]
      have hne : Finsupp.single (1 : Fin 2) j ≠ 0 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this; omega
      simp [hne]
    | succ m ih =>
      intro j hj
      rw [pow_succ, mul_add, map_add, coeff_mul_C, coeff_mul_X_eq]
      rw [ih j (by omega), zero_mul, zero_add]
      split_ifs with hle
      · have hsub : Finsupp.single (1 : Fin 2) j - Finsupp.single 1 1 = Finsupp.single 1 (j - 1) := by
          ext i; fin_cases i <;> simp
        rw [hsub, ih (j - 1) (by omega)]
      · rfl
  have hpow_top : ∀ m : ℕ,
      coeff (Finsupp.single 1 m) ((C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ m) = 1 := by
    intro m
    induction m with
    | zero => simp [coeff_one]
    | succ m ih =>
      rw [pow_succ, mul_add, map_add, coeff_mul_C, coeff_mul_X_eq]
      rw [hpow_deg m (m + 1) (by omega), zero_mul, zero_add]
      have hle : (Finsupp.single (1 : Fin 2) 1) ≤ Finsupp.single 1 (m + 1) := by
        intro i; fin_cases i <;> simp
      rw [if_pos hle]
      have hsub : Finsupp.single (1 : Fin 2) (m + 1) - Finsupp.single 1 1 = Finsupp.single 1 m := by
        ext i; fin_cases i <;> simp
      rw [hsub, ih]
  constructor
  · rw [coeff_subst (hasSubst_blowXC c), finsum_eq_single _ (Finsupp.single 1 k)]
    · rw [hprod, coeff_X0_pow_mul_C_add_X1_pow]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        add_zero, zero_add, hpow_top, smul_eq_mul, mul_one]
    · intro d hd
      rw [hprod, coeff_X0_pow_mul_C_add_X1_pow]
      by_cases hsum : d 0 + d 1 = k
      · simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
          show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
          add_zero, zero_add, hsum]
        have hd1_lt : d 1 < k := by
          by_contra hge
          have hd1_eq : d 1 = k := by omega
          have hd0_eq : d 0 = 0 := by omega
          exact hd (by ext i; fin_cases i <;> simp [hd0_eq, hd1_eq])
        rw [hpow_deg (d 1) k hd1_lt, smul_zero]
      · have hne0 : ((Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) k : Fin 2 →₀ ℕ) 0) ≠ d 0 + d 1 := by
          simp; exact Ne.symm hsum
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), smul_zero]
  · intro j hj
    rw [coeff_subst (hasSubst_blowXC c)]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rw [hprod, coeff_X0_pow_mul_C_add_X1_pow]
    by_cases hsum : d 0 + d 1 = k
    · simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        add_zero, zero_add, hsum]
      rw [hpow_deg (d 1) j (by omega), smul_zero]
    · have hne0 : ((Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) j : Fin 2 →₀ ℕ) 0) ≠ d 0 + d 1 := by
        simp; exact Ne.symm hsum
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), smul_zero]

/-- If `W ∈ ℂ[[x]][y₁]` is a Weierstrass polynomial of degree `k ≥ 1` with `Irreducible (polyToMvPS W)`,
then its blow-down `polyToMvPS (blowDownWeierstrass c k W)` is also irreducible in `ℂ[[x, y]]`. -/
theorem irreducible_polyToMvPS_blowDownWeierstrass {c : ℂ} {k : ℕ} (hk : 1 ≤ k)
    {W : Polynomial (PowerSeries ℂ)} (hW : IsWeierstrassPoly W k)
    (hW_irr : Irreducible (polyToMvPS W)) :
    Irreducible (polyToMvPS (blowDownWeierstrass c k W)) := by
  let P := blowDownWeierstrass c k W
  let H := polyToMvPS P
  let W' := polyToMvPS W
  have hP_W : IsWeierstrassPoly P k := isWeierstrassPoly_blowDownWeierstrass hW
  have hH_reg : IsYRegular H k := isYRegular_of_isWeierstrassPoly hP_W
  have hW'_reg : IsYRegular W' k := isYRegular_of_isWeierstrassPoly hW
  have hsubH : subst (blowXC c) H = X 0 ^ k * W' :=
    subst_blowXC_blowDownWeierstrass c (le_of_eq hW.2.1)
  have hX0_nd_W' : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ W') := by
    intro hd; exact hW'_reg.2 (by rw [coeff_sliceX0]; exact (X0_dvd_iff W').mp hd k)
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
    have hcc : constantCoeff H = 0 := by
      rw [← coeff_zero_eq_constantCoeff, ← Finsupp.single_zero (a := (1 : Fin 2)), ← coeff_sliceX0]
      exact hH_reg.1 0 (by omega)
    rw [hcc] at h0
    exact zero_ne_one (isUnit_zero_iff.mp h0)
  · intro g₁ g₂ hg
    change H = g₁ * g₂ at hg
    by_contra hnot; push Not at hnot
    have hg₁_cc : constantCoeff g₁ = 0 := by
      by_contra hne
      exact hnot.1 ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hne))
    have hg₂_cc : constantCoeff g₂ = 0 := by
      by_contra hne
      exact hnot.2 ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hne))
    have hX0_nd_H : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ H) := by
      intro hd; exact hH_reg.2 (by rw [coeff_sliceX0]; exact (X0_dvd_iff H).mp hd k)
    have hX0_nd_g₁ : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g₁) := fun hd ↦
      hX0_nd_H (dvd_trans hd ⟨g₂, hg⟩)
    have hX0_nd_g₂ : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g₂) := fun hd ↦
      hX0_nd_H (dvd_trans hd ⟨g₁, by rw [hg, mul_comm]⟩)
    -- Both `g₁` and `g₂` are `y`-regular of positive orders `k₁, k₂ ≥ 1` with `k₁ + k₂ = k`.
    have hex_reg : ∀ g : MvPowerSeries (Fin 2) ℂ,
        ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g) → constantCoeff g = 0 →
        ∃ m : ℕ, 1 ≤ m ∧ IsYRegular g m := by
      intro g hnd hcc
      have hne : { m : ℕ | coeff (Finsupp.single 1 m) g ≠ 0 }.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hnd; rw [X0_dvd_iff]; intro m
        by_contra hc; exact (Set.eq_empty_iff_forall_notMem.mp hemp m) hc
      set m := sInf { n : ℕ | coeff (Finsupp.single 1 n) g ≠ 0 }
      have hm_mem : coeff (Finsupp.single 1 m) g ≠ 0 := Nat.sInf_mem hne
      have hm_pos : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, Finsupp.single_zero, coeff_zero_eq_constantCoeff] at hm_mem
        exact hm_mem hcc
      refine ⟨m, hm_pos, fun j hj ↦ ?_, by rw [coeff_sliceX0]; exact hm_mem⟩
      rw [coeff_sliceX0]
      by_contra hc; exact not_lt_of_ge (Nat.sInf_le hc) hj
    obtain ⟨k₁, hk₁_pos, hk₁_reg⟩ := hex_reg g₁ hX0_nd_g₁ hg₁_cc
    obtain ⟨k₂, hk₂_pos, hk₂_reg⟩ := hex_reg g₂ hX0_nd_g₂ hg₂_cc
    have hk_sum : k₁ + k₂ = k := by
      have hmul_reg : IsYRegular (g₁ * g₂) (k₁ + k₂) := by
        have hslice : ∀ n, coeff (Finsupp.single 1 n) (g₁ * g₂) =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              coeff (Finsupp.single 1 p.1) g₁ * coeff (Finsupp.single 1 p.2) g₂ := by
          intro n
          rw [coeff_mul]
          refine Finset.sum_bij (fun x _ ↦ (x.1 1, x.2 1)) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
            rw [Finset.HasAntidiagonal.mem_antidiagonal]
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx; simpa using this
          · intro x hx y hy hxy
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
            have hx0 : x.1 0 = 0 ∧ x.2 0 = 0 := by
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx; simp at this; omega
            have hy0 : y.1 0 = 0 ∧ y.2 0 = 0 := by
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hy; simp at this; omega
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
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx; simp at this; omega
            have h1 : x.1 = Finsupp.single 1 (x.1 1) := by ext i; fin_cases i <;> simp [hx0.1]
            have h2 : x.2 = Finsupp.single 1 (x.2 1) := by ext i; fin_cases i <;> simp [hx0.2]
            rw [← h1, ← h2]
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · rw [coeff_sliceX0, hslice j]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          by_cases hp1 : p.1 < k₁
          · rw [← coeff_sliceX0, hk₁_reg.1 p.1 hp1, zero_mul]
          · rw [← coeff_sliceX0 g₂, hk₂_reg.1 p.2 (by omega), mul_zero]
        · rw [coeff_sliceX0, hslice (k₁ + k₂), Finset.sum_eq_single (k₁, k₂)]
          · rw [← coeff_sliceX0, ← coeff_sliceX0]; exact mul_ne_zero hk₁_reg.2 hk₂_reg.2
          · intro p hp hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            by_cases hp1 : p.1 < k₁
            · rw [← coeff_sliceX0, hk₁_reg.1 p.1 hp1, zero_mul]
            · have hp2 : p.2 < k₂ := by
                by_contra hge
                exact hne (Prod.ext (by omega) (by omega))
              rw [← coeff_sliceX0 g₂, hk₂_reg.1 p.2 hp2, mul_zero]
          · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
      rw [← hg] at hmul_reg
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmul_reg.2 (hH_reg.1 (k₁ + k₂) hlt)
      · exact hH_reg.2 (hmul_reg.1 k hgt)
    -- Factor out exact `X 0`-powers from `subst (blowXC c) g₁` and `subst (blowXC c) g₂`.
    have hsub_g₁_ne : subst (blowXC c) g₁ ≠ 0 := by
      intro h0
      have hc := congr_arg (coeff (Finsupp.single 0 k₁ + Finsupp.single 1 k₁)) h0
      rw [(coeff_subst_blowXC_yRegular c hk₁_reg).1, map_zero] at hc
      exact hk₁_reg.2 (by rw [coeff_sliceX0]; exact hc)
    have hsub_g₂_ne : subst (blowXC c) g₂ ≠ 0 := by
      intro h0
      have hc := congr_arg (coeff (Finsupp.single 0 k₂ + Finsupp.single 1 k₂)) h0
      rw [(coeff_subst_blowXC_yRegular c hk₂_reg).1, map_zero] at hc
      exact hk₂_reg.2 (by rw [coeff_sliceX0]; exact hc)
    obtain ⟨s₁, u₁, hs₁, hu₁_nd⟩ := exists_X0_pow_mul_not_dvd hsub_g₁_ne
    obtain ⟨s₂, u₂, hs₂, hu₂_nd⟩ := exists_X0_pow_mul_not_dvd hsub_g₂_ne
    have hs₁_le : s₁ ≤ k₁ := by
      by_contra hgt
      have hc := congr_arg (coeff (Finsupp.single 0 k₁ + Finsupp.single 1 k₁)) hs₁
      rw [(coeff_subst_blowXC_yRegular c hk₁_reg).1, coeff_X0_pow_mul'] at hc
      have hlt : ¬ (s₁ ≤ ((Finsupp.single (0 : Fin 2) k₁ + Finsupp.single 1 k₁) : Fin 2 →₀ ℕ) 0) := by
        simp; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)] at hc
      exact hk₁_reg.2 (by rw [coeff_sliceX0]; exact hc)
    have hs₂_le : s₂ ≤ k₂ := by
      by_contra hgt
      have hc := congr_arg (coeff (Finsupp.single 0 k₂ + Finsupp.single 1 k₂)) hs₂
      rw [(coeff_subst_blowXC_yRegular c hk₂_reg).1, coeff_X0_pow_mul'] at hc
      have hlt : ¬ (s₂ ≤ ((Finsupp.single (0 : Fin 2) k₂ + Finsupp.single 1 k₂) : Fin 2 →₀ ℕ) 0) := by
        simp; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)] at hc
      exact hk₂_reg.2 (by rw [coeff_sliceX0]; exact hc)
    have hprod_eq : X 0 ^ k * W' = X 0 ^ (s₁ + s₂) * (u₁ * u₂) := by
      calc X 0 ^ k * W' = subst (blowXC c) H := hsubH.symm
        _ = subst (blowXC c) g₁ * subst (blowXC c) g₂ := by rw [hg, subst_blowXC_mul]
        _ = (X 0 ^ s₁ * u₁) * (X 0 ^ s₂ * u₂) := by rw [hs₁, hs₂]
        _ = X 0 ^ (s₁ + s₂) * (u₁ * u₂) := by rw [pow_add]; ring
    have hs_sum : s₁ + s₂ = k := by
      by_contra hne
      have hlt : s₁ + s₂ < k := by omega
      have h1 : X 0 ^ (s₁ + s₂) * (X 0 ^ (k - (s₁ + s₂)) * W') = X 0 ^ (s₁ + s₂) * (u₁ * u₂) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), hprod_eq]
      have h2 : X 0 ^ (k - (s₁ + s₂)) * W' = u₁ * u₂ := X0_pow_mul_cancel h1
      have hX0_dvd_u12 : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ u₁ * u₂ :=
        dvd_trans (dvd_pow_self _ (by omega)) ⟨W', h2.symm⟩
      have hX0_prime : Prime (X 0 : MvPowerSeries (Fin 2) ℂ) := by
        refine ⟨X0_ne_zero, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
        · have := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
          rw [constantCoeff_X] at this; exact zero_ne_one (isUnit_zero_iff.mp this)
        · by_contra hnor; push Not at hnor
          exact (X0_pow_dvd_mul_of_not_dvd (k := 1) hnor.1 (by simpa using hab)) |> fun h ↦
            hnor.2 (by simpa using h)
      exact (hX0_prime.dvd_or_dvd hX0_dvd_u12).elim hu₁_nd hu₂_nd
    have hs₁_eq : s₁ = k₁ := by omega
    have hs₂_eq : s₂ = k₂ := by omega
    rw [hs_sum] at hprod_eq
    have hW'_eq : W' = u₁ * u₂ := X0_pow_mul_cancel hprod_eq
    -- Helper: if `IsUnit u` and `W' = u * v` where `v` has `coeff (single 1 j) v = 0` for `j > m` (`m < k`),
    -- then `X 0 ∣ v`.
    have hcontra_of_unit : ∀ (u v : MvPowerSeries (Fin 2) ℂ) (m : ℕ),
        m < k → IsUnit u → W' = u * v →
        (∀ j, m < j → coeff (Finsupp.single 1 j) v = 0) →
        ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ v) → False := by
      intro u v m hm hu hWv hv_hi hv_nd
      rcases hu with ⟨u', rfl⟩
      have hv_eq : v = (↑(u'⁻¹) : MvPowerSeries (Fin 2) ℂ) * W' := by
        rw [hWv, ← mul_assoc, Units.inv_mul, one_mul]
      apply hv_nd
      rw [X0_dvd_iff]
      intro j
      by_cases hj : m < j
      · exact hv_hi j hj
      · rw [hv_eq]
        change coeff (Finsupp.single 1 j) ((↑(u'⁻¹) : MvPowerSeries (Fin 2) ℂ) * W') = 0
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx0 : x.2 0 = 0 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx; simp at this; omega
        have hx1 : x.2 1 < k := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx; simp at this; omega
        have hx2_eq : x.2 = Finsupp.single 1 (x.2 1) := by ext i; fin_cases i <;> simp [hx0]
        rw [hx2_eq, ← coeff_sliceX0, hW'_reg.1 (x.2 1) hx1, mul_zero]
    have hu₁_hi : ∀ j, k₁ < j → coeff (Finsupp.single 1 j) u₁ = 0 := by
      intro j hj
      have hc := (coeff_subst_blowXC_yRegular c hk₁_reg).2 j hj
      rw [hs₁, hs₁_eq, coeff_X0_pow_mul'] at hc
      have hle : k₁ ≤ ((Finsupp.single (0 : Fin 2) k₁ + Finsupp.single 1 j) : Fin 2 →₀ ℕ) 0 := by
        simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)] at hc
      have hsub : Finsupp.single (0 : Fin 2) k₁ + Finsupp.single 1 j - Finsupp.single 0 k₁ =
          Finsupp.single 1 j := by ext i; fin_cases i <;> simp
      rwa [hsub] at hc
    have hu₂_hi : ∀ j, k₂ < j → coeff (Finsupp.single 1 j) u₂ = 0 := by
      intro j hj
      have hc := (coeff_subst_blowXC_yRegular c hk₂_reg).2 j hj
      rw [hs₂, hs₂_eq, coeff_X0_pow_mul'] at hc
      have hle : k₂ ≤ ((Finsupp.single (0 : Fin 2) k₂ + Finsupp.single 1 j) : Fin 2 →₀ ℕ) 0 := by
        simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)] at hc
      have hsub : Finsupp.single (0 : Fin 2) k₂ + Finsupp.single 1 j - Finsupp.single 0 k₂ =
          Finsupp.single 1 j := by ext i; fin_cases i <;> simp
      rwa [hsub] at hc
    rcases hW_irr.isUnit_or_isUnit hW'_eq with hu₁ | hu₂
    · exact hcontra_of_unit u₁ u₂ k₂ (by omega) hu₁ hW'_eq hu₂_hi hu₂_nd
    · exact hcontra_of_unit u₂ u₁ k₁ (by omega) hu₂ (by rw [hW'_eq, mul_comm]) hu₁_hi hu₁_nd

/-! ## 4. Blow-Up Stability of Non-Dicriticality (`isNonDicriticalGerm_blowXC`) -/

/-- If `R ∈ ℂ[[x, y]]` has `y`-degree `< k` (`∀ e, k ≤ e 1 → coeff e R = 0`), then
`subst (blowXC c) R` also has `y₁`-degree `< k`. -/
lemma yDeg_lt_subst_blowXC (c : ℂ) {R : MvPowerSeries (Fin 2) ℂ} {k : ℕ}
    (hR : ∀ e : Fin 2 →₀ ℕ, k ≤ e 1 → coeff e R = 0) :
    ∀ e : Fin 2 →₀ ℕ, k ≤ e 1 → coeff e (subst (blowXC c) R) = 0 := by
  intro e he
  rw [coeff_subst (hasSubst_blowXC c)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  by_cases hd1 : k ≤ d 1
  · rw [hR d hd1, zero_smul]
  · rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
    simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    rw [← mul_assoc, ← pow_add, coeff_X0_pow_mul_C_add_X1_pow]
    split_ifs with he0
    · have hpow_deg : ∀ (m j : ℕ), m < j →
          coeff (Finsupp.single 1 j) ((C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ m) = 0 := by
        intro m
        induction m with
        | zero =>
          intro j hj; rw [pow_zero, coeff_one]
          have hne : Finsupp.single (1 : Fin 2) j ≠ 0 := by
            intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this; omega
          simp [hne]
        | succ m ih =>
          intro j hj
          rw [pow_succ, mul_add, map_add, coeff_mul_C, coeff_mul_X_eq]
          rw [ih j (by omega), zero_mul, zero_add]
          split_ifs with hle
          · have hsub : Finsupp.single (1 : Fin 2) j - Finsupp.single 1 1 = Finsupp.single 1 (j - 1) := by
              ext i; fin_cases i <;> simp
            rw [hsub, ih (j - 1) (by omega)]
          · rfl
      rw [hpow_deg (d 1) (e 1) (by omega), smul_zero]
    · rw [smul_zero]

/-- If `W` is a degree-`k` Weierstrass polynomial and `R' ∈ ℂ[[x, y₁]]` has `y₁`-degree `< k`
and is divisible by `polyToMvPS W`, then `R' = 0`. -/
lemma eq_zero_of_weierstrass_dvd_of_yDeg_lt {k : ℕ} {W : Polynomial (PowerSeries ℂ)}
    (hW : IsWeierstrassPoly W k) {R' : MvPowerSeries (Fin 2) ℂ}
    (hR' : ∀ e : Fin 2 →₀ ℕ, k ≤ e 1 → coeff e R' = 0)
    (hdvd : polyToMvPS W ∣ R') : R' = 0 := by
  rcases hdvd with ⟨Q, hQ⟩
  have hreg : IsYRegular (polyToMvPS W) k := isYRegular_of_isWeierstrassPoly hW
  -- By uniqueness of Weierstrass division (`R' = Q * W' + 0 = 0 * W' + R'`), `R' = 0`.
  -- Prove directly by strong induction on `e 0`: `Q = 0`.
  have hQ0 : Q = 0 := by
    by_contra hne
    -- Pick minimal `n = sInf { m | ∃ j, coeff (single 0 m + single 1 j) Q ≠ 0 }`,
    -- then maximal `j`? Wait: `Q` may have infinitely many `j`, so pick MINIMAL `j` where `coeff ≠ 0`
    -- or use `sliceX`? Wait: `coeff (single 0 n + single 1 (k + j)) (W' * Q)`:
    -- In `ℂ[[x]]`-coefficients (`sliceX`), `W'(0, y₁) = y₁^k`, so at minimal `n`:
    -- `coeff (single 0 n + single 1 (j + k)) (W' * Q) = coeff (single 0 n + single 1 j) Q`!
    have hne_set : { n : ℕ | ∃ j : ℕ, coeff (Finsupp.single 0 n + Finsupp.single 1 j) Q ≠ 0 }.Nonempty := by
      obtain ⟨_, e, _, he⟩ := exists_totalDeg_coeff_ne_zero Q hne
      refine ⟨e 0, e 1, ?_⟩
      have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
        ext i; fin_cases i <;> simp
      rwa [hfmt]
    set n := sInf { m : ℕ | ∃ j : ℕ, coeff (Finsupp.single 0 m + Finsupp.single 1 j) Q ≠ 0 }
    obtain ⟨j, hj⟩ := Nat.sInf_mem hne_set
    have hmin : ∀ m < n, ∀ i, coeff (Finsupp.single 0 m + Finsupp.single 1 i) Q = 0 := by
      intro m hm i
      by_contra hc
      exact not_lt_of_ge (Nat.sInf_le (s := { m : ℕ | ∃ j : ℕ, coeff (Finsupp.single 0 m + Finsupp.single 1 j) Q ≠ 0 }) ⟨i, hc⟩) hm
    have hcoeff_eq : coeff (Finsupp.single 0 n + Finsupp.single 1 (k + j)) (polyToMvPS W * Q) =
        coeff (Finsupp.single 0 n + Finsupp.single 1 j) Q := by
      rw [coeff_mul]
      rw [Finset.sum_eq_single (Finsupp.single 1 k, Finsupp.single 0 n + Finsupp.single 1 j)]
      · have hWk : coeff (Finsupp.single 1 k) (polyToMvPS W) = 1 := by
          rw [coeff_polyToMvPS, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            PowerSeries.coeff_zero_eq_constantCoeff, ← hW.2.1, ← Polynomial.leadingCoeff,
            hW.1.leadingCoeff, map_one]
        rw [hWk, one_mul]
      · intro x hx hne'
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx0 : x.1 0 + x.2 0 = n := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx; simpa using this
        have hx1 : x.1 1 + x.2 1 = k + j := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx; simpa using this
        by_cases hx20 : x.2 0 < n
        · have hfmt : x.2 = Finsupp.single 0 (x.2 0) + Finsupp.single 1 (x.2 1) := by
            ext i; fin_cases i <;> simp
          rw [hfmt, hmin (x.2 0) hx20 (x.2 1), mul_zero]
        · have hx10 : x.1 0 = 0 := by omega
          have hx11_ne : x.1 1 ≠ k := by
            intro heq
            apply hne'
            exact Prod.ext
              (by ext i; fin_cases i <;> simp [hx10, heq])
              (by ext i; fin_cases i <;> simp <;> omega)
          have hW0 : coeff x.1 (polyToMvPS W) = 0 := by
            rw [coeff_polyToMvPS, hx10, PowerSeries.coeff_zero_eq_constantCoeff]
            rcases lt_or_gt_of_ne hx11_ne with hlt | hgt
            · exact hW.2.2 (x.1 1) hlt
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hW.2.1]; exact hgt), map_zero]
          rw [hW0, zero_mul]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext i; fin_cases i <;> simp
    have h0 : coeff (Finsupp.single 0 n + Finsupp.single 1 (k + j)) R' = 0 :=
      hR' _ (by simp)
    rw [hQ, hcoeff_eq] at h0
    exact hj h0
  rw [hQ, hQ0, mul_zero]

/-- **Blow-Up Stability of Non-Dicriticality**:
If `(A, B)` is a non-dicritical germ of order `ν` (`A, B` vanish in total degree `< ν`,
and `subst (blowXC c) A = X 0 ^ ν * A₁`, `subst (blowXC c) B = X 0 ^ ν * B₁`),
then the strict-transform germ `(A₁ + (C c + X 1) * B₁, X 0 * B₁)` is non-dicritical. -/
theorem isNonDicriticalGerm_blowXC {A B A₁ B₁ : MvPowerSeries (Fin 2) ℂ} {ν : ℕ} (c : ℂ)
    (hnd : IsNonDicriticalGerm A B)
    (hA₁ : subst (blowXC c) A = X 0 ^ ν * A₁)
    (hB₁ : subst (blowXC c) B = X 0 ^ ν * B₁) :
    IsNonDicriticalGerm (A₁ + (C c + X 1) * B₁) (X 0 * B₁) := by
  let A' := A₁ + (C c + X 1) * B₁
  let B' := X 0 * B₁
  let sep' : Set (Ideal (MvPowerSeries (Fin 2) ℂ)) :=
    { I | ∃ g : MvPowerSeries (Fin 2) ℂ,
      Irreducible g ∧ constantCoeff g = 0 ∧
      g ∣ (A' * psDeriv 1 g - B' * psDeriv 0 g) ∧
      I = Ideal.span {g} }
  let sep : Set (Ideal (MvPowerSeries (Fin 2) ℂ)) :=
    { I | ∃ g : MvPowerSeries (Fin 2) ℂ,
      Irreducible g ∧ constantCoeff g = 0 ∧
      g ∣ (A * psDeriv 1 g - B * psDeriv 0 g) ∧
      I = Ideal.span {g} }
  -- Split `sep'` into `{Ideal.span {X 0}}` and `sep'_other := sep' \ {Ideal.span {X 0}}`.
  suffices hfin : (sep' \ {Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℂ)}}).Finite by
    refine (hfin.union (Set.finite_singleton (Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℂ)}))).subset ?_
    intro I hI
    by_cases hX0 : I = Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℂ)}
    · exact Or.inr hX0
    · exact Or.inl ⟨hI, hX0⟩
  -- For every `I ∈ sep' \ {Ideal.span {X 0}}`, pick its unique Weierstrass blow-down ideal in `sep`.
  have hX0_prime : Prime (X 0 : MvPowerSeries (Fin 2) ℂ) := by
    refine ⟨X0_ne_zero, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
      rw [constantCoeff_X] at this; exact zero_ne_one (isUnit_zero_iff.mp this)
    · by_contra hnor; push Not at hnor
      exact hnor.2 (by simpa using X0_pow_dvd_mul_of_not_dvd (k := 1) hnor.1 (by simpa using hab))
  have hmap : ∀ I : ↑(sep' \ {Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℂ)}}),
      ∃ (k : ℕ) (W : Polynomial (PowerSeries ℂ)),
        1 ≤ k ∧ IsWeierstrassPoly W k ∧
        I.1 = Ideal.span {polyToMvPS W} ∧
        Ideal.span {polyToMvPS (blowDownWeierstrass c k W)} ∈ sep := by
    rintro ⟨I, ⟨g, hg_irr, hg0, hg_inv, rfl⟩, hne_X0⟩
    have hX0_nd_g : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g) := by
      intro hd
      rcases hd with ⟨q, hq⟩
      rcases hg_irr.isUnit_or_isUnit hq with huX | huq
      · exact hX0_prime.not_unit huX
      · apply hne_X0
        apply le_antisymm
        · rw [Ideal.span_singleton_le_span_singleton]; exact ⟨q, hq⟩
        · rw [Ideal.span_singleton_le_span_singleton]
          rcases huq with ⟨u, rfl⟩
          exact ⟨(↑(u⁻¹) : MvPowerSeries (Fin 2) ℂ), by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
    have hne : { m : ℕ | coeff (Finsupp.single 1 m) g ≠ 0 }.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hX0_nd_g; rw [X0_dvd_iff]; intro m
      by_contra hc; exact (Set.eq_empty_iff_forall_notMem.mp hemp m) hc
    set k := sInf { n : ℕ | coeff (Finsupp.single 1 n) g ≠ 0 }
    have hk_mem : coeff (Finsupp.single 1 k) g ≠ 0 := Nat.sInf_mem hne
    have hk_pos : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0, Finsupp.single_zero, coeff_zero_eq_constantCoeff] at hk_mem
      exact hk_mem hg0
    have hreg : IsYRegular g k := ⟨fun j hj ↦ by
      rw [coeff_sliceX0]; by_contra hc; exact not_lt_of_ge (Nat.sInf_le hc) hj,
      by rw [coeff_sliceX0]; exact hk_mem⟩
    obtain ⟨u', W, hW, hg_eq⟩ := weierstrass_preparation hreg
    have hu : IsUnit (u' : MvPowerSeries (Fin 2) ℂ) := u'.isUnit
    have hI_eq : Ideal.span {g} = Ideal.span {polyToMvPS W} := by
      apply le_antisymm
      · rw [Ideal.span_singleton_le_span_singleton]
        exact ⟨(u' : MvPowerSeries (Fin 2) ℂ), by rw [hg_eq, mul_comm]⟩
      · rw [Ideal.span_singleton_le_span_singleton]
        exact ⟨(↑(u'⁻¹) : MvPowerSeries (Fin 2) ℂ),
          by rw [hg_eq, mul_comm (↑u' : MvPowerSeries (Fin 2) ℂ), mul_assoc, Units.mul_inv, mul_one]⟩
    have hW_irr : Irreducible (polyToMvPS W) := by
      have hass : Associated g (polyToMvPS W) :=
        ⟨u'⁻¹, by rw [hg_eq, mul_comm (↑u' : MvPowerSeries (Fin 2) ℂ), mul_assoc, Units.mul_inv, mul_one]⟩
      exact hass.irreducible hg_irr
    have hW_inv : polyToMvPS W ∣
        (A' * psDeriv 1 (polyToMvPS W) - B' * psDeriv 0 (polyToMvPS W)) := by
      rcases hg_inv with ⟨q, hq⟩
      have h1 : A' * psDeriv 1 g - B' * psDeriv 0 g =
          (↑u' : MvPowerSeries (Fin 2) ℂ) *
            (A' * psDeriv 1 (polyToMvPS W) - B' * psDeriv 0 (polyToMvPS W)) +
          polyToMvPS W * (A' * psDeriv 1 (↑u') - B' * psDeriv 0 (↑u')) := by
        rw [hg_eq, psDeriv_mul, psDeriv_mul]; ring
      rw [h1, hg_eq] at hq
      refine ⟨q - (↑(u'⁻¹) : MvPowerSeries (Fin 2) ℂ) * (A' * psDeriv 1 (↑u') - B' * psDeriv 0 (↑u')), ?_⟩
      have h2 := congr_arg ((↑(u'⁻¹) : MvPowerSeries (Fin 2) ℂ) * ·) hq
      have hinv : (↑(u'⁻¹) : MvPowerSeries (Fin 2) ℂ) * (↑u' : MvPowerSeries (Fin 2) ℂ) = 1 :=
        Units.inv_mul u'
      linear_combination h2 - (A' * psDeriv 1 (polyToMvPS W) - B' * psDeriv 0 (polyToMvPS W)) * hinv
        + (polyToMvPS W * q) * hinv
    let P := blowDownWeierstrass c k W
    let H := polyToMvPS P
    have hP_W : IsWeierstrassPoly P k := isWeierstrassPoly_blowDownWeierstrass hW
    have hH_irr : Irreducible H := irreducible_polyToMvPS_blowDownWeierstrass hk_pos hW hW_irr
    have hH0 : constantCoeff H = 0 := by
      rw [← coeff_zero_eq_constantCoeff, ← Finsupp.single_zero (a := (1 : Fin 2)), ← coeff_sliceX0]
      exact (isYRegular_of_isWeierstrassPoly hP_W).1 0 (by omega)
    have hH_inv : H ∣ (A * psDeriv 1 H - B * psDeriv 0 H) := by
      -- Chain rule under `blowXC c`!
      have hsubH : subst (blowXC c) H = X 0 ^ k * polyToMvPS W :=
        subst_blowXC_blowDownWeierstrass c (le_of_eq hW.2.1)
      have hpd1 : subst (blowXC c) (psDeriv 1 H) = X 0 ^ (k - 1) * psDeriv 1 (polyToMvPS W) := by
        have h1 := psDeriv1_subst_blowXC c H
        rw [hsubH, psDeriv_mul, psDeriv_pow, psDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
        have h2 : X 0 * subst (blowXC c) (psDeriv 1 H) =
            X 0 * (X 0 ^ (k - 1) * psDeriv 1 (polyToMvPS W)) := by
          rw [← h1, ← mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]; ring
        exact mul_left_cancel₀ (X0_ne_zero) h2
      have hpd0 : subst (blowXC c) (psDeriv 0 H) =
          C (k : ℂ) * X 0 ^ (k - 1) * polyToMvPS W + X 0 ^ k * psDeriv 0 (polyToMvPS W) -
            (C c + X 1) * X 0 ^ (k - 1) * psDeriv 1 (polyToMvPS W) := by
        have h1 := psDeriv0_subst_blowXC c H
        rw [hsubH, psDeriv_mul, psDeriv_pow, psDeriv_X_self, hpd1] at h1
        linear_combination h1
      have hsubD : subst (blowXC c) (A * psDeriv 1 H - B * psDeriv 0 H) =
          X 0 ^ (ν + (k - 1)) *
            ((A' * psDeriv 1 (polyToMvPS W) - B' * psDeriv 0 (polyToMvPS W)) -
              C (k : ℂ) * B₁ * polyToMvPS W) := by
        rw [subst_blowXC_sub, subst_blowXC_mul, subst_blowXC_mul, hA₁, hB₁, hpd1, hpd0]
        have hpow : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ ν * X 0 ^ k =
            X 0 ^ (ν + (k - 1)) * X 0 := by
          rw [← pow_add, ← pow_succ, show ν + (k - 1) + 1 = ν + k by omega]
        have hpow' : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ ν * X 0 ^ (k - 1) =
            X 0 ^ (ν + (k - 1)) := (pow_add _ _ _).symm
        dsimp only [A', B']
        linear_combination
          -(B₁ * psDeriv 0 (polyToMvPS W)) * hpow +
          ((A₁ + (C c + X 1) * B₁) * psDeriv 1 (polyToMvPS W) -
            C (k : ℂ) * B₁ * polyToMvPS W) * hpow'
      have hW_dvd_subD : polyToMvPS W ∣ subst (blowXC c) (A * psDeriv 1 H - B * psDeriv 0 H) := by
        rw [hsubD]
        exact dvd_mul_of_dvd_right (dvd_sub hW_inv (dvd_mul_left _ _)) _
      -- Divide `A * psDeriv 1 H - B * psDeriv 0 H` by `H` via Weierstrass division!
      obtain ⟨Q, R, hdiv, hR_deg⟩ :=
        weierstrass_division (isYRegular_of_isWeierstrassPoly hP_W) (A * psDeriv 1 H - B * psDeriv 0 H)
      have hW_dvd_subR : polyToMvPS W ∣ subst (blowXC c) R := by
        have h1 : subst (blowXC c) R =
            subst (blowXC c) (A * psDeriv 1 H - B * psDeriv 0 H) -
              subst (blowXC c) Q * (X 0 ^ k * polyToMvPS W) := by
          rw [hdiv, subst_blowXC_add, subst_blowXC_mul, hsubH]; ring
        rw [h1]
        exact dvd_sub hW_dvd_subD (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      have hsubR0 : subst (blowXC c) R = 0 :=
        eq_zero_of_weierstrass_dvd_of_yDeg_lt hW (yDeg_lt_subst_blowXC c hR_deg) hW_dvd_subR
      -- `subst (blowXC c)` is injective on `ℂ[[x, y]]`: if `R ≠ 0`, pick `e` of minimal `totalDeg`!
      have hR0 : R = 0 := by
        by_contra hR_ne
        have hord := hasOrder_psOrder hR_ne
        obtain ⟨R₁, hR₁, hR₁_cc⟩ := blowXC_factor c hord.1
        rw [hsubR0] at hR₁
        have hR₁0 : R₁ = 0 := X0_pow_mul_cancel (by simpa using hR₁.symm)
        -- Actually, `subst (blowXC c) R = 0` forces `homogPart (psOrder R) R = 0`!
        -- Wait: `R₁ = 0` means `eval ![1, c] (homogPart ν R) = 0` only at `c`,
        -- use `coeff (single 0 ν + single 1 j) (subst (blowXC c) R) = 0` for all `j`!
        set d := psOrder R
        have hpd_zero : ∀ j : ℕ,
            (MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.C c + Polynomial.X]
              (homogPart d R)).coeff j = 0 := by
          intro j
          -- Compare with `coeff (single 0 d + single 1 j) (subst (blowXC c) R) = 0`.
          have hc0 := congr_arg (coeff (Finsupp.single 0 d + Finsupp.single 1 j)) hsubR0
          rw [map_zero, coeff_subst (hasSubst_blowXC c)] at hc0
          -- Only terms of total degree `d` contribute to `x^d y₁^j`.
          have hprod : ∀ m : Fin 2 →₀ ℕ,
              (m.prod fun s n ↦ (blowXC c s) ^ n) =
                X 0 ^ (m 0 + m 1) * (C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ (m 1) := fun m ↦ by
            rw [fin2_finsupp_prod m _ (fun _ ↦ pow_zero _)]
            simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
            rw [pow_add]; ring
          let S : Finset (Fin 2 →₀ ℕ) :=
            (Finset.range (d + 1)).image (fun i ↦ Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i))
          rw [finsum_eq_sum_of_support_subset _ (s := S) (by
            intro m hm
            rw [Function.mem_support] at hm
            rw [hprod m, coeff_X0_pow_mul_C_add_X1_pow] at hm
            have hdeg : m 0 + m 1 = d := by
              by_contra hne'
              have : ((Finsupp.single (0 : Fin 2) d + Finsupp.single (1 : Fin 2) j : Fin 2 →₀ ℕ) 0) ≠ m 0 + m 1 := by simp; omega
              simp [this] at hm
            change m ∈ S; rw [Finset.mem_image]
            refine ⟨m 0, Finset.mem_range.mpr (by omega), ?_⟩
            ext i; fin_cases i <;> simp <;> omega)] at hc0
          rw [Finset.sum_image (by
            intro i _ i' _ hEq
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq; simpa using this)] at hc0
          unfold homogPart
          rw [MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff, ← hc0]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ d := by rw [Finset.mem_range] at hi; omega
          set m : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)
          have hm0 : m 0 = i := by simp [m]
          have hm1 : m 1 = d - i := by simp [m]
          rw [hprod m, coeff_X0_pow_mul_C_add_X1_pow]
          have hsum : ((Finsupp.single (0 : Fin 2) d + Finsupp.single (1 : Fin 2) j : Fin 2 →₀ ℕ) 0) = m 0 + m 1 := by
            simp; omega
          have h1 : ((Finsupp.single (0 : Fin 2) d + Finsupp.single (1 : Fin 2) j : Fin 2 →₀ ℕ) 1) = j := by simp
          rw [if_pos hsum, h1, smul_eq_mul, MvPolynomial.eval₂_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
            Polynomial.coeff_C_mul, hm1]
          congr 1
          -- Show `((C c + X) ^ (d - i)).coeff j = coeff (single 1 j) ((C c + X 1) ^ (d - i))`.
          have hmatch : ∀ n k, ((Polynomial.C c + Polynomial.X : Polynomial ℂ) ^ n).coeff k =
              coeff (Finsupp.single 1 k) ((C c + X 1 : MvPowerSeries (Fin 2) ℂ) ^ n) := by
            intro n
            induction n with
            | zero =>
              intro k; rw [pow_zero, pow_zero, Polynomial.coeff_one, coeff_one]
              by_cases hk0 : k = 0
              · subst hk0; simp
              · have hne' : Finsupp.single (1 : Fin 2) k ≠ 0 := by
                  intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this; exact hk0 this
                simp [hk0, hne']
            | succ n ih =>
              intro k
              rw [pow_succ, pow_succ, mul_add, mul_add, Polynomial.coeff_add, map_add,
                Polynomial.coeff_mul_C, coeff_mul_C, Polynomial.coeff_mul_X', coeff_mul_X_eq]
              rw [ih k]
              congr 1
              by_cases hk0 : k = 0
              · subst hk0
                have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 1 0) := by
                  intro h; have := h 1; simp at this
                simp [hnot]
              · have hle : Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 1 k := by
                  intro s; fin_cases s <;> simp; omega
                have hsub : Finsupp.single (1 : Fin 2) k - Finsupp.single 1 1 = Finsupp.single 1 (k - 1) := by
                  ext s; fin_cases s <;> simp
                rw [if_pos hle, hsub, if_neg hk0, ih (k - 1)]
          exact hmatch (d - i) j
        have hpoly0 : MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.C c + Polynomial.X]
            (homogPart d R) = 0 := Polynomial.ext hpd_zero
        -- Evaluate at `t - c` to see `homogPart d R` vanishes on `![1, t]` for all `t`, hence `= 0`!
        have hev0 : ∀ t : ℂ, MvPolynomial.eval ![1, t] (homogPart d R) = 0 := by
          intro t
          have h1 := congr_arg (Polynomial.eval (t - c)) hpoly0
          rw [Polynomial.eval_zero, polyEval_mvEval₂_eq] at h1
          have harg : (fun s ↦ Polynomial.eval (t - c) (![1, Polynomial.C c + Polynomial.X] s)) =
              ![1, t] := by funext s; fin_cases s <;> simp
          rwa [harg] at h1
        apply homogPart_ne_zero_of_hasOrder hord
        apply MvPolynomial.funext; intro u
        by_cases hu0 : u 0 ≠ 0
        · have hu : u = u 0 • ![1, u 1 / u 0] := by
            funext s; fin_cases s <;> simp [hu0]; field_simp [hu0]
          rw [hu, eval_smul_of_isHomogeneous (homogPart_isHomogeneous d R), hev0, mul_zero, map_zero]
        · push Not at hu0
          let Q : Polynomial ℂ :=
            MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (u 1)] (homogPart d R)
          have hQ_eval : ∀ r : ℂ, Q.eval r = MvPolynomial.eval ![r, u 1] (homogPart d R) := by
            intro r; dsimp only [Q]; rw [polyEval_mvEval₂_eq]
            have harg : (fun s ↦ Polynomial.eval r (![Polynomial.X, Polynomial.C (u 1)] s)) =
                ![r, u 1] := by funext s; fin_cases s <;> simp
            rw [harg]
          have hQ0 : Q = 0 := by
            by_contra hQne
            obtain ⟨r, -, hr⟩ := Set.Infinite.exists_notMem_finite (Set.infinite_univ (α := ℂ))
              ((Finset.finite_toSet Q.roots.toFinset).union (Set.finite_singleton (0 : ℂ)))
            have hr0 : r ≠ 0 := fun h ↦ hr (Or.inr h)
            have hroot : Q.IsRoot r := by
              rw [Polynomial.IsRoot, hQ_eval]
              have hv : ![r, u 1] = r • ![1, u 1 / r] := by
                funext s; fin_cases s <;> simp [hr0]; field_simp [hr0]
              rw [hv, eval_smul_of_isHomogeneous (homogPart_isHomogeneous d R), hev0, mul_zero]
            exact hr (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr hroot)))
          have h0 := hQ_eval 0
          rw [hQ0, Polynomial.eval_zero] at h0
          have hu_eq : ![0, u 1] = u := by funext s; fin_cases s <;> simp [hu0]
          rw [hu_eq] at h0; rw [map_zero]; exact h0.symm
      exact ⟨Q, by rw [hdiv, hR0, add_zero, mul_comm]⟩
    exact ⟨k, W, hk_pos, hW, hI_eq, H, hH_irr, hH0, hH_inv, rfl⟩
  choose kOf WOf hkOf hWOf hIOf hmemOf using hmap
  let Φ : ↑(sep' \ {Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℂ)}}) → sep :=
    fun I ↦ ⟨Ideal.span {polyToMvPS (blowDownWeierstrass c (kOf I) (WOf I))}, hmemOf I⟩
  have hΦ_inj : Function.Injective Φ := by
    intro I₁ I₂ hEq
    have hspan : Ideal.span {polyToMvPS (blowDownWeierstrass c (kOf I₁) (WOf I₁))} =
        Ideal.span {polyToMvPS (blowDownWeierstrass c (kOf I₂) (WOf I₂))} :=
      congr_arg Subtype.val hEq
    obtain ⟨u, hu⟩ := Ideal.span_singleton_le_span_singleton.mp hspan.le
    obtain ⟨v, hv⟩ := Ideal.span_singleton_le_span_singleton.mp hspan.symm.le
    have hH1_ne : polyToMvPS (blowDownWeierstrass c (kOf I₁) (WOf I₁)) ≠ 0 := by
      intro h0
      have := (isYRegular_of_isWeierstrassPoly (isWeierstrassPoly_blowDownWeierstrass (hWOf I₁))).2
      rw [h0, map_zero] at this; exact this rfl
    have huv : u * v = 1 := by
      have h1 : polyToMvPS (blowDownWeierstrass c (kOf I₁) (WOf I₁)) * (u * v) =
          polyToMvPS (blowDownWeierstrass c (kOf I₁) (WOf I₁)) * 1 := by
        calc _ = (polyToMvPS (blowDownWeierstrass c (kOf I₁) (WOf I₁)) * v) * u := by ring
          _ = polyToMvPS (blowDownWeierstrass c (kOf I₂) (WOf I₂)) * u := by rw [← hv]
          _ = _ := by rw [← hu, mul_one]
      exact mul_left_cancel₀ hH1_ne h1
    have hu_unit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, huv⟩
    have hsub_u_unit : IsUnit (subst (blowXC c) u) := by
      rw [← substAlgHom_apply (hasSubst_blowXC c)]
      exact hu_unit.map (substAlgHom (R := ℂ) (hasSubst_blowXC c)).toRingHom
    have hsub := congr_arg (subst (blowXC c)) hu
    rw [subst_blowXC_mul, subst_blowXC_blowDownWeierstrass c (le_of_eq (hWOf I₁).2.1),
      subst_blowXC_blowDownWeierstrass c (le_of_eq (hWOf I₂).2.1)] at hsub
    have hX0_nd1 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ polyToMvPS (WOf I₁)) := fun hd ↦
      (isYRegular_of_isWeierstrassPoly (hWOf I₁)).2
        (by rw [coeff_sliceX0]; exact (X0_dvd_iff _).mp hd (kOf I₁))
    have hX0_nd2 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ polyToMvPS (WOf I₂)) := fun hd ↦
      (isYRegular_of_isWeierstrassPoly (hWOf I₂)).2
        (by rw [coeff_sliceX0]; exact (X0_dvd_iff _).mp hd (kOf I₂))
    have hk_eq : kOf I₁ = kOf I₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : X 0 ^ (kOf I₁) * polyToMvPS (WOf I₁) =
            X 0 ^ (kOf I₁) * (X 0 ^ (kOf I₂ - kOf I₁) *
              (polyToMvPS (WOf I₂) * subst (blowXC c) u)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), hsub]; ring
        have h2 := X0_pow_mul_cancel h1
        exact hX0_nd1 (dvd_trans (dvd_pow_self _ (by omega : kOf I₂ - kOf I₁ ≠ 0))
          ⟨polyToMvPS (WOf I₂) * subst (blowXC c) u, h2⟩)
      · have h1 : X 0 ^ (kOf I₂) * (X 0 ^ (kOf I₁ - kOf I₂) * polyToMvPS (WOf I₁)) =
            X 0 ^ (kOf I₂) * (polyToMvPS (WOf I₂) * subst (blowXC c) u) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), hsub]; ring
        have h2 := X0_pow_mul_cancel h1
        have hd : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ polyToMvPS (WOf I₂) * subst (blowXC c) u :=
          dvd_trans (dvd_pow_self _ (by omega : kOf I₁ - kOf I₂ ≠ 0))
            ⟨polyToMvPS (WOf I₁), h2.symm⟩
        rcases hsub_u_unit with ⟨u', hu'⟩
        rw [← hu'] at hd
        rcases hd with ⟨q, hq⟩
        exact hX0_nd2 ⟨q * (↑(u'⁻¹) : MvPowerSeries (Fin 2) ℂ), by
          have h3 := congr_arg (· * (↑(u'⁻¹) : MvPowerSeries (Fin 2) ℂ)) hq
          rw [mul_assoc, Units.mul_inv, mul_one] at h3; linear_combination h3⟩
    rw [hk_eq] at hsub
    have hW_eq : polyToMvPS (WOf I₁) = polyToMvPS (WOf I₂) * subst (blowXC c) u :=
      X0_pow_mul_cancel (by linear_combination hsub)
    apply Subtype.ext
    rw [hIOf I₁, hIOf I₂]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨subst (blowXC c) u, hW_eq⟩
    · rw [Ideal.span_singleton_le_span_singleton]
      rcases hsub_u_unit with ⟨u', hu'⟩
      rw [← hu'] at hW_eq
      exact ⟨(↑(u'⁻¹) : MvPowerSeries (Fin 2) ℂ), by rw [hW_eq, mul_assoc, Units.mul_inv, mul_one]⟩
  haveI : Finite sep := Set.finite_coe_iff.mpr hnd
  exact Set.finite_coe_iff.mp (Finite.of_injective Φ hΦ_inj)

end LogarithmicRigidity
