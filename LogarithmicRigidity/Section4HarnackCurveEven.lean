/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveCollar

/-!
# Section 4: Even-Degree Harnack Curves via Modified Hexagonal Viro Polynomials

Proves `harnack_curve_exists_even`: for every even integer `m ≥ 4`, there exists a real polynomial
`f₀ ∈ ℝ[x, y]` of total degree at most `m` carrying `Hnodal m = (m - 1) * (m - 2) / 2 + 1` pairwise
disjoint `SmoothOval`s.

## Construction
For `L = 200 * (1000 * (m + 1) ^ 3 + 1)`, we use `f₀ = evenViroPoly m L`:
1. `(m - 1) * (m - 2) / 2` interior ovals: one per `(i₀, j₀) ∈ hexInt m` in quadrant
   `(σx, σy) = ((-1)^j₀, (-1)^i₀)` around the rim-shifted center
   `(cα, cβ) = (i₀ - da₀ / 8, j₀ - db₀ / 8)`, constructed via `smoothOval_of_hexStar_ratio` on
   `[2/5, 24/25]`.
2. `+1` outer oval in `(0, ∞)²`: constructed by `evenViroPoly_outer_oval` inside
   `{q ∈ (0, ∞)² | outerTarget < phiTri m (hexLogInv L q.1 q.2)}`.
3. Pairwise disjointness: distinct interior ovals lie either in different quadrants or satisfy
   `hexQ (c₂ - c₁) ≥ 4 > (2 * 24 / 25)²`; every Q1 interior oval has `i₀, j₀, m - i₀ - j₀ ≥ 2`
   and unshifted center `(i₀, j₀)`, so `phiTri m < outerTarget` throughout its `Q`-disk.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. Interior Polynomial Splitting and Log-Linear Evaluation Identities -/

private lemma eval_evenViroPoly_int_split (m i₀ j₀ : ℕ) (L : ℝ) :
    let sgn : ℝ := -(evenViroSign i₀ j₀ * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀))
    let S_opp := (evenSupport m).filter (fun q ↦ evenEffSign i₀ j₀ q.1 q.2 = 1)
    let S_same := (evenSupport m).filter (fun q ↦ evenEffSign i₀ j₀ q.1 q.2 = -1)
    let f_opp : MvPolynomial (Fin 2) ℝ :=
      ∑ q ∈ S_opp,
        C (sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2)) *
          (X 0) ^ q.1 * (X 1) ^ q.2
    let f_same : MvPolynomial (Fin 2) ℝ :=
      ∑ q ∈ S_same,
        C (-sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2)) *
          (X 0) ^ q.1 * (X 1) ^ q.2
    C sgn * evenViroPoly m L = f_opp - f_same := by
  intro sgn S_opp S_same f_opp f_same
  unfold evenViroPoly
  rw [Finset.mul_sum]
  have hpart : evenSupport m = S_opp ∪ S_same := by
    ext q; simp only [S_opp, S_same, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      rw [evenEffSign_parity]
      split_ifs with h
      · exact Or.inr ⟨hq, rfl⟩
      · exact Or.inl ⟨hq, rfl⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj : Disjoint S_opp S_same := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S_opp, S_same, Finset.mem_filter] at h1 h2
    linarith [h1.2, h2.2]
  rw [hpart, Finset.sum_union hdisj, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← map_mul]; ring_nf
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← map_mul]
    have hc : -(C (-sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2)) :
        MvPolynomial (Fin 2) ℝ) =
        C (sgn * (evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2))) := by
      rw [← map_neg]; congr 1; ring
    rw [← hc]; ring

private lemma eval_intSum_hexLogMap (m i₀ j₀ : ℕ) (S : Finset (ℕ × ℕ)) (c_sign L α β : ℝ)
    (hS : ∀ q ∈ S, c_sign * evenEffSign i₀ j₀ q.1 q.2 = 1) :
    let σx : ℝ := (-1 : ℝ) ^ j₀
    let σy : ℝ := (-1 : ℝ) ^ i₀
    let sgn : ℝ := -(evenViroSign i₀ j₀ * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀))
    let fS : MvPolynomial (Fin 2) ℝ :=
      ∑ q ∈ S,
        C (c_sign * sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2)) *
          (X 0) ^ q.1 * (X 1) ^ q.2
    let p := hexLogMap σx σy L α β
    MvPolynomial.eval ![p.1, p.2] fS =
      Real.exp (L * hexQ α β) * ∑ q ∈ S, Real.exp (-L * evenEnergy m q α β) := by
  intro σx σy sgn fS p
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp only [map_mul, eval_C, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    p, hexLogMap, mul_pow, ← Real.exp_nat_mul]
  have hpow : σx ^ q.1 * σy ^ q.2 = (-1 : ℝ) ^ (j₀ * q.1 + i₀ * q.2) := by
    simp only [σx, σy, ← pow_mul, ← pow_add]
  have hcs : c_sign * sgn * evenViroSign q.1 q.2 * (-1 : ℝ) ^ (j₀ * q.1 + i₀ * q.2) = 1 := by
    have := hS q hq; unfold evenEffSign at this; dsimp only [sgn]; linarith
  have hexp :
      Real.exp (-L * evenQMod m q.1 q.2) *
        Real.exp ((q.1 : ℝ) * (L * (2 * α + β))) *
        Real.exp ((q.2 : ℝ) * (L * (α + 2 * β))) =
      Real.exp (L * hexQ α β) * Real.exp (-L * evenEnergy m q α β) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; unfold evenQMod evenEnergy
    linear_combination L * hexQ_complete_square (q.1 : ℝ) (q.2 : ℝ) α β
  calc c_sign * sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2) *
        (σx ^ q.1 * Real.exp ((q.1 : ℝ) * (L * (2 * α + β)))) *
        (σy ^ q.2 * Real.exp ((q.2 : ℝ) * (L * (α + 2 * β))))
      = (c_sign * sgn * evenViroSign q.1 q.2 * (σx ^ q.1 * σy ^ q.2)) *
        (Real.exp (-L * evenQMod m q.1 q.2) *
          Real.exp ((q.1 : ℝ) * (L * (2 * α + β))) *
          Real.exp ((q.2 : ℝ) * (L * (α + 2 * β)))) := by ring
    _ = 1 * (Real.exp (L * hexQ α β) * Real.exp (-L * evenEnergy m q α β)) := by
        rw [hpow, hcs, hexp]
    _ = Real.exp (L * hexQ α β) * Real.exp (-L * evenEnergy m q α β) := one_mul _

private lemma pderiv_intSum_hexLogMap (m i₀ j₀ : ℕ) (S : Finset (ℕ × ℕ))
    (c_sign L α β uA uB : ℝ)
    (hS : ∀ q ∈ S, c_sign * evenEffSign i₀ j₀ q.1 q.2 = 1) :
    let σx : ℝ := (-1 : ℝ) ^ j₀
    let σy : ℝ := (-1 : ℝ) ^ i₀
    let sgn : ℝ := -(evenViroSign i₀ j₀ * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀))
    let fS : MvPolynomial (Fin 2) ℝ :=
      ∑ q ∈ S,
        C (c_sign * sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2)) *
          (X 0) ^ q.1 * (X 1) ^ q.2
    let p := hexLogMap σx σy L α β
    MvPolynomial.eval ![p.1, p.2] (pderiv 0 fS) * (p.1 * (L * (2 * uA + uB))) +
    MvPolynomial.eval ![p.1, p.2] (pderiv 1 fS) * (p.2 * (L * (uA + 2 * uB))) =
      L * Real.exp (L * hexQ α β) *
        ∑ q ∈ S, hexInner (q.1 : ℝ) (q.2 : ℝ) uA uB * Real.exp (-L * evenEnergy m q α β) := by
  intro σx σy sgn fS p
  rw [map_sum, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  set c : ℝ := c_sign * sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2)
  have hd0 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 0 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) * p.1 =
      (q.1 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    have hx : MvPolynomial.eval ![p.1, p.2] (pderiv 0 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1)) * p.1 =
        (q.1 : ℝ) * p.1 ^ q.1 := by
      induction q.1 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          map_pow, pderiv_X_self, eval_X, map_one, Matrix.cons_val_zero]
        push_cast; have := congr_arg (· * p.1) ih; ring_nf at this ⊢; linarith
    have hy0 : MvPolynomial.eval ![p.1, p.2] (pderiv 0 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ q.2)) = 0 := by
      induction q.2 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, ih]; ring
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul, eval_C,
      map_add, map_mul, map_mul, hy0, mul_zero, zero_add]
    simp only [map_pow, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination c * p.2 ^ q.2 * hx
  have hd1 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 1 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) * p.2 =
      (q.2 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    have hy : MvPolynomial.eval ![p.1, p.2] (pderiv 1 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ q.2)) * p.2 =
        (q.2 : ℝ) * p.2 ^ q.2 := by
      induction q.2 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          map_pow, pderiv_X_self, eval_X, map_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        push_cast; have := congr_arg (· * p.2) ih; ring_nf at this ⊢; linarith
    have hx0 : MvPolynomial.eval ![p.1, p.2] (pderiv 1 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1)) = 0 := by
      induction q.1 with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, ih]; ring
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul, eval_C,
      map_add, map_mul, map_mul, hx0, mul_zero, add_zero]
    simp only [map_pow, eval_X, Matrix.cons_val_zero]
    linear_combination c * p.1 ^ q.1 * hy
  have hpow : σx ^ q.1 * σy ^ q.2 = (-1 : ℝ) ^ (j₀ * q.1 + i₀ * q.2) := by
    simp only [σx, σy, ← pow_mul, ← pow_add]
  have hcs : c_sign * sgn * evenViroSign q.1 q.2 * (-1 : ℝ) ^ (j₀ * q.1 + i₀ * q.2) = 1 := by
    have := hS q hq; unfold evenEffSign at this; dsimp only [sgn]; linarith
  have hmon : c * p.1 ^ q.1 * p.2 ^ q.2 =
      Real.exp (L * hexQ α β) * Real.exp (-L * evenEnergy m q α β) := by
    dsimp only [c, p, hexLogMap]; simp only [mul_pow, ← Real.exp_nat_mul]
    have hexp :
        Real.exp (-L * evenQMod m q.1 q.2) *
          Real.exp ((q.1 : ℝ) * (L * (2 * α + β))) *
          Real.exp ((q.2 : ℝ) * (L * (α + 2 * β))) =
        Real.exp (L * hexQ α β) * Real.exp (-L * evenEnergy m q α β) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; unfold evenQMod evenEnergy
      linear_combination L * hexQ_complete_square (q.1 : ℝ) (q.2 : ℝ) α β
    calc c_sign * sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2) *
          (σx ^ q.1 * Real.exp ((q.1 : ℝ) * (L * (2 * α + β)))) *
          (σy ^ q.2 * Real.exp ((q.2 : ℝ) * (L * (α + 2 * β))))
        = (c_sign * sgn * evenViroSign q.1 q.2 * (σx ^ q.1 * σy ^ q.2)) *
          (Real.exp (-L * evenQMod m q.1 q.2) *
            Real.exp ((q.1 : ℝ) * (L * (2 * α + β))) *
            Real.exp ((q.2 : ℝ) * (L * (α + 2 * β)))) := by ring
      _ = 1 * (Real.exp (L * hexQ α β) * Real.exp (-L * evenEnergy m q α β)) := by
          rw [hpow, hcs, hexp]
      _ = Real.exp (L * hexQ α β) * Real.exp (-L * evenEnergy m q α β) := one_mul _
  have h1 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 0 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) *
      (p.1 * (L * (2 * uA + uB))) =
      L * ((q.1 : ℝ) * (2 * uA + uB)) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    linear_combination (L * (2 * uA + uB)) * hd0
  have h2 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 1 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) *
      (p.2 * (L * (uA + 2 * uB))) =
      L * ((q.2 : ℝ) * (uA + 2 * uB)) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    linear_combination (L * (uA + 2 * uB)) * hd1
  rw [h1, h2, hmon]; unfold hexInner; ring

/-! ## 2. Rim Shift, Same-Parity Gap, and Center Separation -/

/-- Integer rim-shift vector `(da₀, db₀)` for an interior point `(i₀, j₀) ∈ hexInt m`. -/
noncomputable def rimDa (m i₀ j₀ : ℕ) : ℝ :=
  (if i₀ = 1 then (2 : ℝ) else 0) + (if j₀ = 1 then -1 else 0) +
    (if m - i₀ - j₀ = 1 then -1 else 0)

/-- Second coordinate `db₀` of the rim-shift vector. -/
noncomputable def rimDb (m i₀ j₀ : ℕ) : ℝ :=
  (if i₀ = 1 then (-1 : ℝ) else 0) + (if j₀ = 1 then 2 else 0) +
    (if m - i₀ - j₀ = 1 then -1 else 0)

/-- Shifted center first coordinate `cα = i₀ - rimDa / 8`. -/
noncomputable def intCenterA (m i₀ j₀ : ℕ) : ℝ := (i₀ : ℝ) - rimDa m i₀ j₀ / 8

/-- Shifted center second coordinate `cβ = j₀ - rimDb / 8`. -/
noncomputable def intCenterB (m i₀ j₀ : ℕ) : ℝ := (j₀ : ℝ) - rimDb m i₀ j₀ / 8

private lemma neg_hexInner_rimShift (m i₀ j₀ : ℕ) (da db : ℝ) :
    -hexInner da db (-rimDa m i₀ j₀ / 8) (-rimDb m i₀ j₀ / 8) =
      (3 / 8 : ℝ) * ((if i₀ = 1 then da else 0) + (if j₀ = 1 then db else 0) +
        (if m - i₀ - j₀ = 1 then -da - db else 0)) := by
  unfold hexInner rimDa rimDb
  split_ifs <;> ring

private lemma neg_hexInner_rimShift_same_nonneg {m i₀ j₀ : ℕ}
    (hp₀ : (i₀, j₀) ∈ hexInt m) {q : ℕ × ℕ} (hq : q ∈ evenSupport m)
    (hpar : (Even q.1 ↔ Even i₀) ∧ (Even q.2 ↔ Even j₀)) :
    0 ≤ -hexInner ((q.1 : ℝ) - (i₀ : ℝ)) ((q.2 : ℝ) - (j₀ : ℝ))
      (-rimDa m i₀ j₀ / 8) (-rimDb m i₀ j₀ / 8) := by
  rw [neg_hexInner_rimShift]
  rw [mem_hexInt] at hp₀
  rw [mem_evenSupport] at hq
  have h1 : 0 ≤ (if i₀ = 1 then (q.1 : ℝ) - (i₀ : ℝ) else 0) := by
    split_ifs with h
    · subst h
      have hodd : ¬ Even q.1 := by rw [hpar.1]; exact Nat.not_even_one
      have hge1 : 1 ≤ q.1 := by by_contra h0; exact hodd (by rw [show q.1 = 0 by omega]; exact ⟨0, rfl⟩)
      have : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hge1
      push_cast; linarith
    · exact le_rfl
  have h2 : 0 ≤ (if j₀ = 1 then (q.2 : ℝ) - (j₀ : ℝ) else 0) := by
    split_ifs with h
    · subst h
      have hodd : ¬ Even q.2 := by rw [hpar.2]; exact Nat.not_even_one
      have hge1 : 1 ≤ q.2 := by by_contra h0; exact hodd (by rw [show q.2 = 0 by omega]; exact ⟨0, rfl⟩)
      have : (1 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hge1
      push_cast; linarith
    · exact le_rfl
  have h3 : 0 ≤ (if m - i₀ - j₀ = 1 then -((q.1 : ℝ) - (i₀ : ℝ)) - ((q.2 : ℝ) - (j₀ : ℝ)) else 0) := by
    split_ifs with h
    · have hsum_le : q.1 + q.2 ≤ m - 1 := by
        by_contra hgt; push Not at hgt
        have hEq : q.1 + q.2 = m := by omega
        have hpar_sum : (q.1 + q.2) % 2 = (i₀ + j₀) % 2 := by
          simp only [Nat.even_iff] at hpar; omega
        omega
      have hcast : (q.1 : ℝ) + (q.2 : ℝ) ≤ (i₀ : ℝ) + (j₀ : ℝ) := by
        exact_mod_cast (show q.1 + q.2 ≤ i₀ + j₀ by omega)
      linarith
    · exact le_rfl
  linarith

/-- Same-quadrant interior centers are separated by `hexQ ≥ 4`. -/
lemma intCenter_same_parity_sep {m : ℕ} {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ hexInt m) (hp₂ : p₂ ∈ hexInt m) (hne : p₁ ≠ p₂)
    (hpar : (Even p₁.1 ↔ Even p₂.1) ∧ (Even p₁.2 ↔ Even p₂.2)) :
    (4 : ℝ) ≤ hexQ (intCenterA m p₂.1 p₂.2 - intCenterA m p₁.1 p₁.2)
      (intCenterB m p₂.1 p₂.2 - intCenterB m p₁.1 p₁.2) := by
  set da : ℤ := (p₂.1 : ℤ) - p₁.1
  set db : ℤ := (p₂.2 : ℤ) - p₁.2
  have hda_even : 2 ∣ da := by simp only [Nat.even_iff] at hpar; omega
  have hdb_even : 2 ∣ db := by simp only [Nat.even_iff] at hpar; omega
  rcases hda_even with ⟨a, ha⟩
  rcases hdb_even with ⟨b, hb⟩
  have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0; apply hne; ext <;> omega
  have hQ4 : (4 : ℝ) ≤ hexQ ((p₂.1 : ℝ) - p₁.1) ((p₂.2 : ℝ) - p₁.2) := by
    have h1 := hexQ_int_ge_one hne_ab
    have haR : (p₂.1 : ℝ) - p₁.1 = 2 * (a : ℝ) := by
      have h : ((da : ℤ) : ℝ) = ((2 * a : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) ha
      simpa [da] using h
    have hbR : (p₂.2 : ℝ) - p₁.2 = 2 * (b : ℝ) := by
      have h : ((db : ℤ) : ℝ) = ((2 * b : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hb
      simpa [db] using h
    rw [haR, hbR]; unfold hexQ at h1 ⊢; linarith
  have h1 := neg_hexInner_rimShift_same_nonneg hp₁ (hexInt_subset_evenSupport m hp₂)
    ⟨hpar.1.symm, hpar.2.symm⟩
  have h2 := neg_hexInner_rimShift_same_nonneg hp₂ (hexInt_subset_evenSupport m hp₁) hpar
  set δ₁a := -rimDa m p₁.1 p₁.2 / 8
  set δ₁b := -rimDb m p₁.1 p₁.2 / 8
  set δ₂a := -rimDa m p₂.1 p₂.2 / 8
  set δ₂b := -rimDb m p₂.1 p₂.2 / 8
  have hexp : hexQ (intCenterA m p₂.1 p₂.2 - intCenterA m p₁.1 p₁.2)
      (intCenterB m p₂.1 p₂.2 - intCenterB m p₁.1 p₁.2) =
      hexQ ((p₂.1 : ℝ) - p₁.1) ((p₂.2 : ℝ) - p₁.2) +
      (-hexInner ((p₂.1 : ℝ) - p₁.1) ((p₂.2 : ℝ) - p₁.2) δ₁a δ₁b) +
      (-hexInner ((p₁.1 : ℝ) - p₂.1) ((p₁.2 : ℝ) - p₂.2) δ₂a δ₂b) +
      hexQ (δ₂a - δ₁a) (δ₂b - δ₁b) := by
    unfold intCenterA intCenterB hexQ hexInner; dsimp only [δ₁a, δ₁b, δ₂a, δ₂b]; ring
  rw [hexp]
  linarith [hexQ_nonneg (δ₂a - δ₁a) (δ₂b - δ₁b)]

/-! ## 3. Three `S₃`-Reduced Polygon Lemmas and Unified Interior Four-Gap Theorem -/

/-- Class B (`i₀ = 1`, `j₀` even, `k₀ ≥ 2`) polygon bounds for `opp_gap` at `r = 2/5` and
`pos_gap` at `r = 24/25`. -/
private lemma classB_poly (p q : ℝ) (hpq : p ^ 2 - p * q + q ^ 2 = 3) :
    ((11 / 8 - (2 / 5) * p ≤ 785 / 1000) ∨ (1 - (2 / 5) * q ≤ 785 / 1000) ∨
     (1 - (2 / 5) * (-q) ≤ 785 / 1000) ∨ (11 / 8 - (2 / 5) * (p - q) ≤ 785 / 1000) ∨
     (7 / 8 - (2 / 5) * (-p) ≤ 785 / 1000) ∨ (23 / 8 - (2 / 5) * (-p + 2 * q) ≤ 785 / 1000)) ∧
    ((11 / 8 - (24 / 25) * p ≤ -(1 / 200)) ∨ (1 - (24 / 25) * q ≤ -(1 / 200)) ∨
     (1 - (24 / 25) * (-q) ≤ -(1 / 200)) ∨ (11 / 8 - (24 / 25) * (p - q) ≤ -(1 / 200)) ∨
     (7 / 8 - (24 / 25) * (-p) ≤ -(1 / 200)) ∨
     (23 / 8 - (24 / 25) * (-p + 2 * q) ≤ -(1 / 200))) := by
  constructor
  · by_contra h; push Not at h
    rcases h with ⟨h1, h2, h3, h4, h5, _⟩
    rcases le_or_gt 0 q with hq | hq
    · nlinarith
    · have : p ^ 2 - p * q + q ^ 2 = (p - q) ^ 2 + p * q := by ring
      nlinarith
  · by_contra h; push Not at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases le_or_gt q 0 with hq | hq
    · rcases le_or_gt 0 p with hp | hp
      · have : p ^ 2 - p * q + q ^ 2 = (p - q) ^ 2 + p * q := by ring
        nlinarith
      · nlinarith
    · rcases le_or_gt 0 p with hp | hp
      · rcases le_or_gt q p with hqp | hpq'
        · have : p ^ 2 - p * q + q ^ 2 = p ^ 2 - q * (p - q) := by ring
          nlinarith
        · have : p ^ 2 - p * q + q ^ 2 = q ^ 2 - p * (q - p) := by ring
          nlinarith
      · have : 4 * (p ^ 2 - p * q + q ^ 2) = (-p + 2 * q) ^ 2 + 3 * p ^ 2 := by ring
        nlinarith

/-- Class C (`i₀ = 1, j₀ = 1, k₀ ≥ 2`) polygon bounds for `opp_gap` at `r = 2/5` and
`pos_gap` at `r = 24/25`. -/
private lemma classC_poly (p q : ℝ) (hpq : p ^ 2 - p * q + q ^ 2 = 3) :
    ((11 / 8 - (2 / 5) * p ≤ 116 / 100) ∨ (11 / 8 - (2 / 5) * q ≤ 116 / 100) ∨
     (5 / 4 - (2 / 5) * (q - p) ≤ 116 / 100) ∨ (5 / 4 - (2 / 5) * (p - q) ≤ 116 / 100) ∨
     (5 / 2 - (2 / 5) * (-p - q) ≤ 116 / 100)) ∧
    ((11 / 8 - (24 / 25) * p ≤ -(1 / 200)) ∨ (11 / 8 - (24 / 25) * q ≤ -(1 / 200)) ∨
     (5 / 4 - (24 / 25) * (q - p) ≤ -(1 / 200)) ∨ (5 / 4 - (24 / 25) * (p - q) ≤ -(1 / 200)) ∨
     (5 / 2 - (24 / 25) * (-p - q) ≤ -(1 / 200))) := by
  constructor
  · by_contra h; push Not at h
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    have : 4 * (p ^ 2 - p * q + q ^ 2) = (p + q) ^ 2 + 3 * (p - q) ^ 2 := by ring
    nlinarith
  · by_contra h; push Not at h
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    have h4id : 4 * (p ^ 2 - p * q + q ^ 2) = (p + q) ^ 2 + 3 * (p - q) ^ 2 := by ring
    rcases le_or_gt (p + q) 0 with hsum | hsum
    · nlinarith
    · rcases le_or_gt 0 p with hp | hp <;> rcases le_or_gt 0 q with hq | hq
      · rcases le_or_gt q p with hqp | hpq'
        · have : p ^ 2 - p * q + q ^ 2 = p ^ 2 - q * (p - q) := by ring
          nlinarith
        · have : p ^ 2 - p * q + q ^ 2 = q ^ 2 - p * (q - p) := by ring
          nlinarith
      · have : p ^ 2 - p * q + q ^ 2 = (p - q) ^ 2 + p * q := by ring
        nlinarith
      · have : p ^ 2 - p * q + q ^ 2 = (p - q) ^ 2 + p * q := by ring
        nlinarith
      · linarith

/-- Helper: `E(q, c + r u) - E(p₀, c + r u) = C_q - r * ⟨q - p₀, u⟩_Q` where
`C_q = hexQ (q - p₀) - ⟨q - p₀, δ⟩_Q + evenBdyBump m q`. -/
private lemma interior_energy_diff {m i₀ j₀ : ℕ} (hp₀ : (i₀, j₀) ∈ hexInt m)
    (q : ℕ × ℕ) (r uA uB : ℝ) :
    let cα := intCenterA m i₀ j₀
    let cβ := intCenterB m i₀ j₀
    let δa := -rimDa m i₀ j₀ / 8
    let δb := -rimDb m i₀ j₀ / 8
    evenEnergy m q (cα + r * uA) (cβ + r * uB) -
      evenEnergy m (i₀, j₀) (cα + r * uA) (cβ + r * uB) =
      hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) -
        hexInner ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) δa δb +
        evenBdyBump m q.1 q.2 -
        r * hexInner ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) uA uB := by
  rw [mem_hexInt] at hp₀
  unfold evenEnergy intCenterA intCenterB hexQ hexInner
  rw [evenBdyBump_interior hp₀.1 hp₀.2.1 hp₀.2.2]
  ring

set_option maxHeartbeats 1600000 in
-- algebraic/analytic elaboration budget
/-- Unified four-gap lemma for any interior lattice point `(i₀, j₀) ∈ hexInt m` (even `m ≥ 4`)
and any unit `hexQ`-direction `(uA, uB)` (`hexQ uA uB = 1`):
1. `same_gap ≥ 4/25`: for `r ∈ [0, 24/25]` and `q ∈ S_same \ {(i₀, j₀)}`, `E(q) ≥ E(p₀) + 4/25`.
2. `neg_gap ≥ 3/40`: for `r ∈ [0, 2/5]` and `q ∈ S_opp`, `E(q) ≥ E(p₀) + 3/40`.
3. `pos_gap ≥ 1/200`: at `r = 24/25`, `∃ q* ∈ S_opp`, `E(q*) + 1/200 ≤ E(p₀)`.
4. `opp_gap ≥ 1/20`: for `r ∈ [2/5, 24/25]`, `∃ q* ∈ S_opp` such that every `q ∈ S_opp` with
   `hexInner (q - p₀) u < 1/10` satisfies `E(q) ≥ E(q*) + 1/20`. -/
lemma interior_four_gaps {m i₀ j₀ : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hp₀ : (i₀, j₀) ∈ hexInt m) {uA uB : ℝ} (hu : hexQ uA uB = 1) :
    let cα := intCenterA m i₀ j₀
    let cβ := intCenterB m i₀ j₀
    (∀ r ∈ Set.Icc (0 : ℝ) (24 / 25), ∀ q ∈ evenSupport m,
      evenEffSign i₀ j₀ q.1 q.2 = -1 → q ≠ (i₀, j₀) →
      evenEnergy m (i₀, j₀) (cα + r * uA) (cβ + r * uB) + 4 / 25 ≤
        evenEnergy m q (cα + r * uA) (cβ + r * uB)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) (2 / 5), ∀ q ∈ evenSupport m,
      evenEffSign i₀ j₀ q.1 q.2 = 1 →
      evenEnergy m (i₀, j₀) (cα + r * uA) (cβ + r * uB) + 3 / 40 ≤
        evenEnergy m q (cα + r * uA) (cβ + r * uB)) ∧
    (∃ qs ∈ evenSupport m, evenEffSign i₀ j₀ qs.1 qs.2 = 1 ∧
      evenEnergy m qs (cα + (24 / 25) * uA) (cβ + (24 / 25) * uB) + 1 / 200 ≤
        evenEnergy m (i₀, j₀) (cα + (24 / 25) * uA) (cβ + (24 / 25) * uB)) ∧
    (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25),
      ∃ qs ∈ evenSupport m, evenEffSign i₀ j₀ qs.1 qs.2 = 1 ∧
        ∀ q ∈ evenSupport m, evenEffSign i₀ j₀ q.1 q.2 = 1 →
          hexInner ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) uA uB < 1 / 10 →
          evenEnergy m qs (cα + r * uA) (cβ + r * uB) + 1 / 20 ≤
            evenEnergy m q (cα + r * uA) (cβ + r * uB)) := by
  intro cα cβ
  have hp₀' := mem_hexInt.mp hp₀
  -- Gap 1: `same_gap ≥ 4/25` (uniform, zero casework!).
  have hGap1 : ∀ r ∈ Set.Icc (0 : ℝ) (24 / 25), ∀ q ∈ evenSupport m,
      evenEffSign i₀ j₀ q.1 q.2 = -1 → q ≠ (i₀, j₀) →
      evenEnergy m (i₀, j₀) (cα + r * uA) (cβ + r * uB) + 4 / 25 ≤
        evenEnergy m q (cα + r * uA) (cβ + r * uB) := by
    intro r hr q hq hq_sign hq_ne
    have hpar : (Even q.1 ↔ Even i₀) ∧ (Even q.2 ↔ Even j₀) := by
      rw [evenEffSign_parity] at hq_sign
      split_ifs at hq_sign with h
      · exact h
      · norm_num at hq_sign
    have hdiff := interior_energy_diff hp₀ q r uA uB
    have hshift_nn := neg_hexInner_rimShift_same_nonneg hp₀ hq hpar
    set da : ℤ := (q.1 : ℤ) - i₀
    set db : ℤ := (q.2 : ℤ) - j₀
    have hda_even : 2 ∣ da := by simp only [Nat.even_iff] at hpar; omega
    have hdb_even : 2 ∣ db := by simp only [Nat.even_iff] at hpar; omega
    rcases hda_even with ⟨a, ha⟩; rcases hdb_even with ⟨b, hb⟩
    have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0; push Not at h0; apply hq_ne; ext <;> omega
    have hQ4 : (4 : ℝ) ≤ hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) := by
      have h1 := hexQ_int_ge_one hne_ab
      have haR : (q.1 : ℝ) - i₀ = 2 * (a : ℝ) := by
        have h : ((da : ℤ) : ℝ) = ((2 * a : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) ha
        simpa [da] using h
      have hbR : (q.2 : ℝ) - j₀ = 2 * (b : ℝ) := by
        have h : ((db : ℤ) : ℝ) = ((2 * b : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hb
        simpa [db] using h
      rw [haR, hbR]; unfold hexQ at h1 ⊢; linarith
    have hcs := abs_hexInner_le_two_mul_sqrt ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) uA uB
    rw [hu, mul_one] at hcs
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt hQ4
    have hsq := Real.sq_sqrt (hexQ_nonneg ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀))
    have hIn_le : hexInner ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) uA uB ≤
        2 * Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) := (le_abs_self _).trans hcs
    have hlb : (4 / 25 : ℝ) ≤ hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) -
        r * hexInner ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) uA uB := by
      nlinarith [hr.1, hr.2]
    linarith [evenBdyBump_nonneg m q.1 q.2]
  -- Core constant `C(q) = hexQ(q - p₀) - ⟨q - p₀, δ⟩_Q + bump(q)` lower bound:
  -- In general `C(q) ≥ 7/8` (and `≥ 1` if 0 rims, `≥ 5/4` if 2 rims).
  have hC_ge_78 : ∀ q ∈ evenSupport m, q ≠ (i₀, j₀) →
      (7 / 8 : ℝ) ≤ hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) -
        hexInner ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) (-rimDa m i₀ j₀ / 8) (-rimDb m i₀ j₀ / 8) +
        evenBdyBump m q.1 q.2 := by
    intro q hq hq_ne
    rw [sub_eq_add_neg (hexQ _ _), neg_hexInner_rimShift]
    have hq' := mem_evenSupport.mp hq
    set da : ℤ := (q.1 : ℤ) - i₀
    set db : ℤ := (q.2 : ℤ) - j₀
    have hneZ : da ≠ 0 ∨ db ≠ 0 := by by_contra h0; push Not at h0; apply hq_ne; ext <;> omega
    have hQ1 : (1 : ℝ) ≤ hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) := by
      simpa [da, db] using hexQ_int_ge_one hneZ
    have h1 : (if i₀ = 1 then (q.1 : ℝ) - i₀ else 0) ≥ -1 := by
      split_ifs with h; · subst h; push_cast; linarith [Nat.cast_nonneg (α := ℝ) q.1]
      · norm_num
    have h2 : (if j₀ = 1 then (q.2 : ℝ) - j₀ else 0) ≥ -1 := by
      split_ifs with h; · subst h; push_cast; linarith [Nat.cast_nonneg (α := ℝ) q.2]
      · norm_num
    have h3 : (if m - i₀ - j₀ = 1 then -((q.1 : ℝ) - i₀) - ((q.2 : ℝ) - j₀) else 0) ≥ -1 := by
      split_ifs with h
      · have : (q.1 : ℝ) + (q.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hq'.1
        have : (i₀ : ℝ) + (j₀ : ℝ) = (m : ℝ) - 1 := by
          have : i₀ + j₀ + 1 = m := by omega
          have : (i₀ : ℝ) + (j₀ : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
          linarith
        linarith
      · norm_num
    by_cases hQgt1 : (1 : ℤ) < da ^ 2 + db ^ 2 + da * db
    · have hQ3 : (3 : ℝ) ≤ hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) := by
        simpa [da, db] using hexQ_int_ge_three hQgt1
      linarith [evenBdyBump_nonneg m q.1 q.2]
    · -- `hexQ da db = 1`, so at most ONE of `da, db, -da - db` is `-1`!
      have hQeq1 : da ^ 2 + db ^ 2 + da * db = 1 := by
        have : (1 : ℤ) ≤ da ^ 2 + db ^ 2 + da * db := by
          have h1 := hexQ_int_ge_one hneZ; unfold hexQ at h1; exact_mod_cast h1
        omega
      -- If `da = -1`, then `db ∈ {0, 1}` so `db ≥ 0` and `-da - db ≥ 0`!
      have hsum_neg : (if i₀ = 1 then (q.1 : ℝ) - i₀ else 0) +
          (if j₀ = 1 then (q.2 : ℝ) - j₀ else 0) +
          (if m - i₀ - j₀ = 1 then -((q.1 : ℝ) - i₀) - ((q.2 : ℝ) - j₀) else 0) < 0 →
          evenBdyBump m q.1 q.2 = 1 / 4 ∧
          -1 ≤ (if i₀ = 1 then (q.1 : ℝ) - i₀ else 0) +
            (if j₀ = 1 then (q.2 : ℝ) - j₀ else 0) +
            (if m - i₀ - j₀ = 1 then -((q.1 : ℝ) - i₀) - ((q.2 : ℝ) - j₀) else 0) := by
        intro hneg
        have hda_bd : -1 ≤ da ∧ da ≤ 1 := by constructor <;> nlinarith [sq_nonneg (da + 2 * db)]
        have hda_c : da = -1 ∨ da = 0 ∨ da = 1 := by omega
        have hdb_bd : -1 ≤ db ∧ db ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * da + db)]
        have hdb_c : db = -1 ∨ db = 0 ∨ db = 1 := by omega
        have hdaR : (q.1 : ℝ) - i₀ = (da : ℝ) := by simp [da]
        have hdbR : (q.2 : ℝ) - j₀ = (db : ℝ) := by simp [db]
        rw [hdaR, hdbR] at hneg ⊢
        rcases hda_c with ha | ha | ha <;> rcases hdb_c with hb | hb | hb
        · exfalso; rw [ha, hb] at hQeq1; norm_num at hQeq1
        · -- `da = -1, db = 0`, so `i₀ = 1` must hold (else sum ≥ 0), giving `q.1 = 0`.
          have hi1 : i₀ = 1 := by
            by_contra hni; simp only [ha, hb, ite_eq_right hni] at hneg
            split_ifs at hneg <;> norm_num at hneg
          have hq10 : q.1 = 0 := by omega
          refine ⟨by unfold evenBdyBump; rw [ite_eq_left (Or.inl hq10)], ?_⟩
          simp only [ha, hb]; split_ifs <;> norm_num
        · -- `da = -1, db = 1`, so `i₀ = 1` must hold, giving `q.1 = 0`.
          have hi1 : i₀ = 1 := by
            by_contra hni; simp only [ha, hb, ite_eq_right hni] at hneg
            split_ifs at hneg <;> norm_num at hneg
          have hq10 : q.1 = 0 := by omega
          refine ⟨by unfold evenBdyBump; rw [ite_eq_left (Or.inl hq10)], ?_⟩
          simp only [ha, hb]; split_ifs <;> norm_num
        · -- `da = 0, db = -1`, so `j₀ = 1` must hold, giving `q.2 = 0`.
          have hj1 : j₀ = 1 := by
            by_contra hnj; simp only [ha, hb, ite_eq_right hnj] at hneg
            split_ifs at hneg <;> norm_num at hneg
          have hq20 : q.2 = 0 := by omega
          refine ⟨by unfold evenBdyBump; rw [ite_eq_left (Or.inr (Or.inl hq20))], ?_⟩
          simp only [ha, hb]; split_ifs <;> norm_num
        · exfalso; rw [ha, hb] at hQeq1; norm_num at hQeq1
        · -- `da = 0, db = 1`, so `m - i₀ - j₀ = 1` must hold, giving `q.1 + q.2 = m`.
          have hk1 : m - i₀ - j₀ = 1 := by
            by_contra hnk; simp only [ha, hb, ite_eq_right hnk] at hneg
            split_ifs at hneg <;> norm_num at hneg
          have hq12m : q.1 + q.2 = m := by omega
          refine ⟨by unfold evenBdyBump; rw [ite_eq_left (Or.inr (Or.inr hq12m))], ?_⟩
          simp only [ha, hb]; split_ifs <;> norm_num
        · -- `da = 1, db = -1`, so `j₀ = 1` must hold, giving `q.2 = 0`.
          have hj1 : j₀ = 1 := by
            by_contra hnj; simp only [ha, hb, ite_eq_right hnj] at hneg
            split_ifs at hneg <;> norm_num at hneg
          have hq20 : q.2 = 0 := by omega
          refine ⟨by unfold evenBdyBump; rw [ite_eq_left (Or.inr (Or.inl hq20))], ?_⟩
          simp only [ha, hb]; split_ifs <;> norm_num
        · -- `da = 1, db = 0`, so `m - i₀ - j₀ = 1` must hold, giving `q.1 + q.2 = m`.
          have hk1 : m - i₀ - j₀ = 1 := by
            by_contra hnk; simp only [ha, hb, ite_eq_right hnk] at hneg
            split_ifs at hneg <;> norm_num at hneg
          have hq12m : q.1 + q.2 = m := by omega
          refine ⟨by unfold evenBdyBump; rw [ite_eq_left (Or.inr (Or.inr hq12m))], ?_⟩
          simp only [ha, hb]; split_ifs <;> norm_num
        · exfalso; rw [ha, hb] at hQeq1; norm_num at hQeq1
      rcases lt_or_ge ((if i₀ = 1 then (q.1 : ℝ) - i₀ else 0) +
          (if j₀ = 1 then (q.2 : ℝ) - j₀ else 0) +
          (if m - i₀ - j₀ = 1 then -((q.1 : ℝ) - i₀) - ((q.2 : ℝ) - j₀) else 0)) 0 with hneg | hnn
      · obtain ⟨hbump, hge⟩ := hsum_neg hneg
        rw [hbump]; linarith
      · linarith [evenBdyBump_nonneg m q.1 q.2]
  -- Gap 2: `neg_gap ≥ 3/40` on `r ∈ [0, 2/5]` follows immediately from `hC_ge_78`!
  have hGap2 : ∀ r ∈ Set.Icc (0 : ℝ) (2 / 5), ∀ q ∈ evenSupport m,
      evenEffSign i₀ j₀ q.1 q.2 = 1 →
      evenEnergy m (i₀, j₀) (cα + r * uA) (cβ + r * uB) + 3 / 40 ≤
        evenEnergy m q (cα + r * uA) (cβ + r * uB) := by
    intro r hr q hq hq1
    have hq_ne : q ≠ (i₀, j₀) := by
      intro h0; subst h0; rw [evenEffSign_parity, ite_eq_left ⟨Iff.rfl, Iff.rfl⟩] at hq1; norm_num at hq1
    have hdiff := interior_energy_diff hp₀ q r uA uB
    have hC := hC_ge_78 q hq hq_ne
    have hcs := abs_hexInner_le_two_mul_sqrt ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) uA uB
    rw [hu, mul_one] at hcs
    have hIn_le : hexInner ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) uA uB ≤
        2 * Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) := (le_abs_self _).trans hcs
    set da : ℤ := (q.1 : ℤ) - i₀
    set db : ℤ := (q.2 : ℤ) - j₀
    have hneZ : da ≠ 0 ∨ db ≠ 0 := by by_contra h0; push Not at h0; apply hq_ne; ext <;> omega
    by_cases hQgt1 : (1 : ℤ) < da ^ 2 + db ^ 2 + da * db
    · have hQ3 : (3 : ℝ) ≤ hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) := by
        simpa [da, db] using hexQ_int_ge_three hQgt1
      have hsq := Real.sq_sqrt (hexQ_nonneg ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀))
      have hsqrt_nn : 0 ≤ Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) := Real.sqrt_nonneg _
      have hshift_lb : -(9 / 8 : ℝ) ≤ -hexInner ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)
          (-rimDa m i₀ j₀ / 8) (-rimDb m i₀ j₀ / 8) := by
        rw [neg_hexInner_rimShift]
        have h1 : -1 ≤ (if i₀ = 1 then (q.1 : ℝ) - i₀ else 0) := by
          split_ifs with h; · subst h; push_cast; linarith [Nat.cast_nonneg (α := ℝ) q.1]
          · norm_num
        have h2 : -1 ≤ (if j₀ = 1 then (q.2 : ℝ) - j₀ else 0) := by
          split_ifs with h; · subst h; push_cast; linarith [Nat.cast_nonneg (α := ℝ) q.2]
          · norm_num
        have h3 : -1 ≤ (if m - i₀ - j₀ = 1 then -((q.1 : ℝ) - i₀) - ((q.2 : ℝ) - j₀) else 0) := by
          split_ifs with h
          · have : (q.1 : ℝ) + (q.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_evenSupport.mp hq).1
            have : (i₀ : ℝ) + (j₀ : ℝ) = (m : ℝ) - 1 := by
              have : i₀ + j₀ + 1 = m := by omega
              have : (i₀ : ℝ) + (j₀ : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
              linarith
            linarith
          · norm_num
        linarith
      have hq_quad : (3 / 40 : ℝ) ≤ hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) - 9 / 8 -
          (4 / 5) * Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) := by
        nlinarith [sq_nonneg (Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) - 17 / 10)]
      nlinarith [hr.1, hr.2, evenBdyBump_nonneg m q.1 q.2]
    · have hQeq1 : hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) = 1 := by
        have h1 : (1 : ℤ) ≤ da ^ 2 + db ^ 2 + da * db := by
          have h := hexQ_int_ge_one hneZ; unfold hexQ at h; exact_mod_cast h
        have h1eq : da ^ 2 + db ^ 2 + da * db = 1 := by omega
        have : hexQ (da : ℝ) (db : ℝ) = 1 := by unfold hexQ; exact_mod_cast h1eq
        simpa [da, db] using this
      rw [hQeq1, Real.sqrt_one, mul_one] at hIn_le
      nlinarith [hr.1, hr.2]
  -- Gaps 3 and 4 (`pos_gap` at `24/25` and `opp_gap` on `[2/5, 24/25]`):
  -- We prove a single `S₃`-invariant statement for `(i₀, j₀)` and `(uA, uB)`:
  --   `∃ qs ∈ S_opp, E(qs, 24/25) + 1/200 ≤ E(p₀, 24/25)` AND
  --   `∀ r ∈ [2/5, 24/25], ∃ qs ∈ S_opp, ∀ q ∈ S_opp, In(q-p₀, u) < 1/10 → E(qs, r) + 1/20 ≤ E(q, r)`.
  -- Canonical Class A (`i₀ ≥ 2, j₀ ≥ 2, k₀ ≥ 2`), Class B (`i₀ = 1, Even j₀, k₀ ≥ 2`),
  -- Class C (`i₀ = 1, j₀ = 1, k₀ ≥ 2`) proofs via `p = 2 uA + uB`, `q = uA + 2 uB` (`p² - pq + q² = 3`).
  have hGaps34_gen : ∀ (a₀ b₀ : ℕ) (va vb : ℝ), (a₀, b₀) ∈ hexInt m → hexQ va vb = 1 →
      (∃ qs ∈ evenSupport m, evenEffSign a₀ b₀ qs.1 qs.2 = 1 ∧
        evenEnergy m qs (intCenterA m a₀ b₀ + (24 / 25) * va)
          (intCenterB m a₀ b₀ + (24 / 25) * vb) + 1 / 200 ≤
        evenEnergy m (a₀, b₀) (intCenterA m a₀ b₀ + (24 / 25) * va)
          (intCenterB m a₀ b₀ + (24 / 25) * vb)) ∧
      (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25),
        ∃ qs ∈ evenSupport m, evenEffSign a₀ b₀ qs.1 qs.2 = 1 ∧
          ∀ q ∈ evenSupport m, evenEffSign a₀ b₀ q.1 q.2 = 1 →
            hexInner ((q.1 : ℝ) - a₀) ((q.2 : ℝ) - b₀) va vb < 1 / 10 →
            evenEnergy m qs (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb) + 1 / 20 ≤
              evenEnergy m q (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb)) := by
    -- Helper: `S₃` swap `(a, b) ↦ (b, a)` and cycle `(a, b) ↦ (b, m - a - b)`.
    have hClassA : ∀ (a₀ b₀ : ℕ) (va vb : ℝ), (a₀, b₀) ∈ hexInt m → hexQ va vb = 1 →
        2 ≤ a₀ → 2 ≤ b₀ → 2 ≤ m - a₀ - b₀ →
        (∃ qs ∈ evenSupport m, evenEffSign a₀ b₀ qs.1 qs.2 = 1 ∧
          evenEnergy m qs (intCenterA m a₀ b₀ + (24 / 25) * va)
            (intCenterB m a₀ b₀ + (24 / 25) * vb) + 1 / 200 ≤
          evenEnergy m (a₀, b₀) (intCenterA m a₀ b₀ + (24 / 25) * va)
            (intCenterB m a₀ b₀ + (24 / 25) * vb)) ∧
        (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25),
          ∃ qs ∈ evenSupport m, evenEffSign a₀ b₀ qs.1 qs.2 = 1 ∧
            ∀ q ∈ evenSupport m, evenEffSign a₀ b₀ q.1 q.2 = 1 →
              hexInner ((q.1 : ℝ) - a₀) ((q.2 : ℝ) - b₀) va vb < 1 / 10 →
              evenEnergy m qs (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb) + 1 / 20 ≤
                evenEnergy m q (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb)) := by
      intro a₀ b₀ va vb hab hv ha2 hb2 hk2
      have hrim : rimDa m a₀ b₀ = 0 ∧ rimDb m a₀ b₀ = 0 := by
        unfold rimDa rimDb; split_ifs <;> first | omega | norm_num
      set p := 2 * va + vb; set qv := va + 2 * vb
      have hpq : p ^ 2 - p * qv + qv ^ 2 = 3 := by
        unfold hexQ at hv; dsimp only [p, qv]; linear_combination 3 * hv
      have hmax : (17 / 10 : ℝ) ≤ p ∨ (17 / 10 : ℝ) ≤ -p ∨ (17 / 10 : ℝ) ≤ qv ∨
          (17 / 10 : ℝ) ≤ -qv ∨ (17 / 10 : ℝ) ≤ p - qv ∨ (17 / 10 : ℝ) ≤ qv - p := by
        by_contra h; push Not at h
        rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
        have : 4 * (p ^ 2 - p * qv + qv ^ 2) = (p + qv) ^ 2 + 3 * (p - qv) ^ 2 := by ring
        rcases le_or_gt (p * qv) 0 with hle | hgt
        · have : p ^ 2 - p * qv + qv ^ 2 = (p - qv) ^ 2 + p * qv := by ring
          nlinarith
        · rcases le_or_gt 0 p with hp | hp
          · have hq : 0 < qv := by nlinarith
            rcases le_or_gt qv p with hqp | hqp
            · have : p ^ 2 - p * qv + qv ^ 2 = p ^ 2 - qv * (p - qv) := by ring
              nlinarith
            · have : p ^ 2 - p * qv + qv ^ 2 = qv ^ 2 - p * (qv - p) := by ring
              nlinarith
          · have hq : qv < 0 := by nlinarith
            rcases le_or_gt p qv with hqp | hqp
            · have : p ^ 2 - p * qv + qv ^ 2 = p ^ 2 - (-qv) * (qv - p) := by ring
              nlinarith
            · have : p ^ 2 - p * qv + qv ^ 2 = qv ^ 2 - (-p) * (p - qv) := by ring
              nlinarith
      have hnbr_ok : ∀ (da db : ℤ),
          ((da = 1 ∧ db = 0) ∨ (da = -1 ∧ db = 0) ∨ (da = 0 ∧ db = 1) ∨
           (da = 0 ∧ db = -1) ∨ (da = 1 ∧ db = -1) ∨ (da = -1 ∧ db = 1)) →
          (17 / 10 : ℝ) ≤ hexInner (da : ℝ) (db : ℝ) va vb →
          let qs : ℕ × ℕ := ((a₀ + da).toNat, (b₀ + db).toNat)
          qs ∈ evenSupport m ∧ evenEffSign a₀ b₀ qs.1 qs.2 = 1 ∧
            (evenEnergy m qs (intCenterA m a₀ b₀ + (24 / 25) * va)
              (intCenterB m a₀ b₀ + (24 / 25) * vb) + 1 / 200 ≤
            evenEnergy m (a₀, b₀) (intCenterA m a₀ b₀ + (24 / 25) * va)
              (intCenterB m a₀ b₀ + (24 / 25) * vb)) ∧
            (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25), ∀ q ∈ evenSupport m,
              evenEffSign a₀ b₀ q.1 q.2 = 1 →
              hexInner ((q.1 : ℝ) - a₀) ((q.2 : ℝ) - b₀) va vb < 1 / 10 →
              evenEnergy m qs (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb) + 1 / 20 ≤
                evenEnergy m q (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb)) := by
        intro da db hd hIn qs
        have hqs_int : qs ∈ hexInt m := by
          rw [mem_hexInt]
          rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            dsimp [qs] <;> omega
        have hqs_mem : qs ∈ evenSupport m := hexInt_subset_evenSupport m hqs_int
        have hqs_eqZ : (qs.1 : ℤ) - a₀ = da ∧ (qs.2 : ℤ) - b₀ = db := by
          rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by dsimp [qs]; omega, by dsimp [qs]; omega⟩
        have hqs_eq : (qs.1 : ℝ) - a₀ = (da : ℝ) ∧ (qs.2 : ℝ) - b₀ = (db : ℝ) :=
          ⟨by exact_mod_cast hqs_eqZ.1, by exact_mod_cast hqs_eqZ.2⟩
        have hqs_sign : evenEffSign a₀ b₀ qs.1 qs.2 = 1 := by
          rw [evenEffSign_parity, ite_eq_right]
          rintro ⟨h1, h2⟩; simp only [Nat.even_iff] at h1 h2
          rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            dsimp [qs] at h1 h2 <;> omega
        have hqs_bump : evenBdyBump m qs.1 qs.2 = 0 := by
          have := mem_hexInt.mp hqs_int; exact evenBdyBump_interior this.1 this.2.1 this.2.2
        have hqs_Q : hexQ (da : ℝ) (db : ℝ) = 1 := by
          rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            (unfold hexQ; norm_num)
        refine ⟨hqs_mem, hqs_sign, ?_, ?_⟩
        · have hd1 := interior_energy_diff hab qs (24 / 25) va vb
          rw [hrim.1, hrim.2, hqs_eq.1, hqs_eq.2, hqs_Q, hqs_bump] at hd1
          simp only [neg_zero, zero_div] at hd1
          have h0_1 : hexInner (da : ℝ) (db : ℝ) 0 0 = 0 := by unfold hexInner; ring
          rw [h0_1] at hd1
          linarith
        · intro r hr q hq hq1 hIn_q
          have hd1 := interior_energy_diff hab qs r va vb
          have hd2 := interior_energy_diff hab q r va vb
          have hq_ne : q ≠ (a₀, b₀) := by
            intro h0; subst h0; rw [evenEffSign_parity, ite_eq_left ⟨Iff.rfl, Iff.rfl⟩] at hq1; norm_num at hq1
          have hqQ : (1 : ℝ) ≤ hexQ ((q.1 : ℝ) - a₀) ((q.2 : ℝ) - b₀) := by
            have hneZ : (q.1 : ℤ) - a₀ ≠ 0 ∨ (q.2 : ℤ) - b₀ ≠ 0 := by
              by_contra h0; push Not at h0; apply hq_ne; ext <;> omega
            simpa using hexQ_int_ge_one hneZ
          rw [hrim.1, hrim.2, hqs_eq.1, hqs_eq.2, hqs_Q, hqs_bump] at hd1
          rw [hrim.1, hrim.2] at hd2
          simp only [neg_zero, zero_div] at hd1 hd2
          have h0_1 : hexInner (da : ℝ) (db : ℝ) 0 0 = 0 := by unfold hexInner; ring
          have h0_2 : hexInner ((q.1 : ℝ) - a₀) ((q.2 : ℝ) - b₀) 0 0 = 0 := by unfold hexInner; ring
          rw [h0_1] at hd1; rw [h0_2] at hd2
          nlinarith [hr.1, evenBdyBump_nonneg m q.1 q.2]
      rcases hmax with h | h | h | h | h | h
      · obtain ⟨hm1, hs1, h3, h4⟩ := hnbr_ok 1 0 (Or.inl ⟨rfl, rfl⟩) (by unfold hexInner; dsimp [p] at h; linarith)
        exact ⟨⟨_, hm1, hs1, h3⟩, fun r hr ↦ ⟨_, hm1, hs1, h4 r hr⟩⟩
      · obtain ⟨hm1, hs1, h3, h4⟩ := hnbr_ok (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by unfold hexInner; dsimp [p] at h; linarith)
        exact ⟨⟨_, hm1, hs1, h3⟩, fun r hr ↦ ⟨_, hm1, hs1, h4 r hr⟩⟩
      · obtain ⟨hm1, hs1, h3, h4⟩ := hnbr_ok 0 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by unfold hexInner; dsimp [qv] at h; linarith)
        exact ⟨⟨_, hm1, hs1, h3⟩, fun r hr ↦ ⟨_, hm1, hs1, h4 r hr⟩⟩
      · obtain ⟨hm1, hs1, h3, h4⟩ := hnbr_ok 0 (-1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by unfold hexInner; dsimp [qv] at h; linarith)
        exact ⟨⟨_, hm1, hs1, h3⟩, fun r hr ↦ ⟨_, hm1, hs1, h4 r hr⟩⟩
      · obtain ⟨hm1, hs1, h3, h4⟩ := hnbr_ok 1 (-1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (by unfold hexInner; dsimp [p, qv] at h; linarith)
        exact ⟨⟨_, hm1, hs1, h3⟩, fun r hr ↦ ⟨_, hm1, hs1, h4 r hr⟩⟩
      · obtain ⟨hm1, hs1, h3, h4⟩ := hnbr_ok (-1) 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) (by unfold hexInner; dsimp [p, qv] at h; linarith)
        exact ⟨⟨_, hm1, hs1, h3⟩, fun r hr ↦ ⟨_, hm1, hs1, h4 r hr⟩⟩
    -- Class B (`a₀ = 1`, `Even b₀`, `2 ≤ m - 1 - b₀`).
    have hClassB : ∀ (b₀ : ℕ) (va vb : ℝ), (1, b₀) ∈ hexInt m → hexQ va vb = 1 →
        Even b₀ → 2 ≤ m - 1 - b₀ →
        (∃ qs ∈ evenSupport m, evenEffSign 1 b₀ qs.1 qs.2 = 1 ∧
          evenEnergy m qs (intCenterA m 1 b₀ + (24 / 25) * va)
            (intCenterB m 1 b₀ + (24 / 25) * vb) + 1 / 200 ≤
          evenEnergy m (1, b₀) (intCenterA m 1 b₀ + (24 / 25) * va)
            (intCenterB m 1 b₀ + (24 / 25) * vb)) ∧
        (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25),
          ∃ qs ∈ evenSupport m, evenEffSign 1 b₀ qs.1 qs.2 = 1 ∧
            ∀ q ∈ evenSupport m, evenEffSign 1 b₀ q.1 q.2 = 1 →
              hexInner ((q.1 : ℝ) - 1) ((q.2 : ℝ) - b₀) va vb < 1 / 10 →
              evenEnergy m qs (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) + 1 / 20 ≤
                evenEnergy m q (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb)) := by
      intro b₀ va vb hab hv hb_even hk2
      have hab' := mem_hexInt.mp hab
      have hb2 : 2 ≤ b₀ := by rcases hb_even with ⟨t, ht⟩; omega
      have hrim : rimDa m 1 b₀ = 2 ∧ rimDb m 1 b₀ = -1 := by
        unfold rimDa rimDb; split_ifs <;> first | omega | norm_num
      set p := 2 * va + vb; set qv := va + 2 * vb
      have hpq : p ^ 2 - p * qv + qv ^ 2 = 3 := by
        unfold hexQ at hv; dsimp only [p, qv]; linear_combination 3 * hv
      obtain ⟨hopp_poly, hpos_poly⟩ := classB_poly p qv hpq
      -- The 6 guaranteed `S_opp` neighbors of `(1, b₀)`:
      -- `(2, b₀)`, `(1, b₀+1)`, `(1, b₀-1)`, `(2, b₀-1)`, `(0, b₀)`, `(0, b₀+2)`.
      have h6_mem :
          ((2, b₀) ∈ evenSupport m ∧ evenEffSign 1 b₀ 2 b₀ = 1) ∧
          ((1, b₀ + 1) ∈ evenSupport m ∧ evenEffSign 1 b₀ 1 (b₀ + 1) = 1) ∧
          ((1, b₀ - 1) ∈ evenSupport m ∧ evenEffSign 1 b₀ 1 (b₀ - 1) = 1) ∧
          ((2, b₀ - 1) ∈ evenSupport m ∧ evenEffSign 1 b₀ 2 (b₀ - 1) = 1) ∧
          ((0, b₀) ∈ evenSupport m ∧ evenEffSign 1 b₀ 0 b₀ = 1) ∧
          ((0, b₀ + 2) ∈ evenSupport m ∧ evenEffSign 1 b₀ 0 (b₀ + 2) = 1) := by
        refine ⟨⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨by omega, by omega, by omega⟩), ?_⟩,
          ⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨by omega, by omega, by omega⟩), ?_⟩,
          ⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨by omega, by omega, by omega⟩), ?_⟩,
          ⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨by omega, by omega, by omega⟩), ?_⟩,
          ⟨mem_evenSupport.mpr ⟨by omega, fun _ ↦ hb_even, fun h ↦ by omega, fun h ↦ by omega⟩, ?_⟩,
          ⟨mem_evenSupport.mpr ⟨by omega, fun _ ↦ hb_even.add even_two, fun h ↦ by omega, fun h ↦ by omega⟩, ?_⟩⟩
        all_goals (rw [evenEffSign_parity, ite_eq_right]; rintro ⟨h1, h2⟩; first | (simp [Nat.even_iff] at h1; done) | (simp [Nat.even_iff] at h2; done) | (simp only [Nat.even_iff] at h1 h2; omega))
      have h6_E : ∀ r : ℝ,
          (evenEnergy m (2, b₀) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) -
            evenEnergy m (1, b₀) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) = 11 / 8 - r * p) ∧
          (evenEnergy m (1, b₀ + 1) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) -
            evenEnergy m (1, b₀) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) = 1 - r * qv) ∧
          (evenEnergy m (1, b₀ - 1) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) -
            evenEnergy m (1, b₀) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) = 1 - r * (-qv)) ∧
          (evenEnergy m (2, b₀ - 1) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) -
            evenEnergy m (1, b₀) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) = 11 / 8 - r * (p - qv)) ∧
          (evenEnergy m (0, b₀) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) -
            evenEnergy m (1, b₀) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) = 7 / 8 - r * (-p)) ∧
          (evenEnergy m (0, b₀ + 2) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) -
            evenEnergy m (1, b₀) (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) = 23 / 8 - r * (-p + 2 * qv)) := by
        intro r
        have hsub : ((b₀ - 1 : ℕ) : ℝ) = (b₀ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [interior_energy_diff hab (2, b₀) r va vb, hrim.1, hrim.2,
            evenBdyBump_interior (by omega) (by omega) (by omega)]
          push_cast; unfold hexQ hexInner; dsimp only [p]; ring
        · rw [interior_energy_diff hab (1, b₀ + 1) r va vb, hrim.1, hrim.2,
            evenBdyBump_interior (by omega) (by omega) (by omega)]
          push_cast; unfold hexQ hexInner; dsimp only [qv]; ring
        · rw [interior_energy_diff hab (1, b₀ - 1) r va vb, hrim.1, hrim.2,
            evenBdyBump_interior (by omega) (by omega) (by omega), hsub]
          push_cast; unfold hexQ hexInner; dsimp only [qv]; ring
        · rw [interior_energy_diff hab (2, b₀ - 1) r va vb, hrim.1, hrim.2,
            evenBdyBump_interior (by omega) (by omega) (by omega), hsub]
          push_cast; unfold hexQ hexInner; dsimp only [p, qv]; ring
        · rw [interior_energy_diff hab (0, b₀) r va vb, hrim.1, hrim.2]
          unfold evenBdyBump; rw [ite_eq_left (Or.inl rfl)]
          push_cast; unfold hexQ hexInner; dsimp only [p]; ring
        · rw [interior_energy_diff hab (0, b₀ + 2) r va vb, hrim.1, hrim.2]
          unfold evenBdyBump; rw [ite_eq_left (Or.inl rfl)]
          push_cast; unfold hexQ hexInner; dsimp only [p, qv]; ring
      constructor
      · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h6_E (24 / 25)
        rcases hpos_poly with h | h | h | h | h | h
        · exact ⟨(2, b₀), h6_mem.1.1, h6_mem.1.2, by linarith⟩
        · exact ⟨(1, b₀ + 1), h6_mem.2.1.1, h6_mem.2.1.2, by linarith⟩
        · exact ⟨(1, b₀ - 1), h6_mem.2.2.1.1, h6_mem.2.2.1.2, by linarith⟩
        · exact ⟨(2, b₀ - 1), h6_mem.2.2.2.1.1, h6_mem.2.2.2.1.2, by linarith⟩
        · exact ⟨(0, b₀), h6_mem.2.2.2.2.1.1, h6_mem.2.2.2.2.1.2, by linarith⟩
        · exact ⟨(0, b₀ + 2), h6_mem.2.2.2.2.2.1, h6_mem.2.2.2.2.2.2, by linarith⟩
      · intro r hr
        have hC78_b : ∀ q ∈ evenSupport m, evenEffSign 1 b₀ q.1 q.2 = 1 →
            (7 / 8 : ℝ) ≤ hexQ ((q.1 : ℝ) - 1) ((q.2 : ℝ) - b₀) -
              hexInner ((q.1 : ℝ) - 1) ((q.2 : ℝ) - b₀) (-rimDa m 1 b₀ / 8) (-rimDb m 1 b₀ / 8) +
              evenBdyBump m q.1 q.2 := by
          intro q hq hq1
          have hq_ne : q ≠ (1, b₀) := by
            intro h0; subst h0; rw [evenEffSign_parity, ite_eq_left ⟨Iff.rfl, Iff.rfl⟩] at hq1; norm_num at hq1
          have hQ1 : (1 : ℝ) ≤ hexQ ((q.1 : ℝ) - 1) ((q.2 : ℝ) - b₀) := by
            have hneZ : (q.1 : ℤ) - 1 ≠ 0 ∨ (q.2 : ℤ) - b₀ ≠ 0 := by
              by_contra h0; push Not at h0; apply hq_ne; ext <;> omega
            simpa using hexQ_int_ge_one hneZ
          rw [hrim.1, hrim.2]
          have hIn : -hexInner ((q.1 : ℝ) - 1) ((q.2 : ℝ) - b₀) (-2 / 8) (-(-1) / 8) =
              (3 / 8 : ℝ) * ((q.1 : ℝ) - 1) := by unfold hexInner; ring
          rw [show -(2 : ℝ) / 8 = -2 / 8 from rfl, show -(-1 : ℝ) / 8 = -(-1) / 8 from rfl]
          by_cases hq0 : q.1 = 0
          · unfold evenBdyBump; rw [ite_eq_left (Or.inl hq0)]
            rw [hq0] at hQ1 ⊢; push_cast at hQ1 ⊢
            have hIn0 : hexInner (0 - (1 : ℝ)) ((q.2 : ℝ) - b₀) (-2 / 8) (-(-1) / 8) = 3 / 8 := by
              unfold hexInner; ring
            rw [hIn0]
            exact le_trans (by norm_num : (7 / 8 : ℝ) ≤ 1 - 3 / 8 + 1 / 4)
              (add_le_add (sub_le_sub_right hQ1 _) le_rfl)
          · have hge1 : (1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (show 1 ≤ q.1 by omega)
            linarith only [hQ1, hge1, evenBdyBump_nonneg m q.1 q.2, hIn]
        have hstep : ∀ (qs : ℕ × ℕ) (Cq Inq : ℝ),
            qs ∈ evenSupport m → evenEffSign 1 b₀ qs.1 qs.2 = 1 →
            (∀ r' : ℝ, evenEnergy m qs (intCenterA m 1 b₀ + r' * va) (intCenterB m 1 b₀ + r' * vb) -
              evenEnergy m (1, b₀) (intCenterA m 1 b₀ + r' * va) (intCenterB m 1 b₀ + r' * vb) =
              Cq - r' * Inq) →
            Cq - (2 / 5) * Inq ≤ 785 / 1000 → (7 / 8 : ℝ) ≤ Cq →
            ∃ qs' ∈ evenSupport m, evenEffSign 1 b₀ qs'.1 qs'.2 = 1 ∧
              ∀ q ∈ evenSupport m, evenEffSign 1 b₀ q.1 q.2 = 1 →
                hexInner ((q.1 : ℝ) - 1) ((q.2 : ℝ) - b₀) va vb < 1 / 10 →
                evenEnergy m qs' (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) + 1 / 20 ≤
                  evenEnergy m q (intCenterA m 1 b₀ + r * va) (intCenterB m 1 b₀ + r * vb) := by
          intro qs Cq Inq hqs hqs1 hEr hle25 hCge
          refine ⟨qs, hqs, hqs1, fun q hq hq1 hIn_q ↦ ?_⟩
          have hIn_ge : (1 / 10 : ℝ) ≤ Inq := by linarith
          have hdq := interior_energy_diff hab q r va vb
          have hCq := hC78_b q hq hq1
          have hqs_r := hEr r
          nlinarith [hr.1]
        rcases hopp_poly with h | h | h | h | h | h
        · exact hstep (2, b₀) (11 / 8) p h6_mem.1.1 h6_mem.1.2 (fun r' ↦ (h6_E r').1) h (by norm_num)
        · exact hstep (1, b₀ + 1) 1 qv h6_mem.2.1.1 h6_mem.2.1.2 (fun r' ↦ (h6_E r').2.1) h (by norm_num)
        · exact hstep (1, b₀ - 1) 1 (-qv) h6_mem.2.2.1.1 h6_mem.2.2.1.2 (fun r' ↦ (h6_E r').2.2.1) h (by norm_num)
        · exact hstep (2, b₀ - 1) (11 / 8) (p - qv) h6_mem.2.2.2.1.1 h6_mem.2.2.2.1.2 (fun r' ↦ (h6_E r').2.2.2.1) h (by norm_num)
        · exact hstep (0, b₀) (7 / 8) (-p) h6_mem.2.2.2.2.1.1 h6_mem.2.2.2.2.1.2 (fun r' ↦ (h6_E r').2.2.2.2.1) h (by norm_num)
        · exact hstep (0, b₀ + 2) (23 / 8) (-p + 2 * qv) h6_mem.2.2.2.2.2.1 h6_mem.2.2.2.2.2.2 (fun r' ↦ (h6_E r').2.2.2.2.2) h (by norm_num)
    -- Class C (`a₀ = 1, b₀ = 1, 2 ≤ m - 2`).
    have hClassC : ∀ (va vb : ℝ), hexQ va vb = 1 →
        (∃ qs ∈ evenSupport m, evenEffSign 1 1 qs.1 qs.2 = 1 ∧
          evenEnergy m qs (intCenterA m 1 1 + (24 / 25) * va)
            (intCenterB m 1 1 + (24 / 25) * vb) + 1 / 200 ≤
          evenEnergy m (1, 1) (intCenterA m 1 1 + (24 / 25) * va)
            (intCenterB m 1 1 + (24 / 25) * vb)) ∧
        (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25),
          ∃ qs ∈ evenSupport m, evenEffSign 1 1 qs.1 qs.2 = 1 ∧
            ∀ q ∈ evenSupport m, evenEffSign 1 1 q.1 q.2 = 1 →
              hexInner ((q.1 : ℝ) - 1) ((q.2 : ℝ) - 1) va vb < 1 / 10 →
              evenEnergy m qs (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) + 1 / 20 ≤
                evenEnergy m q (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb)) := by
      intro va vb hv
      have h11 : (1, 1) ∈ hexInt m := mem_hexInt.mpr ⟨le_rfl, le_rfl, by omega⟩
      have hrim : rimDa m 1 1 = 1 ∧ rimDb m 1 1 = 1 := by
        unfold rimDa rimDb; split_ifs <;> first | omega | norm_num
      set p := 2 * va + vb; set qv := va + 2 * vb
      have hpq : p ^ 2 - p * qv + qv ^ 2 = 3 := by
        unfold hexQ at hv; dsimp only [p, qv]; linear_combination 3 * hv
      obtain ⟨hopp_poly, hpos_poly⟩ := classC_poly p qv hpq
      have h5_mem :
          ((2, 1) ∈ evenSupport m ∧ evenEffSign 1 1 2 1 = 1) ∧
          ((1, 2) ∈ evenSupport m ∧ evenEffSign 1 1 1 2 = 1) ∧
          ((0, 2) ∈ evenSupport m ∧ evenEffSign 1 1 0 2 = 1) ∧
          ((2, 0) ∈ evenSupport m ∧ evenEffSign 1 1 2 0 = 1) ∧
          ((0, 0) ∈ evenSupport m ∧ evenEffSign 1 1 0 0 = 1) := by
        refine ⟨⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨by omega, by omega, by omega⟩), ?_⟩,
          ⟨hexInt_subset_evenSupport m (mem_hexInt.mpr ⟨by omega, by omega, by omega⟩), ?_⟩,
          ⟨mem_evenSupport.mpr ⟨by omega, fun _ ↦ even_two, fun h ↦ by omega, fun h ↦ by omega⟩, ?_⟩,
          ⟨mem_evenSupport.mpr ⟨by omega, fun h ↦ by omega, fun _ ↦ even_two, fun h ↦ by omega⟩, ?_⟩,
          ⟨mem_evenSupport.mpr ⟨by omega, fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨0, rfl⟩, fun h ↦ by omega⟩, ?_⟩⟩
        all_goals (rw [evenEffSign_parity, ite_eq_right]; rintro ⟨h1, h2⟩; first | (simp [Nat.even_iff] at h1; done) | (simp [Nat.even_iff] at h2; done) | (simp only [Nat.even_iff] at h1 h2; omega))
      have h5_E : ∀ r : ℝ,
          (evenEnergy m (2, 1) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) -
            evenEnergy m (1, 1) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) = 11 / 8 - r * p) ∧
          (evenEnergy m (1, 2) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) -
            evenEnergy m (1, 1) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) = 11 / 8 - r * qv) ∧
          (evenEnergy m (0, 2) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) -
            evenEnergy m (1, 1) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) = 5 / 4 - r * (qv - p)) ∧
          (evenEnergy m (2, 0) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) -
            evenEnergy m (1, 1) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) = 5 / 4 - r * (p - qv)) ∧
          (evenEnergy m (0, 0) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) -
            evenEnergy m (1, 1) (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) = 5 / 2 - r * (-p - qv)) := by
        intro r
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [interior_energy_diff h11 (2, 1) r va vb, hrim.1, hrim.2,
            evenBdyBump_interior (by omega) (by omega) (by omega)]
          push_cast; unfold hexQ hexInner; dsimp only [p]; ring
        · rw [interior_energy_diff h11 (1, 2) r va vb, hrim.1, hrim.2,
            evenBdyBump_interior (by omega) (by omega) (by omega)]
          push_cast; unfold hexQ hexInner; dsimp only [qv]; ring
        · rw [interior_energy_diff h11 (0, 2) r va vb, hrim.1, hrim.2]
          unfold evenBdyBump; rw [ite_eq_left (Or.inl rfl)]
          push_cast; unfold hexQ hexInner; dsimp only [p, qv]; ring
        · rw [interior_energy_diff h11 (2, 0) r va vb, hrim.1, hrim.2]
          unfold evenBdyBump; rw [ite_eq_left (Or.inr (Or.inl rfl))]
          push_cast; unfold hexQ hexInner; dsimp only [p, qv]; ring
        · rw [interior_energy_diff h11 (0, 0) r va vb, hrim.1, hrim.2]
          unfold evenBdyBump; rw [ite_eq_left (Or.inl rfl)]
          push_cast; unfold hexQ hexInner; dsimp only [p, qv]; ring
      constructor
      · obtain ⟨e1, e2, e3, e4, e5⟩ := h5_E (24 / 25)
        rcases hpos_poly with h | h | h | h | h
        · exact ⟨(2, 1), h5_mem.1.1, h5_mem.1.2, by linarith⟩
        · exact ⟨(1, 2), h5_mem.2.1.1, h5_mem.2.1.2, by linarith⟩
        · exact ⟨(0, 2), h5_mem.2.2.1.1, h5_mem.2.2.1.2, by linarith⟩
        · exact ⟨(2, 0), h5_mem.2.2.2.1.1, h5_mem.2.2.2.1.2, by linarith⟩
        · exact ⟨(0, 0), h5_mem.2.2.2.2.1, h5_mem.2.2.2.2.2, by linarith⟩
      · intro r hr
        have hC54 : ∀ q ∈ evenSupport m, evenEffSign 1 1 q.1 q.2 = 1 →
            (5 / 4 : ℝ) ≤ hexQ ((q.1 : ℝ) - 1) ((q.2 : ℝ) - 1) -
              hexInner ((q.1 : ℝ) - 1) ((q.2 : ℝ) - 1) (-rimDa m 1 1 / 8) (-rimDb m 1 1 / 8) +
              evenBdyBump m q.1 q.2 := by
          intro q hq hq1
          have hq' := mem_evenSupport.mp hq
          have hq_ne : q ≠ (1, 1) := by
            intro h0; subst h0; rw [evenEffSign_parity, ite_eq_left ⟨Iff.rfl, Iff.rfl⟩] at hq1; norm_num at hq1
          have hQ1 : (1 : ℝ) ≤ hexQ ((q.1 : ℝ) - 1) ((q.2 : ℝ) - 1) := by
            have hneZ : (q.1 : ℤ) - 1 ≠ 0 ∨ (q.2 : ℤ) - 1 ≠ 0 := by
              by_contra h0; push Not at h0; apply hq_ne; ext <;> omega
            simpa using hexQ_int_ge_one hneZ
          rw [hrim.1, hrim.2]
          have hIn : -hexInner ((q.1 : ℝ) - 1) ((q.2 : ℝ) - 1) (-1 / 8) (-1 / 8) =
              (3 / 8 : ℝ) * (((q.1 : ℝ) - 1) + ((q.2 : ℝ) - 1)) := by unfold hexInner; ring
          by_cases hq10 : q.1 = 0
          · have hq2_even : Even q.2 := hq'.2.1 hq10
            by_cases hq20 : q.2 = 0
            · unfold evenBdyBump; rw [ite_eq_left (Or.inl hq10), hq10, hq20]; push_cast
              unfold hexQ hexInner; norm_num
            · have hq2_2 : (2 : ℝ) ≤ (q.2 : ℝ) := by
                rcases hq2_even with ⟨t, ht⟩; exact_mod_cast (show 2 ≤ q.2 by omega)
              unfold evenBdyBump; rw [ite_eq_left (Or.inl hq10)]
              rw [hq10] at hQ1 ⊢; push_cast at hQ1 ⊢
              have hIn' : hexInner (0 - (1 : ℝ)) ((q.2 : ℝ) - 1) (-1 / 8) (-1 / 8) =
                  -(3 / 8 : ℝ) * ((q.2 : ℝ) - 2) := by unfold hexInner; ring
              rw [hIn']
              have hterm : -(3 / 8 : ℝ) * ((q.2 : ℝ) - 2) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hq2_2)
              exact le_trans (by norm_num : (5 / 4 : ℝ) ≤ 1 - 0 + 1 / 4)
                (add_le_add (sub_le_sub hQ1 hterm) le_rfl)
          · by_cases hq20 : q.2 = 0
            · have hq1_even : Even q.1 := hq'.2.2.1 hq20
              have hq1_2 : (2 : ℝ) ≤ (q.1 : ℝ) := by
                rcases hq1_even with ⟨t, ht⟩; exact_mod_cast (show 2 ≤ q.1 by omega)
              unfold evenBdyBump; rw [ite_eq_left (Or.inr (Or.inl hq20))]
              rw [hq20] at hQ1 ⊢; push_cast at hQ1 ⊢
              have hIn' : hexInner ((q.1 : ℝ) - 1) (0 - (1 : ℝ)) (-1 / 8) (-1 / 8) =
                  -(3 / 8 : ℝ) * ((q.1 : ℝ) - 2) := by unfold hexInner; ring
              rw [hIn']
              have hterm : -(3 / 8 : ℝ) * ((q.1 : ℝ) - 2) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hq1_2)
              exact le_trans (by norm_num : (5 / 4 : ℝ) ≤ 1 - 0 + 1 / 4)
                (add_le_add (sub_le_sub hQ1 hterm) le_rfl)
            · have h12 : (3 : ℝ) ≤ (q.1 : ℝ) + (q.2 : ℝ) := by
                have : 3 ≤ q.1 + q.2 := by
                  have hne : q.1 ≠ 1 ∨ q.2 ≠ 1 := by
                    by_contra h0; push Not at h0; exact hq_ne (Prod.ext h0.1 h0.2)
                  omega
                exact_mod_cast this
              linarith only [hQ1, h12, evenBdyBump_nonneg m q.1 q.2, hIn]
        have hstep : ∀ (qs : ℕ × ℕ) (Cq Inq : ℝ),
            qs ∈ evenSupport m → evenEffSign 1 1 qs.1 qs.2 = 1 →
            (∀ r' : ℝ, evenEnergy m qs (intCenterA m 1 1 + r' * va) (intCenterB m 1 1 + r' * vb) -
              evenEnergy m (1, 1) (intCenterA m 1 1 + r' * va) (intCenterB m 1 1 + r' * vb) =
              Cq - r' * Inq) →
            Cq - (2 / 5) * Inq ≤ 116 / 100 → (5 / 4 : ℝ) ≤ Cq →
            ∃ qs' ∈ evenSupport m, evenEffSign 1 1 qs'.1 qs'.2 = 1 ∧
              ∀ q ∈ evenSupport m, evenEffSign 1 1 q.1 q.2 = 1 →
                hexInner ((q.1 : ℝ) - 1) ((q.2 : ℝ) - 1) va vb < 1 / 10 →
                evenEnergy m qs' (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) + 1 / 20 ≤
                  evenEnergy m q (intCenterA m 1 1 + r * va) (intCenterB m 1 1 + r * vb) := by
          intro qs Cq Inq hqs hqs1 hEr hle25 hCge
          refine ⟨qs, hqs, hqs1, fun q hq hq1 hIn_q ↦ ?_⟩
          have hIn_ge : (1 / 10 : ℝ) ≤ Inq := by linarith
          have hdq := interior_energy_diff h11 q r va vb
          have hCq := hC54 q hq hq1
          have hqs_r := hEr r
          nlinarith [hr.1]
        rcases hopp_poly with h | h | h | h | h
        · exact hstep (2, 1) (11 / 8) p h5_mem.1.1 h5_mem.1.2 (fun r' ↦ (h5_E r').1) h (by norm_num)
        · exact hstep (1, 2) (11 / 8) qv h5_mem.2.1.1 h5_mem.2.1.2 (fun r' ↦ (h5_E r').2.1) h (by norm_num)
        · exact hstep (0, 2) (5 / 4) (qv - p) h5_mem.2.2.1.1 h5_mem.2.2.1.2 (fun r' ↦ (h5_E r').2.2.1) h (by norm_num)
        · exact hstep (2, 0) (5 / 4) (p - qv) h5_mem.2.2.2.1.1 h5_mem.2.2.2.1.2 (fun r' ↦ (h5_E r').2.2.2.1) h (by norm_num)
        · exact hstep (0, 0) (5 / 2) (-p - qv) h5_mem.2.2.2.2.1 h5_mem.2.2.2.2.2 (fun r' ↦ (h5_E r').2.2.2.2) h (by norm_num)
    -- `S₃` transport lemmas (`hswap` and `hcyc`) reducing ANY `(a₀, b₀)` to Class A, B, or C!
    have hswap : ∀ (a₀ b₀ : ℕ) (va vb : ℝ), (a₀, b₀) ∈ hexInt m →
        ((∃ qs ∈ evenSupport m, evenEffSign b₀ a₀ qs.1 qs.2 = 1 ∧
          evenEnergy m qs (intCenterA m b₀ a₀ + (24 / 25) * vb)
            (intCenterB m b₀ a₀ + (24 / 25) * va) + 1 / 200 ≤
          evenEnergy m (b₀, a₀) (intCenterA m b₀ a₀ + (24 / 25) * vb)
            (intCenterB m b₀ a₀ + (24 / 25) * va)) ∧
        (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25),
          ∃ qs ∈ evenSupport m, evenEffSign b₀ a₀ qs.1 qs.2 = 1 ∧
            ∀ q ∈ evenSupport m, evenEffSign b₀ a₀ q.1 q.2 = 1 →
              hexInner ((q.1 : ℝ) - b₀) ((q.2 : ℝ) - a₀) vb va < 1 / 10 →
              evenEnergy m qs (intCenterA m b₀ a₀ + r * vb) (intCenterB m b₀ a₀ + r * va) + 1 / 20 ≤
                evenEnergy m q (intCenterA m b₀ a₀ + r * vb) (intCenterB m b₀ a₀ + r * va))) →
        (∃ qs ∈ evenSupport m, evenEffSign a₀ b₀ qs.1 qs.2 = 1 ∧
          evenEnergy m qs (intCenterA m a₀ b₀ + (24 / 25) * va)
            (intCenterB m a₀ b₀ + (24 / 25) * vb) + 1 / 200 ≤
          evenEnergy m (a₀, b₀) (intCenterA m a₀ b₀ + (24 / 25) * va)
            (intCenterB m a₀ b₀ + (24 / 25) * vb)) ∧
        (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25),
          ∃ qs ∈ evenSupport m, evenEffSign a₀ b₀ qs.1 qs.2 = 1 ∧
            ∀ q ∈ evenSupport m, evenEffSign a₀ b₀ q.1 q.2 = 1 →
              hexInner ((q.1 : ℝ) - a₀) ((q.2 : ℝ) - b₀) va vb < 1 / 10 →
              evenEnergy m qs (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb) + 1 / 20 ≤
                evenEnergy m q (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb)) := by
      intro a₀ b₀ va vb hab ⟨h3, h4⟩
      have hmem : ∀ p : ℕ × ℕ, p ∈ evenSupport m → (p.2, p.1) ∈ evenSupport m := fun p hp ↦ by
        rw [mem_evenSupport] at hp ⊢
        refine ⟨by omega, hp.2.2.1, hp.2.1, fun h ↦ ?_⟩
        have h1' : Even p.1 := hp.2.2.2 (by omega)
        rcases heven with ⟨k, hk⟩; rcases h1' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
      have hsign : ∀ p : ℕ × ℕ, evenEffSign a₀ b₀ p.2 p.1 = evenEffSign b₀ a₀ p.1 p.2 := fun p ↦ by
        rw [evenEffSign_parity, evenEffSign_parity]; simp [and_comm]
      have hca : intCenterA m b₀ a₀ = intCenterB m a₀ b₀ := by
        unfold intCenterA intCenterB rimDa rimDb
        have : m - b₀ - a₀ = m - a₀ - b₀ := by omega
        rw [this]; split_ifs <;> ring
      have hcb : intCenterB m b₀ a₀ = intCenterA m a₀ b₀ := by
        unfold intCenterA intCenterB rimDa rimDb
        have : m - b₀ - a₀ = m - a₀ - b₀ := by omega
        rw [this]; split_ifs <;> ring
      have hE : ∀ p : ℕ × ℕ, ∀ x y : ℝ, evenEnergy m (p.2, p.1) x y = evenEnergy m p y x := fun p x y ↦ by
        unfold evenEnergy hexQ evenBdyBump
        have hiff : (p.2 = 0 ∨ p.1 = 0 ∨ p.2 + p.1 = m) ↔ (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m) := by omega
        simp only [hiff]; ring
      constructor
      · rcases h3 with ⟨qs, hqs, hqs1, hle⟩
        refine ⟨(qs.2, qs.1), hmem qs hqs, by rwa [hsign], ?_⟩
        rw [hE qs, ← hE (a₀, b₀), ← hca, ← hcb]; exact hle
      · intro r hr
        rcases h4 r hr with ⟨qs, hqs, hqs1, hle⟩
        refine ⟨(qs.2, qs.1), hmem qs hqs, by rwa [hsign], fun q hq hq1 hIn ↦ ?_⟩
        rw [hE qs, ← hE q, ← hca, ← hcb]
        exact hle (q.2, q.1) (hmem q hq) (by rwa [← hsign (q.2, q.1)])
          (by unfold hexInner at hIn ⊢; linarith)
    have hcyc : ∀ (a₀ b₀ : ℕ) (va vb : ℝ), (a₀, b₀) ∈ hexInt m →
        (let c₀ := m - a₀ - b₀
         let vc := -va - vb
         (∃ qs ∈ evenSupport m, evenEffSign b₀ c₀ qs.1 qs.2 = 1 ∧
           evenEnergy m qs (intCenterA m b₀ c₀ + (24 / 25) * vb)
             (intCenterB m b₀ c₀ + (24 / 25) * vc) + 1 / 200 ≤
           evenEnergy m (b₀, c₀) (intCenterA m b₀ c₀ + (24 / 25) * vb)
             (intCenterB m b₀ c₀ + (24 / 25) * vc)) ∧
         (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25),
           ∃ qs ∈ evenSupport m, evenEffSign b₀ c₀ qs.1 qs.2 = 1 ∧
             ∀ q ∈ evenSupport m, evenEffSign b₀ c₀ q.1 q.2 = 1 →
               hexInner ((q.1 : ℝ) - b₀) ((q.2 : ℝ) - c₀) vb vc < 1 / 10 →
               evenEnergy m qs (intCenterA m b₀ c₀ + r * vb) (intCenterB m b₀ c₀ + r * vc) + 1 / 20 ≤
                 evenEnergy m q (intCenterA m b₀ c₀ + r * vb) (intCenterB m b₀ c₀ + r * vc))) →
        (∃ qs ∈ evenSupport m, evenEffSign a₀ b₀ qs.1 qs.2 = 1 ∧
          evenEnergy m qs (intCenterA m a₀ b₀ + (24 / 25) * va)
            (intCenterB m a₀ b₀ + (24 / 25) * vb) + 1 / 200 ≤
          evenEnergy m (a₀, b₀) (intCenterA m a₀ b₀ + (24 / 25) * va)
            (intCenterB m a₀ b₀ + (24 / 25) * vb)) ∧
        (∀ r ∈ Set.Icc (2 / 5 : ℝ) (24 / 25),
          ∃ qs ∈ evenSupport m, evenEffSign a₀ b₀ qs.1 qs.2 = 1 ∧
            ∀ q ∈ evenSupport m, evenEffSign a₀ b₀ q.1 q.2 = 1 →
              hexInner ((q.1 : ℝ) - a₀) ((q.2 : ℝ) - b₀) va vb < 1 / 10 →
              evenEnergy m qs (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb) + 1 / 20 ≤
                evenEnergy m q (intCenterA m a₀ b₀ + r * va) (intCenterB m a₀ b₀ + r * vb)) := by
      intro a₀ b₀ va vb hab ⟨h3, h4⟩
      have hab' := mem_hexInt.mp hab
      set c₀ := m - a₀ - b₀
      set vc := -va - vb
      have hφ_mem : ∀ p ∈ evenSupport m, (p.2, m - p.1 - p.2) ∈ evenSupport m := fun p hp ↦ by
        rw [mem_evenSupport] at hp ⊢
        refine ⟨by omega, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
        · have h1' : Even p.1 := hp.2.2.1 h0
          rcases heven with ⟨k, hk⟩; rcases h1' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
        · have h1' : Even p.1 := hp.2.2.2 (by omega)
          rcases heven with ⟨k, hk⟩; rcases h1' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
        · exact hp.2.1 (by omega)
      have hψ_mem : ∀ p ∈ evenSupport m, (m - p.1 - p.2, p.1) ∈ evenSupport m := fun p hp ↦ by
        rw [mem_evenSupport] at hp ⊢
        refine ⟨by omega, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
        · exact hp.2.2.2 (by omega)
        · have h2' : Even p.2 := hp.2.1 h0
          rcases heven with ⟨k, hk⟩; rcases h2' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
        · have h1' : Even p.1 := hp.2.2.1 (by omega)
          rcases heven with ⟨k, hk⟩; rcases h1' with ⟨a, ha⟩; exact ⟨k - a, by omega⟩
      have hψ_sign : ∀ p ∈ evenSupport m,
          evenEffSign a₀ b₀ (m - p.1 - p.2) p.1 = evenEffSign b₀ c₀ p.1 p.2 := fun p hp ↦ by
        rw [mem_evenSupport] at hp
        rw [evenEffSign_parity, evenEffSign_parity]
        have hiff : ((Even (m - p.1 - p.2) ↔ Even a₀) ∧ (Even p.1 ↔ Even b₀)) ↔
            ((Even p.1 ↔ Even b₀) ∧ (Even p.2 ↔ Even c₀)) := by
          simp only [Nat.even_iff]
          rcases heven with ⟨k, hk⟩
          dsimp only [c₀]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
        simp only [hiff]
      have hφ_sign : ∀ p ∈ evenSupport m,
          evenEffSign b₀ c₀ p.2 (m - p.1 - p.2) = evenEffSign a₀ b₀ p.1 p.2 := fun p hp ↦ by
        rw [mem_evenSupport] at hp
        rw [evenEffSign_parity, evenEffSign_parity]
        have hiff : ((Even p.2 ↔ Even b₀) ∧ (Even (m - p.1 - p.2) ↔ Even c₀)) ↔
            ((Even p.1 ↔ Even a₀) ∧ (Even p.2 ↔ Even b₀)) := by
          simp only [Nat.even_iff]
          rcases heven with ⟨k, hk⟩
          dsimp only [c₀]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
        simp only [hiff]
      have hca : intCenterA m b₀ c₀ = intCenterB m a₀ b₀ := by
        unfold intCenterA intCenterB rimDa rimDb
        have : m - b₀ - c₀ = a₀ := by dsimp only [c₀]; omega
        rw [this]; split_ifs <;> ring
      have hcb : intCenterB m b₀ c₀ = (m : ℝ) - intCenterA m a₀ b₀ - intCenterB m a₀ b₀ := by
        unfold intCenterA intCenterB rimDa rimDb
        have h1 : m - b₀ - c₀ = a₀ := by dsimp only [c₀]; omega
        have h2 : (c₀ : ℝ) = (m : ℝ) - (a₀ : ℝ) - (b₀ : ℝ) := by
          dsimp only [c₀]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [h1, h2]; split_ifs <;> ring
      have hE_ψ : ∀ p ∈ evenSupport m, ∀ x y : ℝ,
          evenEnergy m (m - p.1 - p.2, p.1) x y = evenEnergy m p y ((m : ℝ) - x - y) :=
        fun p hp x y ↦ by
          rw [mem_evenSupport] at hp
          unfold evenEnergy hexQ evenBdyBump
          have hiff : (m - p.1 - p.2 = 0 ∨ p.1 = 0 ∨ m - p.1 - p.2 + p.1 = m) ↔
              (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m) := by omega
          simp only [hiff]
          have hcast : ((m - p.1 - p.2 : ℕ) : ℝ) = (m : ℝ) - (p.1 : ℝ) - (p.2 : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          rw [hcast]; ring
      have hE_φ : ∀ p ∈ evenSupport m, ∀ x y : ℝ,
          evenEnergy m (p.2, m - p.1 - p.2) y ((m : ℝ) - x - y) = evenEnergy m p x y :=
        fun p hp x y ↦ by
          rw [mem_evenSupport] at hp
          unfold evenEnergy hexQ evenBdyBump
          have hiff : (p.2 = 0 ∨ m - p.1 - p.2 = 0 ∨ p.2 + (m - p.1 - p.2) = m) ↔
              (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = m) := by omega
          simp only [hiff]
          have hcast : ((m - p.1 - p.2 : ℕ) : ℝ) = (m : ℝ) - (p.1 : ℝ) - (p.2 : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          rw [hcast]; ring
      have hxy : ∀ r : ℝ, (m : ℝ) - (intCenterA m a₀ b₀ + r * va) - (intCenterB m a₀ b₀ + r * vb) =
          intCenterB m b₀ c₀ + r * vc := fun r ↦ by rw [hcb]; dsimp only [vc]; ring
      constructor
      · rcases h3 with ⟨qs, hqs, hqs1, hle⟩
        refine ⟨(m - qs.1 - qs.2, qs.1), hψ_mem qs hqs, by rwa [hψ_sign qs hqs], ?_⟩
        rw [hE_ψ qs hqs, ← hE_φ (a₀, b₀) (hexInt_subset_evenSupport m hab), hxy, ← hca]
        exact hle
      · intro r hr
        rcases h4 r hr with ⟨qs, hqs, hqs1, hle⟩
        refine ⟨(m - qs.1 - qs.2, qs.1), hψ_mem qs hqs, by rwa [hψ_sign qs hqs], fun q hq hq1 hIn ↦ ?_⟩
        rw [hE_ψ qs hqs, ← hE_φ q hq, hxy, ← hca]
        have hIn' : hexInner ((q.2 : ℝ) - b₀) (((m - q.1 - q.2 : ℕ) : ℝ) - c₀) vb vc < 1 / 10 := by
          have hq' := mem_evenSupport.mp hq
          have h1 : ((m - q.1 - q.2 : ℕ) : ℝ) = (m : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have h2 : (c₀ : ℝ) = (m : ℝ) - (a₀ : ℝ) - (b₀ : ℝ) := by
            dsimp only [c₀]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          rw [h1, h2]; unfold hexInner at hIn ⊢; dsimp only [vc]; linarith
        exact hle (q.2, m - q.1 - q.2) (hφ_mem q hq) (by rwa [hφ_sign q hq]) hIn'
    -- Dispatch all 7 rim configurations of `(a₀, b₀)`!
    intro a₀ b₀ va vb hab hv
    have hab' := mem_hexInt.mp hab
    have hv_swap : hexQ vb va = 1 := by unfold hexQ at hv ⊢; linarith
    have hv_cyc : hexQ vb (-va - vb) = 1 := by unfold hexQ at hv ⊢; linarith
    have hv_cyc2 : hexQ (-va - vb) va = 1 := by unfold hexQ at hv ⊢; linarith
    set k₀ := m - a₀ - b₀
    by_cases ha1 : a₀ = 1
    · subst ha1
      by_cases hb1 : b₀ = 1
      · subst hb1; simpa only [Nat.cast_one] using hClassC va vb hv
      · by_cases hk1 : m - 1 - b₀ = 1
        · -- `(1, m - 2)` with `k₀ = 1`: apply `hcyc` then `hcyc` to reach `(1, 1)`!
          apply hcyc 1 b₀ va vb hab; dsimp only
          have hbc : (b₀, m - 1 - b₀) ∈ hexInt m := mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
          apply hcyc b₀ (m - 1 - b₀) vb (-va - vb) hbc; dsimp only
          have h2 : m - b₀ - (m - 1 - b₀) = 1 := by omega
          rw [h2, hk1, show -vb - (-va - vb) = va by ring]
          simpa only [Nat.cast_one] using hClassC (-va - vb) va hv_cyc2
        · -- Only `a₀ = 1`: either `Even b₀` (Class B directly) or `Even k₀` (`hcyc` + `hswap`!).
          rcases Nat.even_or_odd b₀ with hbe | hbo
          · simpa only [Nat.cast_one] using hClassB b₀ va vb hab hv hbe (by omega)
          · have hke : Even (m - 1 - b₀) := by
              rcases heven with ⟨t, ht⟩; rcases hbo with ⟨s, hs⟩; exact ⟨t - s - 1, by omega⟩
            apply hcyc 1 b₀ va vb hab; dsimp only
            have hbc : (b₀, m - 1 - b₀) ∈ hexInt m := mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
            apply hcyc b₀ (m - 1 - b₀) vb (-va - vb) hbc; dsimp only
            rw [show -vb - (-va - vb) = va by ring]
            have hca : (m - 1 - b₀, m - b₀ - (m - 1 - b₀)) ∈ hexInt m :=
              mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
            apply hswap (m - 1 - b₀) (m - b₀ - (m - 1 - b₀)) (-va - vb) va hca
            have h2 : m - b₀ - (m - 1 - b₀) = 1 := by omega
            rw [h2]
            simpa only [Nat.cast_one] using
              hClassB (m - 1 - b₀) va (-va - vb) (mem_hexInt.mpr ⟨by omega, by omega, by omega⟩)
                (by unfold hexQ at hv_cyc2 ⊢; linarith) hke (by omega)
    · by_cases hb1 : b₀ = 1
      · subst hb1
        by_cases hk1 : m - a₀ - 1 = 1
        · -- `(m - 2, 1)` with `k₀ = 1`: apply `hcyc` to reach `(1, 1)`!
          apply hcyc a₀ 1 va vb hab; dsimp only
          rw [hk1]; simpa only [Nat.cast_one] using hClassC vb (-va - vb) hv_cyc
        · -- Only `b₀ = 1`: apply `hswap` to reach `a₀ = 1`!
          apply hswap a₀ 1 va vb hab
          have h1a : (1, a₀) ∈ hexInt m := mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
          rcases Nat.even_or_odd a₀ with hae | hao
          · simpa only [Nat.cast_one] using hClassB a₀ vb va h1a hv_swap hae (by omega)
          · have hke : Even (m - 1 - a₀) := by
              rcases heven with ⟨t, ht⟩; rcases hao with ⟨s, hs⟩; exact ⟨t - s - 1, by omega⟩
            apply hcyc 1 a₀ vb va h1a; dsimp only
            have hac : (a₀, m - 1 - a₀) ∈ hexInt m := mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
            apply hcyc a₀ (m - 1 - a₀) va (-vb - va) hac; dsimp only
            rw [show -va - (-vb - va) = vb by ring]
            have hca : (m - 1 - a₀, m - a₀ - (m - 1 - a₀)) ∈ hexInt m :=
              mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
            apply hswap (m - 1 - a₀) (m - a₀ - (m - 1 - a₀)) (-vb - va) vb hca
            have h2 : m - a₀ - (m - 1 - a₀) = 1 := by omega
            rw [h2]
            simpa only [Nat.cast_one] using
              hClassB (m - 1 - a₀) vb (-vb - va) (mem_hexInt.mpr ⟨by omega, by omega, by omega⟩)
                (by unfold hexQ at hv_cyc ⊢; linarith) hke (by omega)
      · by_cases hk1 : m - a₀ - b₀ = 1
        · -- Only `k₀ = 1`: apply `hcyc` + `hswap` to reach `(1, b₀)` or `(1, a₀)`!
          apply hcyc a₀ b₀ va vb hab; dsimp only
          have hbc : (b₀, m - a₀ - b₀) ∈ hexInt m := mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
          apply hswap b₀ (m - a₀ - b₀) vb (-va - vb) hbc
          rw [hk1]
          have h1b : (1, b₀) ∈ hexInt m := mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
          rcases Nat.even_or_odd b₀ with hbe | hbo
          · simpa only [Nat.cast_one] using
              hClassB b₀ (-va - vb) vb h1b (by unfold hexQ at hv_cyc ⊢; linarith) hbe (by omega)
          · have hae : Even a₀ := by
              rcases heven with ⟨t, ht⟩; rcases hbo with ⟨s, hs⟩; exact ⟨t - s - 1, by omega⟩
            apply hcyc 1 b₀ (-va - vb) vb h1b; dsimp only
            have hba : (b₀, m - 1 - b₀) ∈ hexInt m := mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
            apply hcyc b₀ (m - 1 - b₀) vb (-(-va - vb) - vb) hba; dsimp only
            rw [show -vb - (-(-va - vb) - vb) = -va - vb by ring,
                show -(-va - vb) - vb = va by ring]
            have hab2 : (m - 1 - b₀, m - b₀ - (m - 1 - b₀)) ∈ hexInt m :=
              mem_hexInt.mpr ⟨by omega, by omega, by omega⟩
            apply hswap (m - 1 - b₀) (m - b₀ - (m - 1 - b₀)) va (-va - vb) hab2
            have h2 : m - b₀ - (m - 1 - b₀) = 1 := by omega
            have h3 : m - 1 - b₀ = a₀ := by omega
            rw [h2, h3]
            simpa only [Nat.cast_one] using
              hClassB a₀ (-va - vb) va (mem_hexInt.mpr ⟨by omega, by omega, by omega⟩)
                hv_cyc2 hae (by omega)
        · -- No rim (`a₀ ≥ 2, b₀ ≥ 2, k₀ ≥ 2`): Class A!
          exact hClassA a₀ b₀ va vb hab hv (by omega) (by omega) (by omega)
  obtain ⟨hGap3, hGap4⟩ := hGaps34_gen i₀ j₀ uA uB hp₀ hu
  exact ⟨hGap1, hGap2, hGap3, hGap4⟩

/-! ## 4. Interior `SmoothOval` Constructor for Each `(i₀, j₀) ∈ hexInt m` -/

set_option maxHeartbeats 800000 in
-- algebraic/analytic elaboration budget
/-- For every even `m ≥ 4`, `L ≥ 200 * (1000 * (m + 1)^3 + 1)`, and `(i₀, j₀) ∈ hexInt m`,
`evenViroPoly m L` carries a `SmoothOval` inside the `Q`-disk of radius `24/25` around
`(intCenterA m i₀ j₀, intCenterB m i₀ j₀)` in quadrant `((-1)^j₀, (-1)^i₀)`. -/
theorem evenViroPoly_interior_oval {m i₀ j₀ : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hp₀ : (i₀, j₀) ∈ hexInt m) {L : ℝ} (hL_ge : 200 * (1000 * ((m : ℝ) + 1) ^ 3 + 1) ≤ L) :
    ∃ O : SmoothOval (evenViroPoly m L),
      O.W = {q : ℝ × ℝ | 0 < (-1 : ℝ) ^ j₀ * q.1 ∧ 0 < (-1 : ℝ) ^ i₀ * q.2 ∧
        hexQ ((hexLogInv L q.1 q.2).1 - intCenterA m i₀ j₀)
          ((hexLogInv L q.1 q.2).2 - intCenterB m i₀ j₀) < (24 / 25 : ℝ) ^ 2} := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hL : 0 < L := by linarith [show (0 : ℝ) < 200 * (1000 * ((m : ℝ) + 1) ^ 3 + 1) by positivity]
  have hL_200 : 1000 * ((m : ℝ) + 1) ^ 3 < Real.exp (L / 200) := by
    have h1 := Real.add_one_lt_exp (show L / 200 ≠ 0 by positivity)
    linarith
  have hL_20 : 1000 * ((m : ℝ) + 1) ^ 3 < Real.exp (L / 20) :=
    lt_of_lt_of_le hL_200 (Real.exp_le_exp.mpr (by linarith))
  let σx : ℝ := (-1 : ℝ) ^ j₀
  let σy : ℝ := (-1 : ℝ) ^ i₀
  let sgn : ℝ := -(evenViroSign i₀ j₀ * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀))
  have hσx : σx = 1 ∨ σx = -1 := neg_one_pow_eq_or ℝ j₀
  have hσy : σy = 1 ∨ σy = -1 := neg_one_pow_eq_or ℝ i₀
  have hsgn : sgn = 1 ∨ sgn = -1 := by
    dsimp only [sgn, evenViroSign]
    rcases neg_one_pow_eq_or ℝ (j₀ * i₀ + i₀ * j₀) with h | h <;> split_ifs <;> simp [h]
  let S_opp := (evenSupport m).filter (fun q ↦ evenEffSign i₀ j₀ q.1 q.2 = 1)
  let S_same := (evenSupport m).filter (fun q ↦ evenEffSign i₀ j₀ q.1 q.2 = -1)
  let f_opp : MvPolynomial (Fin 2) ℝ :=
    ∑ q ∈ S_opp,
      C (1 * sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2)) *
        (X 0) ^ q.1 * (X 1) ^ q.2
  let f_same : MvPolynomial (Fin 2) ℝ :=
    ∑ q ∈ S_same,
      C ((-1) * sgn * evenViroSign q.1 q.2 * Real.exp (-L * evenQMod m q.1 q.2)) *
        (X 0) ^ q.1 * (X 1) ^ q.2
  have hpoly_split : C sgn * evenViroPoly m L = f_opp - f_same := by
    simpa only [f_opp, f_same, one_mul, neg_one_mul] using eval_evenViroPoly_int_split m i₀ j₀ L
  have hS_opp_ok : ∀ q ∈ S_opp, (1 : ℝ) * evenEffSign i₀ j₀ q.1 q.2 = 1 := fun q hq ↦ by
    rw [one_mul]; exact (Finset.mem_filter.mp hq).2
  have hS_same_ok : ∀ q ∈ S_same, (-1 : ℝ) * evenEffSign i₀ j₀ q.1 q.2 = 1 := fun q hq ↦ by
    rw [(Finset.mem_filter.mp hq).2]; norm_num
  have hp0_same : (i₀, j₀) ∈ S_same := Finset.mem_filter.mpr
    ⟨hexInt_subset_evenSupport m hp₀, by rw [evenEffSign_parity, ite_eq_left ⟨Iff.rfl, Iff.rfl⟩]⟩
  have hS_opp_card : (S_opp.card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (evenSupport_card_le m)
  have hS_same_card : (S_same.card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (evenSupport_card_le m)
  let cα := intCenterA m i₀ j₀
  let cβ := intCenterB m i₀ j₀
  obtain ⟨O, _, hW, _⟩ := smoothOval_of_hexStar_ratio (evenViroPoly m L) f_opp f_same
    σx σy sgn L cα cβ (2 / 5) (24 / 25) hσx hσy hsgn hL (by norm_num) (by norm_num)
    -- `hsplit`
    (fun x y ↦ by
      have h := congr_arg (MvPolynomial.eval ![x, y]) hpoly_split
      simpa only [map_mul, eval_C, map_sub] using h)
    -- `hsplit_d0`
    (fun x y ↦ by
      have h := congr_arg (fun P ↦ MvPolynomial.eval ![x, y] (pderiv 0 P)) hpoly_split
      simpa only [pderiv_C_mul, map_mul, eval_C, map_sub] using h)
    -- `hsplit_d1`
    (fun x y ↦ by
      have h := congr_arg (fun P ↦ MvPolynomial.eval ![x, y] (pderiv 1 P)) hpoly_split
      simpa only [pderiv_C_mul, map_mul, eval_C, map_sub] using h)
    -- `hsame_pos`
    (fun θ r ↦ by
      rw [eval_intSum_hexLogMap m i₀ j₀ S_same (-1) L _ _ hS_same_ok]
      exact mul_pos (Real.exp_pos _) (Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨(i₀, j₀), hp0_same⟩))
    -- `hneg` on `[0, 2/5]`
    (fun θ r hr ↦ by
      obtain ⟨_, hGap2, _, _⟩ := interior_four_gaps hm heven hp₀ (hexQ_hexDir θ)
      rw [eval_intSum_hexLogMap m i₀ j₀ S_opp 1 L _ _ hS_opp_ok,
        eval_intSum_hexLogMap m i₀ j₀ S_same (-1) L _ _ hS_same_ok]
      apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
      set α := cα + r * hexDirA θ; set β := cβ + r * hexDirB θ
      have hsame_ge : Real.exp (-L * evenEnergy m (i₀, j₀) α β) ≤
          ∑ q ∈ S_same, Real.exp (-L * evenEnergy m q α β) :=
        Finset.single_le_sum (f := fun q ↦ Real.exp (-L * evenEnergy m q α β))
          (fun q _ ↦ (Real.exp_pos _).le) hp0_same
      have hopp_le : ∑ q ∈ S_opp, Real.exp (-L * evenEnergy m q α β) ≤
          (S_opp.card : ℝ) * Real.exp (-L * (evenEnergy m (i₀, j₀) α β + 3 / 40)) := by
        calc ∑ q ∈ S_opp, _ ≤ ∑ _q ∈ S_opp, Real.exp (-L * (evenEnergy m (i₀, j₀) α β + 3 / 40)) :=
              Finset.sum_le_sum fun q hq ↦ Real.exp_le_exp.mpr
                (by nlinarith [hGap2 r hr q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2])
          _ = _ := by simp
      have hfac : Real.exp (-L * (evenEnergy m (i₀, j₀) α β + 3 / 40)) ≤
          Real.exp (-L * evenEnergy m (i₀, j₀) α β) * Real.exp (-(L / 20)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hsm : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20)) < 1 := by
        rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
        nlinarith [hL_20, show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith]
      calc ∑ q ∈ S_opp, Real.exp (-L * evenEnergy m q α β)
          ≤ (S_opp.card : ℝ) * Real.exp (-L * (evenEnergy m (i₀, j₀) α β + 3 / 40)) := hopp_le
        _ ≤ ((m : ℝ) + 1) ^ 2 *
              (Real.exp (-L * evenEnergy m (i₀, j₀) α β) * Real.exp (-(L / 20))) :=
            mul_le_mul hS_opp_card hfac (Real.exp_pos _).le (by positivity)
        _ = (((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 20))) *
              Real.exp (-L * evenEnergy m (i₀, j₀) α β) := by ring
        _ < 1 * Real.exp (-L * evenEnergy m (i₀, j₀) α β) :=
            mul_lt_mul_of_pos_right hsm (Real.exp_pos _)
        _ ≤ ∑ q ∈ S_same, Real.exp (-L * evenEnergy m q α β) := by rwa [one_mul])
    -- `hpos` at `24/25`
    (fun θ ↦ by
      obtain ⟨hGap1, _, ⟨qs, hqs, hqs1, hGap3⟩, _⟩ := interior_four_gaps hm heven hp₀ (hexQ_hexDir θ)
      rw [eval_intSum_hexLogMap m i₀ j₀ S_opp 1 L _ _ hS_opp_ok,
        eval_intSum_hexLogMap m i₀ j₀ S_same (-1) L _ _ hS_same_ok]
      apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
      set α := cα + (24 / 25) * hexDirA θ; set β := cβ + (24 / 25) * hexDirB θ
      have hqs_mem : qs ∈ S_opp := Finset.mem_filter.mpr ⟨hqs, hqs1⟩
      have hopp_ge : Real.exp (-L * evenEnergy m qs α β) ≤
          ∑ q ∈ S_opp, Real.exp (-L * evenEnergy m q α β) :=
        Finset.single_le_sum (f := fun q ↦ Real.exp (-L * evenEnergy m q α β))
          (fun q _ ↦ (Real.exp_pos _).le) hqs_mem
      have hsame_le : ∑ q ∈ S_same, Real.exp (-L * evenEnergy m q α β) ≤
          (S_same.card : ℝ) * Real.exp (-L * (evenEnergy m qs α β + 1 / 200)) := by
        calc ∑ q ∈ S_same, _ ≤ ∑ _q ∈ S_same, Real.exp (-L * (evenEnergy m qs α β + 1 / 200)) := by
              refine Finset.sum_le_sum fun q hq ↦ Real.exp_le_exp.mpr ?_
              by_cases hq0 : q = (i₀, j₀)
              · subst hq0; nlinarith
              · have hg1 := hGap1 (24 / 25) ⟨by norm_num, le_rfl⟩ q
                  (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 hq0
                nlinarith
          _ = _ := by simp
      have hfac : Real.exp (-L * (evenEnergy m qs α β + 1 / 200)) =
          Real.exp (-L * evenEnergy m qs α β) * Real.exp (-(L / 200)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsm : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 200)) < 1 := by
        rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
        nlinarith [hL_200, show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith]
      calc ∑ q ∈ S_same, Real.exp (-L * evenEnergy m q α β)
          ≤ (S_same.card : ℝ) * Real.exp (-L * (evenEnergy m qs α β + 1 / 200)) := hsame_le
        _ = (S_same.card : ℝ) * (Real.exp (-L * evenEnergy m qs α β) * Real.exp (-(L / 200))) := by
            rw [hfac]
        _ ≤ ((m : ℝ) + 1) ^ 2 * (Real.exp (-L * evenEnergy m qs α β) * Real.exp (-(L / 200))) :=
            mul_le_mul_of_nonneg_right hS_same_card (by positivity)
        _ = (((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 200))) * Real.exp (-L * evenEnergy m qs α β) := by ring
        _ < 1 * Real.exp (-L * evenEnergy m qs α β) :=
            mul_lt_mul_of_pos_right hsm (Real.exp_pos _)
        _ ≤ ∑ q ∈ S_opp, Real.exp (-L * evenEnergy m q α β) := by rwa [one_mul])
    -- `hderiv_pos` on `[2/5, 24/25]`
    (fun θ r hr ↦ by
      obtain ⟨hGap1, _, _, hGap4⟩ := interior_four_gaps hm heven hp₀ (hexQ_hexDir θ)
      obtain ⟨qs, hqs, hqs1, hbad_gap⟩ := hGap4 r hr
      set α := cα + r * hexDirA θ; set β := cβ + r * hexDirB θ
      dsimp only
      rw [eval_intSum_hexLogMap m i₀ j₀ S_opp 1 L α β hS_opp_ok,
        eval_intSum_hexLogMap m i₀ j₀ S_same (-1) L α β hS_same_ok,
        pderiv_intSum_hexLogMap m i₀ j₀ S_opp 1 L α β (hexDirA θ) (hexDirB θ) hS_opp_ok,
        pderiv_intSum_hexLogMap m i₀ j₀ S_same (-1) L α β (hexDirA θ) (hexDirB θ) hS_same_ok]
      set w : ℕ × ℕ → ℝ := fun q ↦ Real.exp (-L * evenEnergy m q α β)
      set ip : ℕ × ℕ → ℝ := fun q ↦ hexInner ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) (hexDirA θ) (hexDirB θ)
      have hip_eq : ∀ q : ℕ × ℕ, hexInner (q.1 : ℝ) (q.2 : ℝ) (hexDirA θ) (hexDirB θ) =
          ip q + hexInner (i₀ : ℝ) (j₀ : ℝ) (hexDirA θ) (hexDirB θ) := fun q ↦ by
        dsimp only [ip]; unfold hexInner; ring
      have hfac :
          (L * Real.exp (L * hexQ α β) * ∑ q ∈ S_opp,
            hexInner (q.1 : ℝ) (q.2 : ℝ) (hexDirA θ) (hexDirB θ) * w q) *
          (Real.exp (L * hexQ α β) * ∑ q' ∈ S_same, w q') -
          (Real.exp (L * hexQ α β) * ∑ q ∈ S_opp, w q) *
          (L * Real.exp (L * hexQ α β) * ∑ q' ∈ S_same,
            hexInner (q'.1 : ℝ) (q'.2 : ℝ) (hexDirA θ) (hexDirB θ) * w q') =
          (L * Real.exp (L * hexQ α β) ^ 2) *
            ((∑ q ∈ S_opp, ip q * w q) * (∑ q' ∈ S_same, w q') -
             (∑ q ∈ S_opp, w q) * (∑ q' ∈ S_same, ip q' * w q')) := by
        simp_rw [hip_eq, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hfac]
      apply mul_pos (mul_pos hL (sq_pos_of_pos (Real.exp_pos _)))
      have hip_bound : ∀ q ∈ evenSupport m, |ip q| ≤ 4 * ((m : ℝ) + 1) := fun q hq ↦ by
        have hcs := abs_hexInner_le_two_mul_sqrt ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)
          (hexDirA θ) (hexDirB θ)
        rw [hexQ_hexDir θ, mul_one] at hcs
        have hq' := (mem_evenSupport.mp hq).1
        have hp₀' := mem_hexInt.mp hp₀
        have hda : |(q.1 : ℝ) - i₀| ≤ (m : ℝ) := by
          rw [abs_le]; constructor
          · have : (i₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show i₀ ≤ m by omega)
            linarith [Nat.cast_nonneg (α := ℝ) q.1]
          · have : (q.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show q.1 ≤ m by omega)
            linarith [Nat.cast_nonneg (α := ℝ) i₀]
        have hdb : |(q.2 : ℝ) - j₀| ≤ (m : ℝ) := by
          rw [abs_le]; constructor
          · have : (j₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show j₀ ≤ m by omega)
            linarith [Nat.cast_nonneg (α := ℝ) q.2]
          · have : (q.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show q.2 ≤ m by omega)
            linarith [Nat.cast_nonneg (α := ℝ) j₀]
        have hQub : hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) ≤ (2 * (m : ℝ)) ^ 2 := by
          unfold hexQ
          have h1 : ((q.1 : ℝ) - i₀) ^ 2 ≤ (m : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ((q.1 : ℝ) - i₀)]
          have h2 : ((q.2 : ℝ) - j₀) ^ 2 ≤ (m : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ((q.2 : ℝ) - j₀)]
          have h3 : ((q.1 : ℝ) - i₀) * ((q.2 : ℝ) - j₀) ≤ (m : ℝ) ^ 2 := by
            have := abs_mul ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)
            nlinarith [le_abs_self (((q.1 : ℝ) - i₀) * ((q.2 : ℝ) - j₀)),
              abs_nonneg ((q.1 : ℝ) - i₀), abs_nonneg ((q.2 : ℝ) - j₀)]
          nlinarith
        have hsqrt_ub : Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) ≤ 2 * (m : ℝ) :=
          (Real.sqrt_le_sqrt hQub).trans (by rw [Real.sqrt_sq (by positivity)])
        dsimp only [ip]; linarith
      -- Upper bound `∑_{S_same} ip q' * w q' < (1 / 50) * ∑_{S_same} w q'`.
      have hsame_ub : ∑ q' ∈ S_same, ip q' * w q' < (1 / 50 : ℝ) * ∑ q' ∈ S_same, w q' := by
        have hw0_le : w (i₀, j₀) ≤ ∑ q' ∈ S_same, w q' :=
          Finset.single_le_sum (f := w) (fun q _ ↦ (Real.exp_pos _).le) hp0_same
        have hsum_le : ∑ q' ∈ S_same, ip q' * w q' ≤
            (S_same.card : ℝ) * (4 * ((m : ℝ) + 1) * (w (i₀, j₀) * Real.exp (-(L / 20)))) := by
          calc ∑ q' ∈ S_same, ip q' * w q'
              ≤ ∑ _q' ∈ S_same, (4 * ((m : ℝ) + 1) * (w (i₀, j₀) * Real.exp (-(L / 20)))) := by
                refine Finset.sum_le_sum fun q' hq' ↦ ?_
                by_cases hq0 : q' = (i₀, j₀)
                · subst hq0
                  have hip0 : ip (i₀, j₀) = 0 := by dsimp only [ip]; unfold hexInner; ring
                  rw [hip0, zero_mul]; positivity
                · have hg1 := hGap1 r ⟨by linarith [hr.1], hr.2⟩ q'
                    (Finset.mem_filter.mp hq').1 (Finset.mem_filter.mp hq').2 hq0
                  have hw_le : w q' ≤ w (i₀, j₀) * Real.exp (-(L / 20)) := by
                    dsimp only [w]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
                  have hip_le : ip q' ≤ 4 * ((m : ℝ) + 1) :=
                    (le_abs_self _).trans (hip_bound q' (Finset.mem_filter.mp hq').1)
                  calc ip q' * w q' ≤ (4 * ((m : ℝ) + 1)) * w q' :=
                        mul_le_mul_of_nonneg_right hip_le (Real.exp_pos _).le
                    _ ≤ (4 * ((m : ℝ) + 1)) * (w (i₀, j₀) * Real.exp (-(L / 20))) :=
                        mul_le_mul_of_nonneg_left hw_le (by positivity)
            _ = _ := by simp
        have hsmall : (S_same.card : ℝ) * (4 * ((m : ℝ) + 1)) * Real.exp (-(L / 20)) < 1 / 50 := by
          have h1 : (S_same.card : ℝ) * (4 * ((m : ℝ) + 1)) ≤ 4 * ((m : ℝ) + 1) ^ 3 := by
            nlinarith [hS_same_card, hm_pos]
          rw [Real.exp_neg]
          have h2 : 200 * ((m : ℝ) + 1) ^ 3 * (Real.exp (L / 20))⁻¹ < 1 := by
            rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
            linarith only [hL_20, show (0 : ℝ) < ((m : ℝ) + 1) ^ 3 by positivity]
          have h3 : (S_same.card : ℝ) * (4 * ((m : ℝ) + 1)) * (Real.exp (L / 20))⁻¹ ≤
              4 * ((m : ℝ) + 1) ^ 3 * (Real.exp (L / 20))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith only [h2, h3]
        have hw0_pos : 0 < w (i₀, j₀) := Real.exp_pos _
        calc ∑ q' ∈ S_same, ip q' * w q'
            ≤ ((S_same.card : ℝ) * (4 * ((m : ℝ) + 1)) * Real.exp (-(L / 20))) * w (i₀, j₀) :=
              le_trans hsum_le (le_of_eq (by ring))
          _ < (1 / 50 : ℝ) * w (i₀, j₀) := mul_lt_mul_of_pos_right hsmall hw0_pos
          _ ≤ (1 / 50 : ℝ) * ∑ q' ∈ S_same, w q' := by linarith only [hw0_le]
      -- Lower bound `(1 / 20) * ∑_{S_opp} w q < ∑_{S_opp} ip q * w q`.
      have hopp_lb : (1 / 20 : ℝ) * ∑ q ∈ S_opp, w q < ∑ q ∈ S_opp, ip q * w q := by
        have hqs_mem : qs ∈ S_opp := Finset.mem_filter.mpr ⟨hqs, hqs1⟩
        have hws_le : w qs ≤ ∑ q ∈ S_opp, w q :=
          Finset.single_le_sum (f := w) (fun q _ ↦ (Real.exp_pos _).le) hqs_mem
        have hsum_ge : -((S_opp.card : ℝ) * ((4 * ((m : ℝ) + 1) + 1 / 10) *
            (w qs * Real.exp (-(L / 20))))) ≤ ∑ q ∈ S_opp, (ip q - 1 / 10) * w q := by
          calc -((S_opp.card : ℝ) * ((4 * ((m : ℝ) + 1) + 1 / 10) * (w qs * Real.exp (-(L / 20)))))
              = ∑ _q ∈ S_opp, -((4 * ((m : ℝ) + 1) + 1 / 10) * (w qs * Real.exp (-(L / 20)))) := by simp
            _ ≤ ∑ q ∈ S_opp, (ip q - 1 / 10) * w q := by
                refine Finset.sum_le_sum fun q hq ↦ ?_
                by_cases hgood : 1 / 10 ≤ ip q
                · have h1 : 0 ≤ (ip q - 1 / 10) * w q :=
                    mul_nonneg (by linarith) (Real.exp_pos _).le
                  have h2 : 0 ≤ (4 * ((m : ℝ) + 1) + 1 / 10) * (w qs * Real.exp (-(L / 20))) := by
                    positivity
                  linarith
                · push Not at hgood
                  have hgap := hbad_gap q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 hgood
                  have hw_le : w q ≤ w qs * Real.exp (-(L / 20)) := by
                    dsimp only [w]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
                  have hcoef : -(4 * ((m : ℝ) + 1) + 1 / 10) ≤ ip q - 1 / 10 := by
                    linarith [(abs_le.mp (hip_bound q (Finset.mem_filter.mp hq).1)).1]
                  have hneg_le : (4 * ((m : ℝ) + 1) + 1 / 10) * w q ≤
                      (4 * ((m : ℝ) + 1) + 1 / 10) * (w qs * Real.exp (-(L / 20))) :=
                    mul_le_mul_of_nonneg_left hw_le (by positivity)
                  nlinarith [show 0 < w q from Real.exp_pos _]
        have hsmall : (S_opp.card : ℝ) * (4 * ((m : ℝ) + 1) + 1 / 10) * Real.exp (-(L / 20)) < 1 / 20 := by
          have h1 : (S_opp.card : ℝ) * (4 * ((m : ℝ) + 1) + 1 / 10) ≤ 5 * ((m : ℝ) + 1) ^ 3 := by
            nlinarith [hS_opp_card, show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith]
          rw [Real.exp_neg]
          have h2 : 100 * ((m : ℝ) + 1) ^ 3 * (Real.exp (L / 20))⁻¹ < 1 := by
            rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
            linarith only [hL_20, show (0 : ℝ) < ((m : ℝ) + 1) ^ 3 by positivity]
          have h3 : (S_opp.card : ℝ) * (4 * ((m : ℝ) + 1) + 1 / 10) * (Real.exp (L / 20))⁻¹ ≤
              5 * ((m : ℝ) + 1) ^ 3 * (Real.exp (L / 20))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith only [h2, h3]
        have hsplit : ∑ q ∈ S_opp, (ip q - 1 / 10) * w q =
            (∑ q ∈ S_opp, ip q * w q) - (1 / 10 : ℝ) * ∑ q ∈ S_opp, w q := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsplit] at hsum_ge
        have hws_pos : 0 < w qs := Real.exp_pos _
        have hlt_w : ((S_opp.card : ℝ) * (4 * ((m : ℝ) + 1) + 1 / 10) * Real.exp (-(L / 20))) * w qs <
            (1 / 20 : ℝ) * w qs := mul_lt_mul_of_pos_right hsmall hws_pos
        have hsum_ge' : -(((S_opp.card : ℝ) * (4 * ((m : ℝ) + 1) + 1 / 10) * Real.exp (-(L / 20))) * w qs) ≤
            (∑ q ∈ S_opp, ip q * w q) - (1 / 10 : ℝ) * ∑ q ∈ S_opp, w q :=
          le_trans (le_of_eq (by ring)) hsum_ge
        linarith only [hsum_ge', hlt_w, hws_le]
      have hSp_pos : 0 < ∑ q ∈ S_opp, w q :=
        Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨qs, Finset.mem_filter.mpr ⟨hqs, hqs1⟩⟩
      have hSm_pos : 0 < ∑ q' ∈ S_same, w q' :=
        Finset.sum_pos (fun q _ ↦ Real.exp_pos _) ⟨(i₀, j₀), hp0_same⟩
      nlinarith)
  exact ⟨O, hW⟩

/-! ## 5. Main Theorem for Even `m ≥ 4` -/

/-- Q1 interior ovals (`Even i₀ ∧ Even j₀`) satisfy `phiTri m < outerTarget` throughout their
isolating `Q`-disk of radius `24/25`. -/
private lemma phiTri_lt_outerTarget_of_q1_interior {m i₀ j₀ : ℕ} (heven : Even m)
    (hp₀ : (i₀, j₀) ∈ hexInt m) (hi_even : Even i₀) (hj_even : Even j₀)
    {α β : ℝ} (hQ : hexQ (α - intCenterA m i₀ j₀) (β - intCenterB m i₀ j₀) < (24 / 25 : ℝ) ^ 2) :
    phiTri m α β < outerTarget := by
  have hp₀' := mem_hexInt.mp hp₀
  have hi2 : 2 ≤ i₀ := by rcases hi_even with ⟨t, ht⟩; omega
  have hj2 : 2 ≤ j₀ := by rcases hj_even with ⟨t, ht⟩; omega
  have hk2 : 2 ≤ m - i₀ - j₀ := by
    rcases heven with ⟨k, hk⟩; rcases hi_even with ⟨a, ha⟩; rcases hj_even with ⟨b, hb⟩; omega
  have hca : intCenterA m i₀ j₀ = (i₀ : ℝ) := by
    unfold intCenterA rimDa; split_ifs <;> first | omega | norm_num
  have hcb : intCenterB m i₀ j₀ = (j₀ : ℝ) := by
    unfold intCenterB rimDb; split_ifs <;> first | omega | norm_num
  rw [hca, hcb] at hQ
  have hx_sq : (α - i₀) ^ 2 < (112 / 100 : ℝ) ^ 2 := by
    have : (3 / 4 : ℝ) * (α - i₀) ^ 2 ≤ hexQ (α - i₀) (β - j₀) := by
      unfold hexQ; nlinarith [sq_nonneg ((β - j₀) + (α - i₀) / 2)]
    linarith
  have hy_sq : (β - j₀) ^ 2 < (112 / 100 : ℝ) ^ 2 := by
    have : (3 / 4 : ℝ) * (β - j₀) ^ 2 ≤ hexQ (α - i₀) (β - j₀) := by
      unfold hexQ; nlinarith [sq_nonneg ((α - i₀) + (β - j₀) / 2)]
    linarith
  have hxy_sq : ((α - i₀) + (β - j₀)) ^ 2 < (112 / 100 : ℝ) ^ 2 := by
    have : (3 / 4 : ℝ) * ((α - i₀) + (β - j₀)) ^ 2 ≤ hexQ (α - i₀) (β - j₀) := by
      unfold hexQ; nlinarith [sq_nonneg ((α - i₀) - (β - j₀))]
    linarith
  have hα_gt : (22 / 25 : ℝ) < α := by
    have hi2R : (2 : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast hi2
    nlinarith
  have hβ_gt : (22 / 25 : ℝ) < β := by
    have hj2R : (2 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj2
    nlinarith
  have hγ_gt : (22 / 25 : ℝ) < (m : ℝ) - α - β := by
    have hk2R : (2 : ℝ) ≤ (m : ℝ) - (i₀ : ℝ) - (j₀ : ℝ) := by
      have : i₀ + j₀ + 2 ≤ m := by omega
      have : (i₀ : ℝ) + (j₀ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  unfold phiTri outerTarget
  have e1 : Real.exp (-8 * α) < Real.exp (-176 / 25) := Real.exp_lt_exp.mpr (by linarith)
  have e2 : Real.exp (-8 * β) < Real.exp (-176 / 25) := Real.exp_lt_exp.mpr (by linarith)
  have e3 : Real.exp (-8 * ((m : ℝ) - α - β)) < Real.exp (-176 / 25) := Real.exp_lt_exp.mpr (by linarith)
  have h3 : (3 : ℝ) < Real.exp (66 / 25) := by
    linarith [Real.add_one_lt_exp (by norm_num : (66 / 25 : ℝ) ≠ 0)]
  have hsp : Real.exp (-22 / 5) = Real.exp (66 / 25) * Real.exp (-176 / 25) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsp]
  nlinarith [Real.exp_pos (-176 / 25)]

/-- **Main Theorem (Even Degree `m ≥ 4`)**: for every even integer `m ≥ 4`, there exists a real
polynomial `f₀ ∈ ℝ[x, y]` of total degree at most `m` carrying
`Hnodal m = (m - 1) * (m - 2) / 2 + 1` pairwise disjoint `SmoothOval`s. -/
theorem harnack_curve_exists_even {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    ∃ (f₀ : MvPolynomial (Fin 2) ℝ) (O₀ : Fin (Hnodal m) → SmoothOval f₀),
      f₀.totalDegree ≤ m ∧
      (∀ i j : Fin (Hnodal m), i ≠ j →
        Disjoint (Set.range (O₀ i).γ) (Set.range (O₀ j).γ)) := by
  let L : ℝ := 200 * (1000 * ((m : ℝ) + 1) ^ 3 + 1)
  let f₀ : MvPolynomial (Fin 2) ℝ := evenViroPoly m L
  -- Construct the `(m - 1) * (m - 2) / 2` interior ovals and the `+1` outer oval.
  have hint_ex : ∀ p ∈ hexInt m, ∃ O : SmoothOval f₀,
      O.W = {q : ℝ × ℝ | 0 < (-1 : ℝ) ^ p.2 * q.1 ∧ 0 < (-1 : ℝ) ^ p.1 * q.2 ∧
        hexQ ((hexLogInv L q.1 q.2).1 - intCenterA m p.1 p.2)
          ((hexLogInv L q.1 q.2).2 - intCenterB m p.1 p.2) < (24 / 25 : ℝ) ^ 2} :=
    fun p hp ↦ evenViroPoly_interior_oval hm heven hp le_rfl
  choose O_int hW_int using hint_ex
  obtain ⟨O_out, hW_out⟩ := evenViroPoly_outer_oval hm heven (L := L) le_rfl
  -- Index `Fin (Hnodal m)` as `(hexInt m)` (indices `< N`) plus `O_out` (index `N`).
  let N : ℕ := (m - 1) * (m - 2) / 2
  have hH_eq : Hnodal m = N + 1 := Hnodal_even heven
  have hcard_eq : (hexInt m).card = N := hexInt_card m
  let equiv : Fin N ≃ {p : ℕ × ℕ // p ∈ hexInt m} := (Finset.equivFinOfCardEq hcard_eq).symm
  let O₀ : Fin (Hnodal m) → SmoothOval f₀ := fun k ↦
    if hk : k.1 < N then O_int (equiv ⟨k.1, hk⟩).1 (equiv ⟨k.1, hk⟩).2 else O_out
  refine ⟨f₀, O₀, evenViroPoly_totalDegree_le m L, ?_⟩
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  have hw₁ : q ∈ (O₀ k₁).W := (O₀ k₁).hγW hq₁
  have hw₂ : q ∈ (O₀ k₂).W := (O₀ k₂).hγW hq₂
  by_cases hk₁ : k₁.1 < N <;> by_cases hk₂ : k₂.1 < N
  · -- Both interior ovals.
    simp only [O₀, dite_eq_left hk₁] at hw₁
    simp only [O₀, dite_eq_left hk₂] at hw₂
    rw [hW_int] at hw₁ hw₂
    set p₁ := (equiv ⟨k₁.1, hk₁⟩).1
    set p₂ := (equiv ⟨k₂.1, hk₂⟩).1
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (Fin.ext (by
      have := congr_arg Fin.val (equiv.injective (Subtype.ext h)); simpa using this))
    by_cases hpar2 : Even p₁.2 ↔ Even p₂.2
    · by_cases hpar1 : Even p₁.1 ↔ Even p₂.1
      · -- Same quadrant: `hexQ (c₂ - c₁) ≥ 4`, contradicting `2 * (24/25)² + 2 * (24/25)² < 4`.
        set α := (hexLogInv L q.1 q.2).1
        set β := (hexLogInv L q.1 q.2).2
        have htri := hexQ_add_le (α - intCenterA m p₁.1 p₁.2) (β - intCenterB m p₁.1 p₁.2)
          (intCenterA m p₂.1 p₂.2 - α) (intCenterB m p₂.1 p₂.2 - β)
        have hsym : hexQ (intCenterA m p₂.1 p₂.2 - α) (intCenterB m p₂.1 p₂.2 - β) =
            hexQ (α - intCenterA m p₂.1 p₂.2) (β - intCenterB m p₂.1 p₂.2) := by
          unfold hexQ; ring
        have hsum1 : α - intCenterA m p₁.1 p₁.2 + (intCenterA m p₂.1 p₂.2 - α) =
            intCenterA m p₂.1 p₂.2 - intCenterA m p₁.1 p₁.2 := by ring
        have hsum2 : β - intCenterB m p₁.1 p₁.2 + (intCenterB m p₂.1 p₂.2 - β) =
            intCenterB m p₂.1 p₂.2 - intCenterB m p₁.1 p₁.2 := by ring
        rw [hsum1, hsum2, hsym] at htri
        have hsep := intCenter_same_parity_sep (equiv ⟨k₁.1, hk₁⟩).2 (equiv ⟨k₂.1, hk₂⟩).2
          hp_ne ⟨hpar1, hpar2⟩
        have h1 : hexQ (α - intCenterA m p₁.1 p₁.2) (β - intCenterB m p₁.1 p₁.2) < (24 / 25 : ℝ) ^ 2 :=
          hw₁.2.2
        have h2 : hexQ (α - intCenterA m p₂.1 p₂.2) (β - intCenterB m p₂.1 p₂.2) < (24 / 25 : ℝ) ^ 2 :=
          hw₂.2.2
        norm_num at h1 h2
        linarith
      · have hopp : (-1 : ℝ) ^ p₁.1 = -((-1 : ℝ) ^ p₂.1) := by
          rcases Nat.even_or_odd p₁.1 with h1 | h1 <;> rcases Nat.even_or_odd p₂.1 with h2 | h2
          · exfalso; exact hpar1 ⟨fun _ ↦ h2, fun _ ↦ h1⟩
          · rw [h1.neg_one_pow, h2.neg_one_pow]; norm_num
          · rw [h1.neg_one_pow, h2.neg_one_pow]
          · exfalso; exact hpar1 ⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr h1),
              fun h ↦ absurd h (Nat.not_even_iff_odd.mpr h2)⟩
        have h1 := hw₁.2.1; have h2 := hw₂.2.1; rw [hopp] at h1; linarith
    · have hopp : (-1 : ℝ) ^ p₁.2 = -((-1 : ℝ) ^ p₂.2) := by
        rcases Nat.even_or_odd p₁.2 with h1 | h1 <;> rcases Nat.even_or_odd p₂.2 with h2 | h2
        · exfalso; exact hpar2 ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        · rw [h1.neg_one_pow, h2.neg_one_pow]; norm_num
        · rw [h1.neg_one_pow, h2.neg_one_pow]
        · exfalso; exact hpar2 ⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr h1),
            fun h ↦ absurd h (Nat.not_even_iff_odd.mpr h2)⟩
      have h1 := hw₁.1; have h2 := hw₂.1; rw [hopp] at h1; linarith
  · -- `k₁` interior, `k₂` outer.
    simp only [O₀, dite_eq_left hk₁] at hw₁
    simp only [O₀, dite_eq_right hk₂] at hw₂
    rw [hW_int] at hw₁; rw [hW_out] at hw₂
    set p₁ := (equiv ⟨k₁.1, hk₁⟩).1
    have hj_even : Even p₁.2 := by
      rcases Nat.even_or_odd p₁.2 with h | h
      · exact h
      · exfalso; have h1 := hw₁.1; rw [h.neg_one_pow] at h1; linarith [hw₂.1]
    have hi_even : Even p₁.1 := by
      rcases Nat.even_or_odd p₁.1 with h | h
      · exact h
      · exfalso; have h1 := hw₁.2.1; rw [h.neg_one_pow] at h1; linarith [hw₂.2.1]
    have hlt := phiTri_lt_outerTarget_of_q1_interior heven (equiv ⟨k₁.1, hk₁⟩).2 hi_even hj_even hw₁.2.2
    linarith [hw₂.2.2]
  · -- `k₁` outer, `k₂` interior.
    simp only [O₀, dite_eq_right hk₁] at hw₁
    simp only [O₀, dite_eq_left hk₂] at hw₂
    rw [hW_out] at hw₁; rw [hW_int] at hw₂
    set p₂ := (equiv ⟨k₂.1, hk₂⟩).1
    have hj_even : Even p₂.2 := by
      rcases Nat.even_or_odd p₂.2 with h | h
      · exact h
      · exfalso; have h1 := hw₂.1; rw [h.neg_one_pow] at h1; linarith [hw₁.1]
    have hi_even : Even p₂.1 := by
      rcases Nat.even_or_odd p₂.1 with h | h
      · exact h
      · exfalso; have h1 := hw₂.2.1; rw [h.neg_one_pow] at h1; linarith [hw₁.2.1]
    have hlt := phiTri_lt_outerTarget_of_q1_interior heven (equiv ⟨k₂.1, hk₂⟩).2 hi_even hj_even hw₂.2.2
    linarith [hw₁.2.2]
  · -- Both outer: impossible since `k₁.1 = N = k₂.1` contradicts `k₁ ≠ k₂`.
    exact hne (Fin.ext (by omega))

end LogarithmicRigidity
