/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveHex

/-!
# Section 4: Odd-Degree Harnack Curves via Hexagonal Viro Polynomials

Proves `harnack_curve_exists_odd`: for every odd integer `m ≥ 3`, there exists a real polynomial
`f₀ ∈ ℝ[x, y]` of total degree at most `m` carrying `Hnodal m = (m - 1) * (m - 2) / 2` pairwise
disjoint `SmoothOval`s.

## Construction
For `L = 10 * (20 * (m + 1) ^ 3 + 1)`, we form the hexagonal Viro polynomial
`oddViroPoly m L = ∑_{i+j ≤ m} s(i, j) * exp(-L * Q(i, j)) * x^i * y^j`, where
`s(i, j) = -1` if `Even i ∧ Even j` and `+1` otherwise, and `Q(a, b) = a² + b² + ab`.
For each interior lattice point `(i₀, j₀)` (`1 ≤ i₀`, `1 ≤ j₀`, `i₀ + j₀ ≤ m - 1`),
in quadrant `(σx, σy) = ((-1)^j₀, (-1)^i₀)`, all six hexagonal neighbors lie in the triangle
and carry the opposite effective sign to `(i₀, j₀)`, so `smoothOval_of_hexStar` on `[2/5, 3/4]`
produces a `SmoothOval` contained in the `Q`-disk of radius `3/4` around `(i₀, j₀)`.
Distinct interior points either lie in different quadrants or satisfy `Q(i₁ - i₀, j₁ - j₀) ≥ 4`,
making all `(m - 1)(m - 2)/2` ovals pairwise disjoint.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. Lattice Triangles, Interior Points, and Cardinality -/

/-- Lattice triangle `{(i, j) ∈ ℕ² | i + j ≤ m}`. -/
def hexTri (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p ↦ p.1 + p.2 ≤ m)

/-- Interior lattice points `{(i, j) ∈ ℕ² | 1 ≤ i, 1 ≤ j, i + j ≤ m - 1}`. -/
def hexInt (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ m - 1)

lemma mem_hexTri {m : ℕ} {p : ℕ × ℕ} : p ∈ hexTri m ↔ p.1 + p.2 ≤ m := by
  simp only [hexTri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma mem_hexInt {m : ℕ} {p : ℕ × ℕ} :
    p ∈ hexInt m ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ m - 1 := by
  simp only [hexInt, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma hexTri_card_le (m : ℕ) : (hexTri m).card ≤ (m + 1) ^ 2 := by
  calc (hexTri m).card
      ≤ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).card := Finset.card_filter_le _ _
    _ = (m + 1) ^ 2 := by simp [Finset.card_product, sq]

lemma hexInt_card (m : ℕ) : (hexInt m).card = (m - 1) * (m - 2) / 2 := by
  induction m with
  | zero =>
    have : hexInt 0 = ∅ := by ext p; simp [mem_hexInt]; omega
    simp [this]
  | succ k ih =>
    by_cases hk : k < 2
    · have : hexInt (k + 1) = ∅ := by ext p; simp [mem_hexInt]; omega
      rw [this, Finset.card_empty]
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    · push Not at hk
      let diag : Finset (ℕ × ℕ) := (Finset.Ico 1 k).image (fun i ↦ (i, k - i))
      have hdisj : Disjoint (hexInt k) diag := by
        rw [Finset.disjoint_left]
        intro p hp hpd
        rw [mem_hexInt] at hp
        rcases Finset.mem_image.mp hpd with ⟨i, hi, rfl⟩
        rw [Finset.mem_Ico] at hi
        omega
      have hunion : hexInt (k + 1) = hexInt k ∪ diag := by
        ext p
        simp only [mem_hexInt, Finset.mem_union, diag, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hlt : p.1 + p.2 ≤ k - 1
          · exact Or.inl ⟨h1, h2, hlt⟩
          · refine Or.inr ⟨p.1, ⟨h1, by omega⟩, ?_⟩
            ext <;> dsimp <;> omega
        · rintro (⟨h1, h2, h3⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
          · exact ⟨h1, h2, by omega⟩
          · exact ⟨hi1, by omega, by omega⟩
      have hdiag_card : diag.card = k - 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using congr_arg Prod.fst h)]
        simp
      rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hdiag_card]
      have hsub : k + 1 - 1 = k := by omega
      have hsub2 : k + 1 - 2 = k - 1 := by omega
      rw [hsub, hsub2]
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      have h1 : (r + 1) * r / 2 + (r + 1) = (r + 2) * (r + 1) / 2 := by
        have hmul : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]
      simpa [Nat.add_sub_cancel] using h1

lemma Hnodal_odd {m : ℕ} (hodd : Odd m) : Hnodal m = (m - 1) * (m - 2) / 2 := by
  rcases hodd with ⟨k, rfl⟩
  unfold Hnodal aVal
  split_ifs with h
  · exfalso; exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h
  · rfl

/-! ## 2. Odd-Degree Hexagonal Viro Polynomial and Parity Table -/

/-- Sign function `s(i, j) = -1` when `i` and `j` are both even, `+1` otherwise. -/
def oddViroSign (i j : ℕ) : ℝ :=
  if Even i ∧ Even j then -1 else 1

/-- Standard hexagonal Viro polynomial of degree `≤ m` with parameter `L`. -/
noncomputable def oddViroPoly (m : ℕ) (L : ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ p ∈ hexTri m,
    C (oddViroSign p.1 p.2 * Real.exp (-L * hexQ (p.1 : ℝ) (p.2 : ℝ))) *
      (X 0) ^ p.1 * (X 1) ^ p.2

lemma oddViroPoly_totalDegree_le (m : ℕ) (L : ℝ) :
    (oddViroPoly m L).totalDegree ≤ m := by
  unfold oddViroPoly
  refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) ?_
  rw [Finset.sup_le_iff]
  intro p hp
  rw [mem_hexTri] at hp
  have h1 : (C (oddViroSign p.1 p.2 * Real.exp (-L * hexQ (p.1 : ℝ) (p.2 : ℝ))) *
      (X 0 : MvPolynomial (Fin 2) ℝ) ^ p.1).totalDegree ≤ p.1 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
  have h2 : ((X 1 : MvPolynomial (Fin 2) ℝ) ^ p.2).totalDegree ≤ p.2 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)

/-- Effective sign of monomial `(i, j)` in the quadrant `(σx, σy)` of center `(i₀, j₀)`. -/
def oddEffSign (i₀ j₀ i j : ℕ) : ℝ :=
  -(oddViroSign i₀ j₀ * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀)) *
    oddViroSign i j * (-1 : ℝ) ^ (j₀ * i + i₀ * j)

lemma oddEffSign_abs_one (i₀ j₀ i j : ℕ) : |oddEffSign i₀ j₀ i j| = 1 := by
  unfold oddEffSign oddViroSign
  split_ifs <;> simp [abs_mul, abs_neg]

lemma oddEffSign_center (i₀ j₀ : ℕ) : oddEffSign i₀ j₀ i₀ j₀ = -1 := by
  unfold oddEffSign oddViroSign
  split_ifs <;>
  · have h : (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀) * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨j₀ * i₀ + i₀ * j₀, by ring⟩
    nlinarith

private lemma oddEffSign_parity (i₀ j₀ i j : ℕ) :
    oddEffSign i₀ j₀ i j =
      if (Even i ↔ Even i₀) ∧ (Even j ↔ Even j₀) then -1 else 1 := by
  have hpow0 : (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀) = 1 :=
    Even.neg_one_pow ⟨i₀ * j₀, by ring⟩
  have hpow1 : (-1 : ℝ) ^ (j₀ * i + i₀ * j) =
      ((-1 : ℝ) ^ j₀) ^ i * ((-1 : ℝ) ^ i₀) ^ j := by
    rw [pow_add, pow_mul, pow_mul]
  unfold oddEffSign oddViroSign
  rw [hpow0, hpow1]
  rcases Nat.even_or_odd i₀ with hi₀ | hi₀ <;>
  rcases Nat.even_or_odd j₀ with hj₀ | hj₀ <;>
  rcases Nat.even_or_odd i with hi | hi <;>
  rcases Nat.even_or_odd j with hj | hj <;>
  simp [hi₀, hj₀, hi, hj, hi₀.neg_one_pow, hj₀.neg_one_pow, hi.neg_one_pow, hj.neg_one_pow,
    Nat.not_even_iff_odd.mpr]

private lemma oddEffSign_eq_one_of_parity_ne {i₀ j₀ i j : ℕ}
    (h : ¬ ((Even i ↔ Even i₀) ∧ (Even j ↔ Even j₀))) :
    oddEffSign i₀ j₀ i j = 1 := by
  rw [oddEffSign_parity, if_neg h]

private lemma oddEffSign_nbrs {i₀ j₀ i j : ℕ}
    (h : ((i : ℤ) - i₀ = 1 ∧ (j : ℤ) - j₀ = 0) ∨
         ((i : ℤ) - i₀ = -1 ∧ (j : ℤ) - j₀ = 0) ∨
         ((i : ℤ) - i₀ = 0 ∧ (j : ℤ) - j₀ = 1) ∨
         ((i : ℤ) - i₀ = 0 ∧ (j : ℤ) - j₀ = -1) ∨
         ((i : ℤ) - i₀ = 1 ∧ (j : ℤ) - j₀ = -1) ∨
         ((i : ℤ) - i₀ = -1 ∧ (j : ℤ) - j₀ = 1)) :
    oddEffSign i₀ j₀ i j = 1 := by
  apply oddEffSign_eq_one_of_parity_ne
  rintro ⟨hi, hj⟩
  rw [Nat.even_iff, Nat.even_iff] at hi hj
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-! ## 3. Monomial Evaluation and Normalized Radial Derivative Identities -/

private lemma eval_pderiv0_X0_pow_mul (x y : ℝ) (i : ℕ) :
    MvPolynomial.eval ![x, y] (pderiv 0 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ i)) * x =
      (i : ℝ) * x ^ i := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      pderiv_X_self, eval_X, eval_one, Matrix.cons_val_zero]
    push_cast
    have := congr_arg (· * x) ih
    ring_nf at this ⊢
    linarith

private lemma eval_pderiv0_X1_pow (x y : ℝ) (j : ℕ) :
    MvPolynomial.eval ![x, y] (pderiv 0 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ j)) = 0 := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, ih]
    ring

private lemma eval_pderiv1_X1_pow_mul (x y : ℝ) (j : ℕ) :
    MvPolynomial.eval ![x, y] (pderiv 1 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ j)) * y =
      (j : ℝ) * y ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      pderiv_X_self, eval_X, eval_one, Matrix.cons_val_one]
    push_cast
    have := congr_arg (· * y) ih
    ring_nf at this ⊢
    linarith

private lemma eval_pderiv1_X0_pow (x y : ℝ) (i : ℕ) :
    MvPolynomial.eval ![x, y] (pderiv 1 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ i)) = 0 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, ih]
    ring

private lemma eval_monomial_hexLogMap (σx σy L α β : ℝ) (i j : ℕ) :
    Real.exp (-L * hexQ (i : ℝ) (j : ℝ)) *
      (hexLogMap σx σy L α β).1 ^ i * (hexLogMap σx σy L α β).2 ^ j =
      σx ^ i * σy ^ j * Real.exp (L * hexQ α β) *
        Real.exp (-L * hexQ ((i : ℝ) - α) ((j : ℝ) - β)) := by
  simp only [hexLogMap, mul_pow, ← Real.exp_nat_mul]
  have hsq := hexQ_complete_square (i : ℝ) (j : ℝ) α β
  have hexp :
      Real.exp (-L * hexQ (i : ℝ) (j : ℝ)) *
        Real.exp ((i : ℝ) * (L * (2 * α + β))) *
        Real.exp ((j : ℝ) * (L * (α + 2 * β))) =
      Real.exp (L * hexQ α β) * Real.exp (-L * hexQ ((i : ℝ) - α) ((j : ℝ) - β)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination L * hsq
  calc Real.exp (-L * hexQ (i : ℝ) (j : ℝ)) *
        (σx ^ i * Real.exp ((i : ℝ) * (L * (2 * α + β)))) *
        (σy ^ j * Real.exp ((j : ℝ) * (L * (α + 2 * β))))
      = σx ^ i * σy ^ j *
          (Real.exp (-L * hexQ (i : ℝ) (j : ℝ)) *
            Real.exp ((i : ℝ) * (L * (2 * α + β))) *
            Real.exp ((j : ℝ) * (L * (α + 2 * β)))) := by ring
    _ = σx ^ i * σy ^ j *
          (Real.exp (L * hexQ α β) * Real.exp (-L * hexQ ((i : ℝ) - α) ((j : ℝ) - β))) := by
        rw [hexp]
    _ = σx ^ i * σy ^ j * Real.exp (L * hexQ α β) *
          Real.exp (-L * hexQ ((i : ℝ) - α) ((j : ℝ) - β)) := by ring

private lemma eval_oddViroPoly_hexLogMap (m i₀ j₀ : ℕ) (L α β : ℝ) :
    let σx : ℝ := (-1 : ℝ) ^ j₀
    let σy : ℝ := (-1 : ℝ) ^ i₀
    let sgn : ℝ := -(oddViroSign i₀ j₀ * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀))
    let p := hexLogMap σx σy L α β
    sgn * MvPolynomial.eval ![p.1, p.2] (oddViroPoly m L) =
      Real.exp (L * hexQ α β) *
        ∑ q ∈ hexTri m, oddEffSign i₀ j₀ q.1 q.2 *
          Real.exp (-L * hexQ ((q.1 : ℝ) - α) ((q.2 : ℝ) - β)) := by
  intro σx σy sgn p
  unfold oddViroPoly
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [map_mul, eval_C, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hmon := eval_monomial_hexLogMap σx σy L α β q.1 q.2
  have hpow : σx ^ q.1 * σy ^ q.2 = (-1 : ℝ) ^ (j₀ * q.1 + i₀ * q.2) := by
    simp only [σx, σy, ← pow_mul, ← pow_add]
  unfold oddEffSign
  calc sgn * (oddViroSign q.1 q.2 * Real.exp (-L * hexQ (q.1 : ℝ) (q.2 : ℝ)) *
          p.1 ^ q.1 * p.2 ^ q.2)
      = sgn * oddViroSign q.1 q.2 *
          (Real.exp (-L * hexQ (q.1 : ℝ) (q.2 : ℝ)) * p.1 ^ q.1 * p.2 ^ q.2) := by ring
    _ = sgn * oddViroSign q.1 q.2 *
          (σx ^ q.1 * σy ^ q.2 * Real.exp (L * hexQ α β) *
            Real.exp (-L * hexQ ((q.1 : ℝ) - α) ((q.2 : ℝ) - β))) := by rw [hmon]
    _ = Real.exp (L * hexQ α β) *
          (sgn * oddViroSign q.1 q.2 * (-1 : ℝ) ^ (j₀ * q.1 + i₀ * q.2) *
            Real.exp (-L * hexQ ((q.1 : ℝ) - α) ((q.2 : ℝ) - β))) := by rw [hpow]; ring

private lemma deriv_oddViroPoly_hexLogMap (m i₀ j₀ : ℕ) (L α β uA uB : ℝ) :
    let σx : ℝ := (-1 : ℝ) ^ j₀
    let σy : ℝ := (-1 : ℝ) ^ i₀
    let sgn : ℝ := -(oddViroSign i₀ j₀ * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀))
    let p := hexLogMap σx σy L α β
    sgn * (
      MvPolynomial.eval ![p.1, p.2] (pderiv 0 (oddViroPoly m L)) * (p.1 * (L * (2 * uA + uB))) +
      MvPolynomial.eval ![p.1, p.2] (pderiv 1 (oddViroPoly m L)) * (p.2 * (L * (uA + 2 * uB))) -
      L * hexInner α β uA uB * MvPolynomial.eval ![p.1, p.2] (oddViroPoly m L)) =
    L * Real.exp (L * hexQ α β) *
      ∑ q ∈ hexTri m, oddEffSign i₀ j₀ q.1 q.2 *
        hexInner ((q.1 : ℝ) - α) ((q.2 : ℝ) - β) uA uB *
        Real.exp (-L * hexQ ((q.1 : ℝ) - α) ((q.2 : ℝ) - β)) := by
  intro σx σy sgn p
  unfold oddViroPoly
  rw [map_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  set c : ℝ := oddViroSign q.1 q.2 * Real.exp (-L * hexQ (q.1 : ℝ) (q.2 : ℝ))
  have hd0 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 0 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) * p.1 =
      (q.1 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul, eval_C,
      map_add, map_mul, map_mul, eval_pderiv0_X1_pow, mul_zero, add_zero]
    have hx := eval_pderiv0_X0_pow_mul p.1 p.2 q.1
    simp only [map_pow, eval_X, Matrix.cons_val_one]
    calc c * (MvPolynomial.eval ![p.1, p.2] (pderiv 0 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1)) *
            p.2 ^ q.2) * p.1
        = c * (MvPolynomial.eval ![p.1, p.2] (pderiv 0 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1)) *
            p.1) * p.2 ^ q.2 := by ring
      _ = c * ((q.1 : ℝ) * p.1 ^ q.1) * p.2 ^ q.2 := by rw [hx]
      _ = (q.1 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by ring
  have hd1 : MvPolynomial.eval ![p.1, p.2]
      (pderiv 1 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) * p.2 =
      (q.2 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul, eval_C,
      map_add, map_mul, map_mul, eval_pderiv1_X0_pow, zero_mul, zero_add]
    have hy := eval_pderiv1_X1_pow_mul p.1 p.2 q.2
    simp only [map_pow, eval_X, Matrix.cons_val_zero]
    calc c * (p.1 ^ q.1 * MvPolynomial.eval ![p.1, p.2]
            (pderiv 1 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ q.2))) * p.2
        = c * p.1 ^ q.1 * (MvPolynomial.eval ![p.1, p.2]
            (pderiv 1 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ q.2)) * p.2) := by ring
      _ = c * p.1 ^ q.1 * ((q.2 : ℝ) * p.2 ^ q.2) := by rw [hy]
      _ = (q.2 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by ring
  have hev : MvPolynomial.eval ![p.1, p.2]
      (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2) =
      c * p.1 ^ q.1 * p.2 ^ q.2 := by
    simp only [map_mul, eval_C, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hmon := eval_monomial_hexLogMap σx σy L α β q.1 q.2
  have hpow : σx ^ q.1 * σy ^ q.2 = (-1 : ℝ) ^ (j₀ * q.1 + i₀ * q.2) := by
    simp only [σx, σy, ← pow_mul, ← pow_add]
  have hc_eq : c * p.1 ^ q.1 * p.2 ^ q.2 =
      oddViroSign q.1 q.2 * (-1 : ℝ) ^ (j₀ * q.1 + i₀ * q.2) * Real.exp (L * hexQ α β) *
        Real.exp (-L * hexQ ((q.1 : ℝ) - α) ((q.2 : ℝ) - β)) := by
    dsimp only [c]
    calc oddViroSign q.1 q.2 * Real.exp (-L * hexQ (q.1 : ℝ) (q.2 : ℝ)) * p.1 ^ q.1 * p.2 ^ q.2
        = oddViroSign q.1 q.2 *
            (Real.exp (-L * hexQ (q.1 : ℝ) (q.2 : ℝ)) * p.1 ^ q.1 * p.2 ^ q.2) := by ring
      _ = oddViroSign q.1 q.2 *
            (σx ^ q.1 * σy ^ q.2 * Real.exp (L * hexQ α β) *
              Real.exp (-L * hexQ ((q.1 : ℝ) - α) ((q.2 : ℝ) - β))) := by rw [hmon]
      _ = oddViroSign q.1 q.2 * (-1 : ℝ) ^ (j₀ * q.1 + i₀ * q.2) * Real.exp (L * hexQ α β) *
            Real.exp (-L * hexQ ((q.1 : ℝ) - α) ((q.2 : ℝ) - β)) := by rw [hpow]; ring
  have hlin : (q.1 : ℝ) * (2 * uA + uB) + (q.2 : ℝ) * (uA + 2 * uB) - hexInner α β uA uB =
      hexInner ((q.1 : ℝ) - α) ((q.2 : ℝ) - β) uA uB := by
    unfold hexInner; ring
  have hstep :
      MvPolynomial.eval ![p.1, p.2]
          (pderiv 0 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) *
          (p.1 * (L * (2 * uA + uB))) +
      MvPolynomial.eval ![p.1, p.2]
          (pderiv 1 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) *
          (p.2 * (L * (uA + 2 * uB))) -
      L * hexInner α β uA uB *
          MvPolynomial.eval ![p.1, p.2]
            (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2) =
      L * hexInner ((q.1 : ℝ) - α) ((q.2 : ℝ) - β) uA uB * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
    have h1 : MvPolynomial.eval ![p.1, p.2]
        (pderiv 0 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) *
        (p.1 * (L * (2 * uA + uB))) =
        L * ((q.1 : ℝ) * (2 * uA + uB)) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
      calc _ = (MvPolynomial.eval ![p.1, p.2]
              (pderiv 0 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) * p.1) *
              (L * (2 * uA + uB)) := by ring
        _ = (q.1 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) * (L * (2 * uA + uB)) := by rw [hd0]
        _ = _ := by ring
    have h2 : MvPolynomial.eval ![p.1, p.2]
        (pderiv 1 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) *
        (p.2 * (L * (uA + 2 * uB))) =
        L * ((q.2 : ℝ) * (uA + 2 * uB)) * (c * p.1 ^ q.1 * p.2 ^ q.2) := by
      calc _ = (MvPolynomial.eval ![p.1, p.2]
              (pderiv 1 (C c * (X 0 : MvPolynomial (Fin 2) ℝ) ^ q.1 * (X 1) ^ q.2)) * p.2) *
              (L * (uA + 2 * uB)) := by ring
        _ = (q.2 : ℝ) * (c * p.1 ^ q.1 * p.2 ^ q.2) * (L * (uA + 2 * uB)) := by rw [hd1]
        _ = _ := by ring
    rw [h1, h2, hev]
    linear_combination L * (c * p.1 ^ q.1 * p.2 ^ q.2) * hlin
  rw [hstep, hc_eq]
  unfold oddEffSign
  ring

/-! ## 4. Hexagonal Lattice Geometry and Analytic Margins -/

/-- For every angle `θ`, one of the six hexagonal unit lattice vectors has `hexInner ≥ √3`. -/
lemma exists_hexNbr_inner_ge_sqrt3 (θ : ℝ) :
    ∃ d : ℤ × ℤ,
      (d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) ∨ d = (1, -1) ∨ d = (-1, 1)) ∧
      Real.sqrt 3 ≤ hexInner (d.1 : ℝ) (d.2 : ℝ) (hexDirA θ) (hexDirB θ) := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h10 : hexInner 1 0 (hexDirA θ) (hexDirB θ) = 2 * Real.cos θ := by
    unfold hexInner hexDirA hexDirB; ring
  have hm10 : hexInner (-1) 0 (hexDirA θ) (hexDirB θ) = -(2 * Real.cos θ) := by
    unfold hexInner hexDirA hexDirB; ring
  have h01 : hexInner 0 1 (hexDirA θ) (hexDirB θ) = Real.cos θ + Real.sqrt 3 * Real.sin θ := by
    unfold hexInner hexDirA hexDirB
    field_simp [ne_of_gt h3pos]
    linear_combination -Real.sin θ * h3sq
  have h0m1 : hexInner 0 (-1) (hexDirA θ) (hexDirB θ) =
      -(Real.cos θ + Real.sqrt 3 * Real.sin θ) := by
    unfold hexInner hexDirA hexDirB
    field_simp [ne_of_gt h3pos]
    linear_combination Real.sin θ * h3sq
  have h1m1 : hexInner 1 (-1) (hexDirA θ) (hexDirB θ) = Real.cos θ - Real.sqrt 3 * Real.sin θ := by
    unfold hexInner hexDirA hexDirB
    field_simp [ne_of_gt h3pos]
    linear_combination Real.sin θ * h3sq
  have hm11 : hexInner (-1) 1 (hexDirA θ) (hexDirB θ) =
      -(Real.cos θ - Real.sqrt 3 * Real.sin θ) := by
    unfold hexInner hexDirA hexDirB
    field_simp [ne_of_gt h3pos]
    linear_combination -Real.sin θ * h3sq
  by_cases hc : Real.sqrt 3 ≤ 2 * |Real.cos θ|
  · rcases le_or_gt 0 (Real.cos θ) with hcp | hcn
    · refine ⟨(1, 0), Or.inl rfl, ?_⟩
      rw [abs_of_nonneg hcp] at hc; simpa [h10] using hc
    · refine ⟨(-1, 0), Or.inr (Or.inl rfl), ?_⟩
      rw [abs_of_neg hcn] at hc; simpa [hm10] using hc
  · push Not at hc
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hc_sq : |Real.cos θ| ^ 2 < 3 / 4 := by
      have h1 : (2 * |Real.cos θ|) ^ 2 < Real.sqrt 3 ^ 2 := by
        nlinarith [abs_nonneg (Real.cos θ), h3pos]
      rw [h3sq] at h1; linarith
    have hs_sq : 1 / 4 < |Real.sin θ| ^ 2 := by
      rw [sq_abs] at hc_sq ⊢; linarith
    have hlt : |Real.cos θ| < Real.sqrt 3 * |Real.sin θ| := by
      have h1 : |Real.cos θ| ^ 2 < (Real.sqrt 3 * |Real.sin θ|) ^ 2 := by
        calc |Real.cos θ| ^ 2 < 3 / 4 := hc_sq
          _ = 3 * (1 / 4) := by ring
          _ < 3 * |Real.sin θ| ^ 2 := by linarith
          _ = (Real.sqrt 3 * |Real.sin θ|) ^ 2 := by rw [mul_pow, h3sq]
      nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ), h3pos]
    have hsum_sq : 3 ≤ (|Real.cos θ| + Real.sqrt 3 * |Real.sin θ|) ^ 2 := by
      have hdiff : (|Real.cos θ| + Real.sqrt 3 * |Real.sin θ|) ^ 2 - 3 =
          2 * |Real.cos θ| * (Real.sqrt 3 * |Real.sin θ| - |Real.cos θ|) := by
        have habs : |Real.cos θ| ^ 2 + |Real.sin θ| ^ 2 = 1 := by
          rw [sq_abs, sq_abs]; exact hcs
        linear_combination (|Real.sin θ| ^ 2) * h3sq + 3 * habs
      have : 0 ≤ 2 * |Real.cos θ| * (Real.sqrt 3 * |Real.sin θ| - |Real.cos θ|) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hsum : Real.sqrt 3 ≤ |Real.cos θ| + Real.sqrt 3 * |Real.sin θ| := by
      nlinarith [h3pos, h3sq, abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
    rcases le_or_gt 0 (Real.cos θ) with hcp | hcn <;>
    rcases le_or_gt 0 (Real.sin θ) with hsp | hsn
    · refine ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [abs_of_nonneg hcp, abs_of_nonneg hsp] at hsum; simpa [h01] using hsum
    · refine ⟨(1, -1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      rw [abs_of_nonneg hcp, abs_of_neg hsn] at hsum; rw [h1m1]; linarith
    · refine ⟨(-1, 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
      rw [abs_of_neg hcn, abs_of_nonneg hsp] at hsum; rw [hm11]; linarith
    · refine ⟨(0, -1), Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      rw [abs_of_neg hcn, abs_of_neg hsn] at hsum; rw [h0m1]; linarith

/-- Integer lattice points `(a, b) ≠ (0, 0)` satisfy `hexQ a b ≥ 1`. -/
lemma hexQ_int_ge_one {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ hexQ (a : ℝ) (b : ℝ) := by
  have hint : (1 : ℤ) ≤ a ^ 2 + b ^ 2 + a * b := by
    have h4 : 4 * (a ^ 2 + b ^ 2 + a * b) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
    have hpos : 0 < (2 * a + b) ^ 2 + 3 * b ^ 2 := by
      by_cases hb : b = 0
      · subst hb
        have ha : a ≠ 0 := hne.resolve_right (by simp)
        nlinarith [sq_pos_of_ne_zero ha]
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (2 * a + b)]
    omega
  unfold hexQ; exact_mod_cast hint

/-- Integer lattice points with `hexQ a b > 1` satisfy `hexQ a b ≥ 3` (2 is not represented). -/
lemma hexQ_int_ge_three {a b : ℤ} (hgt : (1 : ℤ) < a ^ 2 + b ^ 2 + a * b) :
    (3 : ℝ) ≤ hexQ (a : ℝ) (b : ℝ) := by
  have hne2 : a ^ 2 + b ^ 2 + a * b ≠ 2 := by
    intro h2
    have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 8 := by linarith
    have hb2 : b ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * a + b)]
    have hb_bd : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
    have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · have h5 : (2 * a - 1) ^ 2 = 5 := by linarith
      have hbd : -2 ≤ 2 * a - 1 ∧ 2 * a - 1 ≤ 2 := by constructor <;> nlinarith
      have ha_cases : a = 0 ∨ a = 1 := by omega
      rcases ha_cases with rfl | rfl <;> norm_num at h5
    · have h2a : a ^ 2 = 2 := by linarith
      have hbd : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
      have ha_cases : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      rcases ha_cases with rfl | rfl | rfl <;> norm_num at h2a
    · have h5 : (2 * a + 1) ^ 2 = 5 := by linarith
      have hbd : -2 ≤ 2 * a + 1 ∧ 2 * a + 1 ≤ 2 := by constructor <;> nlinarith
      have ha_cases : a = -1 ∨ a = 0 := by omega
      rcases ha_cases with rfl | rfl <;> norm_num at h5
  have hge3 : (3 : ℤ) ≤ a ^ 2 + b ^ 2 + a * b := by omega
  unfold hexQ; exact_mod_cast hge3

/-- Lower bound `hexQ (da - r uA) (db - r uB) ≥ (√(hexQ da db) - r)²` for unit `u`. -/
lemma hexQ_sub_dir_ge (da db r θ : ℝ) (hr : 0 ≤ r) :
    (Real.sqrt (hexQ da db) - r) ^ 2 ≤
      hexQ (da - r * hexDirA θ) (db - r * hexDirB θ) := by
  have hQ : hexQ (da - r * hexDirA θ) (db - r * hexDirB θ) =
      hexQ da db + r ^ 2 - r * hexInner da db (hexDirA θ) (hexDirB θ) := by
    have hu := hexQ_hexDir θ
    unfold hexQ at hu ⊢; unfold hexInner
    linear_combination r ^ 2 * hu
  have hcs := abs_hexInner_le_two_mul_sqrt da db (hexDirA θ) (hexDirB θ)
  rw [hexQ_hexDir θ, mul_one] at hcs
  have hle : hexInner da db (hexDirA θ) (hexDirB θ) ≤ 2 * Real.sqrt (hexQ da db) :=
    (le_abs_self _).trans hcs
  have hsq : Real.sqrt (hexQ da db) ^ 2 = hexQ da db := Real.sq_sqrt (hexQ_nonneg da db)
  rw [hQ]
  nlinarith

/-- Parallelogram triangle inequality for `hexQ`: `hexQ (a + c) (b + d) ≤ 2 Q(a,b) + 2 Q(c,d)`. -/
lemma hexQ_add_le (a b c d : ℝ) :
    hexQ (a + c) (b + d) ≤ 2 * hexQ a b + 2 * hexQ c d := by
  have h := hexQ_nonneg (a - c) (b - d)
  unfold hexQ at h ⊢
  linarith

private lemma sqrt_three_gt_seventeen_tenths : (17 / 10 : ℝ) < Real.sqrt 3 := by
  have h1 : (17 / 10 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-! ## 5. Main Theorem for Odd `m ≥ 3` -/

/-- For every odd `m ≥ 3`, there exists a real polynomial `f₀` of degree `≤ m` carrying
`Hnodal m = (m - 1) * (m - 2) / 2` pairwise disjoint `SmoothOval`s. -/
set_option maxHeartbeats 1200000 in
theorem harnack_curve_exists_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ∃ (f₀ : MvPolynomial (Fin 2) ℝ) (O₀ : Fin (Hnodal m) → SmoothOval f₀),
      f₀.totalDegree ≤ m ∧
      (∀ i j : Fin (Hnodal m), i ≠ j →
        Disjoint (Set.range (O₀ i).γ) (Set.range (O₀ j).γ)) := by
  let L : ℝ := 10 * (20 * ((m : ℝ) + 1) ^ 3 + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hL_pos : 0 < L := by positivity
  have hL_div10 : 20 * ((m : ℝ) + 1) ^ 3 < Real.exp (L / 10) := by
    have hlt := Real.add_one_lt_exp (by positivity : L / 10 ≠ 0)
    have : L / 10 = 20 * ((m : ℝ) + 1) ^ 3 + 1 := by dsimp only [L]; ring
    linarith
  have hL_div5 : ((m : ℝ) + 1) ^ 2 < Real.exp (L / 5) := by
    have h1 : Real.exp (L / 10) ≤ Real.exp (L / 5) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : ((m : ℝ) + 1) ^ 2 ≤ 20 * ((m : ℝ) + 1) ^ 3 := by nlinarith
    linarith
  have hL_div4 : ((m : ℝ) + 1) ^ 2 < Real.exp (L / 4) := by
    have h1 : Real.exp (L / 10) ≤ Real.exp (L / 4) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : ((m : ℝ) + 1) ^ 2 ≤ 20 * ((m : ℝ) + 1) ^ 3 := by nlinarith
    linarith
  let f₀ : MvPolynomial (Fin 2) ℝ := oddViroPoly m L
  -- Construct a `SmoothOval f₀` for each interior lattice point `(i₀, j₀) ∈ hexInt m`.
  have hoval : ∀ p ∈ hexInt m, ∃ O : SmoothOval f₀,
      O.W = {q : ℝ × ℝ | 0 < (-1 : ℝ) ^ p.2 * q.1 ∧ 0 < (-1 : ℝ) ^ p.1 * q.2 ∧
        hexQ ((hexLogInv L q.1 q.2).1 - (p.1 : ℝ)) ((hexLogInv L q.1 q.2).2 - (p.2 : ℝ)) <
          (3 / 4 : ℝ) ^ 2} := by
    intro p hp
    rcases p with ⟨i₀, j₀⟩
    rw [mem_hexInt] at hp
    rcases hp with ⟨hi₀, hj₀, hij₀⟩
    have hp_tri : (i₀, j₀) ∈ hexTri m := mem_hexTri.mpr (by omega)
    let σx : ℝ := (-1 : ℝ) ^ j₀
    let σy : ℝ := (-1 : ℝ) ^ i₀
    let sgn : ℝ := -(oddViroSign i₀ j₀ * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀))
    have hσx : σx = 1 ∨ σx = -1 := neg_one_pow_eq_or ℝ j₀
    have hσy : σy = 1 ∨ σy = -1 := neg_one_pow_eq_or ℝ i₀
    have hsgn : sgn = 1 ∨ sgn = -1 := by
      dsimp only [sgn, oddViroSign]
      rcases neg_one_pow_eq_or ℝ (j₀ * i₀ + i₀ * j₀) with h | h <;>
        split_ifs <;> simp [h]
    -- Apply `smoothOval_of_hexStar` on `[2/5, 3/4]`.
    obtain ⟨O, _, hW, _⟩ := smoothOval_of_hexStar f₀ σx σy sgn L (i₀ : ℝ) (j₀ : ℝ)
      (2 / 5) (3 / 4) hσx hσy hsgn hL_pos (by norm_num) (by norm_num)
      -- 1. `hneg`: strictly negative on `r ∈ [0, 2/5]`.
      (fun θ r hr ↦ by
        have hev := eval_oddViroPoly_hexLogMap m i₀ j₀ L
          ((i₀ : ℝ) + r * hexDirA θ) ((j₀ : ℝ) + r * hexDirB θ)
        dsimp only at hev
        change sgn * MvPolynomial.eval _ f₀ < 0
        rw [hev]
        apply mul_neg_of_pos_of_neg (Real.exp_pos _)
        have hsplit := Finset.add_sum_erase (hexTri m)
          (fun q ↦ oddEffSign i₀ j₀ q.1 q.2 *
            Real.exp (-L * hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
              ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)))) hp_tri
        rw [← hsplit]
        have hcenter : oddEffSign i₀ j₀ i₀ j₀ *
            Real.exp (-L * hexQ ((i₀ : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
              ((j₀ : ℝ) - ((j₀ : ℝ) + r * hexDirB θ))) = -Real.exp (-L * r ^ 2) := by
          rw [oddEffSign_center]
          have hQ0 : hexQ ((i₀ : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
              ((j₀ : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)) = r ^ 2 := by
            have hu := hexQ_hexDir θ; unfold hexQ at hu ⊢; linear_combination r ^ 2 * hu
          rw [hQ0]; ring
        rw [hcenter]
        have hrest_le : ∑ q ∈ (hexTri m).erase (i₀, j₀),
            oddEffSign i₀ j₀ q.1 q.2 *
              Real.exp (-L * hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
                ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ))) ≤
            ((hexTri m).card : ℝ) * Real.exp (-L * (r ^ 2 + 1 / 5)) := by
          calc ∑ q ∈ (hexTri m).erase (i₀, j₀), _
              ≤ ∑ _q ∈ (hexTri m).erase (i₀, j₀), Real.exp (-L * (r ^ 2 + 1 / 5)) := by
                refine Finset.sum_le_sum fun q hq ↦ ?_
                have hne : q ≠ (i₀, j₀) := (Finset.mem_erase.mp hq).1
                have hneZ : (q.1 : ℤ) - i₀ ≠ 0 ∨ (q.2 : ℤ) - j₀ ≠ 0 := by
                  by_contra h0; push Not at h0
                  apply hne; ext <;> omega
                have hQge1 : (1 : ℝ) ≤ hexQ (((q.1 : ℤ) - i₀ : ℤ) : ℝ) (((q.2 : ℤ) - j₀ : ℤ) : ℝ) :=
                  hexQ_int_ge_one hneZ
                have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) := by
                  have : (1 : ℝ) ≤ hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) := by
                    simpa using hQge1
                  simpa using Real.sqrt_le_sqrt this
                have hsub_ge := hexQ_sub_dir_ge ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) r θ hr.1
                have hQlb : r ^ 2 + 1 / 5 ≤
                    hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
                      ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)) := by
                  have h1 : ((q.1 : ℝ) - i₀) - r * hexDirA θ =
                      (q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ) := by ring
                  have h2 : ((q.2 : ℝ) - j₀) - r * hexDirB θ =
                      (q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ) := by ring
                  rw [h1, h2] at hsub_ge
                  have hr2 : r ≤ 2 / 5 := hr.2
                  nlinarith [hr.1]
                have hsign : oddEffSign i₀ j₀ q.1 q.2 ≤ 1 := by
                  have := oddEffSign_abs_one i₀ j₀ q.1 q.2
                  exact (le_abs_self _).trans this.le
                calc oddEffSign i₀ j₀ q.1 q.2 *
                      Real.exp (-L * hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
                        ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)))
                    ≤ 1 * Real.exp (-L * hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
                        ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ))) :=
                      mul_le_mul_of_nonneg_right hsign (Real.exp_pos _).le
                  _ ≤ Real.exp (-L * (r ^ 2 + 1 / 5)) := by
                      rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
            _ = (((hexTri m).erase (i₀, j₀)).card : ℝ) * Real.exp (-L * (r ^ 2 + 1 / 5)) := by
                simp
            _ ≤ ((hexTri m).card : ℝ) * Real.exp (-L * (r ^ 2 + 1 / 5)) := by
                have hc : ((hexTri m).erase (i₀, j₀)).card ≤ (hexTri m).card :=
                  Finset.card_erase_le
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le
        have hcard : ((hexTri m).card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
          exact_mod_cast hexTri_card_le m
        have hfac : Real.exp (-L * (r ^ 2 + 1 / 5)) =
            Real.exp (-L * r ^ 2) * Real.exp (-(L / 5)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsmall : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 5)) < 1 := by
          rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; linarith
        have hlt_rest : ((hexTri m).card : ℝ) * Real.exp (-L * (r ^ 2 + 1 / 5)) <
            Real.exp (-L * r ^ 2) := by
          rw [hfac]
          calc ((hexTri m).card : ℝ) * (Real.exp (-L * r ^ 2) * Real.exp (-(L / 5)))
              = Real.exp (-L * r ^ 2) * (((hexTri m).card : ℝ) * Real.exp (-(L / 5))) := by ring
            _ ≤ Real.exp (-L * r ^ 2) * (((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 5))) := by gcongr
            _ < Real.exp (-L * r ^ 2) * 1 := mul_lt_mul_of_pos_left hsmall (Real.exp_pos _)
            _ = Real.exp (-L * r ^ 2) := mul_one _
        linarith)
      -- 2. `hpos`: strictly positive at `R = 3/4`.
      (fun θ ↦ by
        have hev := eval_oddViroPoly_hexLogMap m i₀ j₀ L
          ((i₀ : ℝ) + (3 / 4) * hexDirA θ) ((j₀ : ℝ) + (3 / 4) * hexDirB θ)
        dsimp only at hev
        change 0 < sgn * MvPolynomial.eval _ f₀
        rw [hev]
        apply mul_pos (Real.exp_pos _)
        obtain ⟨d, hd_mem, hd_in⟩ := exists_hexNbr_inner_ge_sqrt3 θ
        let qstar : ℕ × ℕ := ((i₀ + d.1).toNat, (j₀ + d.2).toNat)
        have hqs_eq : (qstar.1 : ℤ) - i₀ = d.1 ∧ (qstar.2 : ℤ) - j₀ = d.2 := by
          rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨by dsimp [qstar]; omega, by dsimp [qstar]; omega⟩
        have hqs_tri : qstar ∈ hexTri m := by
          rw [mem_hexTri]
          rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [qstar] <;> omega
        have hqs_sign : oddEffSign i₀ j₀ qstar.1 qstar.2 = 1 := by
          apply oddEffSign_nbrs
          rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl hqs_eq
          · exact Or.inr (Or.inl hqs_eq)
          · exact Or.inr (Or.inr (Or.inl hqs_eq))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hqs_eq)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqs_eq))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hqs_eq))))
        have hqs_Q : hexQ ((qstar.1 : ℝ) - ((i₀ : ℝ) + (3 / 4) * hexDirA θ))
            ((qstar.2 : ℝ) - ((j₀ : ℝ) + (3 / 4) * hexDirB θ)) ≤ 23 / 80 := by
          have hdQ : hexQ (d.1 : ℝ) (d.2 : ℝ) = 1 := by
            rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold hexQ; norm_num)
          have h1 : (qstar.1 : ℝ) - ((i₀ : ℝ) + (3 / 4) * hexDirA θ) =
              (d.1 : ℝ) - (3 / 4) * hexDirA θ := by
            have : (qstar.1 : ℝ) - (i₀ : ℝ) = (d.1 : ℝ) := by exact_mod_cast hqs_eq.1
            linarith
          have h2 : (qstar.2 : ℝ) - ((j₀ : ℝ) + (3 / 4) * hexDirB θ) =
              (d.2 : ℝ) - (3 / 4) * hexDirB θ := by
            have : (qstar.2 : ℝ) - (j₀ : ℝ) = (d.2 : ℝ) := by exact_mod_cast hqs_eq.2
            linarith
          rw [h1, h2]
          have hexp : hexQ ((d.1 : ℝ) - (3 / 4) * hexDirA θ) ((d.2 : ℝ) - (3 / 4) * hexDirB θ) =
              hexQ (d.1 : ℝ) (d.2 : ℝ) + (3 / 4) ^ 2 -
                (3 / 4) * hexInner (d.1 : ℝ) (d.2 : ℝ) (hexDirA θ) (hexDirB θ) := by
            have hu := hexQ_hexDir θ; unfold hexQ at hu ⊢; unfold hexInner; linear_combination (3 / 4 : ℝ) ^ 2 * hu
          rw [hexp, hdQ]
          linarith [sqrt_three_gt_seventeen_tenths]
        have hsplit := Finset.add_sum_erase (hexTri m)
          (fun q ↦ oddEffSign i₀ j₀ q.1 q.2 *
            Real.exp (-L * hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + (3 / 4) * hexDirA θ))
              ((q.2 : ℝ) - ((j₀ : ℝ) + (3 / 4) * hexDirB θ)))) hqs_tri
        rw [← hsplit, hqs_sign, one_mul]
        have hstar_ge : Real.exp (-L * (23 / 80)) ≤
            Real.exp (-L * hexQ ((qstar.1 : ℝ) - ((i₀ : ℝ) + (3 / 4) * hexDirA θ))
              ((qstar.2 : ℝ) - ((j₀ : ℝ) + (3 / 4) * hexDirB θ))) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hrest_ge : -(((hexTri m).card : ℝ) * Real.exp (-L * (9 / 16))) ≤
            ∑ q ∈ (hexTri m).erase qstar,
              oddEffSign i₀ j₀ q.1 q.2 *
                Real.exp (-L * hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + (3 / 4) * hexDirA θ))
                  ((q.2 : ℝ) - ((j₀ : ℝ) + (3 / 4) * hexDirB θ))) := by
          calc -(((hexTri m).card : ℝ) * Real.exp (-L * (9 / 16)))
              ≤ -((((hexTri m).erase qstar).card : ℝ) * Real.exp (-L * (9 / 16))) := by
                have hc : ((hexTri m).erase qstar).card ≤ (hexTri m).card := Finset.card_erase_le
                have : (((hexTri m).erase qstar).card : ℝ) ≤ ((hexTri m).card : ℝ) := by
                  exact_mod_cast hc
                nlinarith [Real.exp_pos (-L * (9 / 16))]
            _ = ∑ _q ∈ (hexTri m).erase qstar, (-Real.exp (-L * (9 / 16))) := by simp
            _ ≤ ∑ q ∈ (hexTri m).erase qstar, _ := by
                refine Finset.sum_le_sum fun q _ ↦ ?_
                by_cases hs : 0 ≤ oddEffSign i₀ j₀ q.1 q.2
                · linarith [mul_nonneg hs (Real.exp_pos (-L * hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + (3 / 4) * hexDirA θ))
                    ((q.2 : ℝ) - ((j₀ : ℝ) + (3 / 4) * hexDirB θ)))).le, Real.exp_pos (-L * (9 / 16))]
                · push Not at hs
                  have hsign_eq : oddEffSign i₀ j₀ q.1 q.2 = -1 := by
                    have hab := oddEffSign_abs_one i₀ j₀ q.1 q.2
                    rw [abs_of_neg hs] at hab; linarith
                  rw [hsign_eq, neg_one_mul, neg_le_neg_iff]
                  apply Real.exp_le_exp.mpr
                  have hQge : (9 / 16 : ℝ) ≤
                      hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + (3 / 4) * hexDirA θ))
                        ((q.2 : ℝ) - ((j₀ : ℝ) + (3 / 4) * hexDirB θ)) := by
                    by_cases hq0 : q = (i₀, j₀)
                    · subst hq0
                      have hu := hexQ_hexDir θ
                      have : hexQ ((i₀ : ℝ) - ((i₀ : ℝ) + (3 / 4) * hexDirA θ))
                          ((j₀ : ℝ) - ((j₀ : ℝ) + (3 / 4) * hexDirB θ)) = (3 / 4) ^ 2 := by
                        unfold hexQ at hu ⊢; linear_combination (3 / 4 : ℝ) ^ 2 * hu
                      rw [this]; norm_num
                    · -- Since `oddEffSign = -1` and `q ≠ (i₀, j₀)`, `q` has same parity as `(i₀, j₀)`,
                      -- so `q - (i₀, j₀)` is even and nonzero, hence `hexQ ≥ 4 ≥ 3`.
                      have hpar : (Even q.1 ↔ Even i₀) ∧ (Even q.2 ↔ Even j₀) := by
                        by_contra hnp
                        have := oddEffSign_eq_one_of_parity_ne hnp
                        linarith
                      set da : ℤ := (q.1 : ℤ) - i₀
                      set db : ℤ := (q.2 : ℤ) - j₀
                      have hneZ : da ≠ 0 ∨ db ≠ 0 := by
                        by_contra h0; push Not at h0; apply hq0; ext <;> omega
                      have hQgt1 : (1 : ℤ) < da ^ 2 + db ^ 2 + da * db := by
                        have hda_even : 2 ∣ da := by
                          simp only [Nat.even_iff] at hpar; omega
                        have hdb_even : 2 ∣ db := by
                          simp only [Nat.even_iff] at hpar; omega
                        rcases hda_even with ⟨a, ha⟩
                        rcases hdb_even with ⟨b, hb⟩
                        have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
                          rcases hneZ with h | h <;> [left; right] <;> omega
                        have hqab : (1 : ℝ) ≤ hexQ (a : ℝ) (b : ℝ) := hexQ_int_ge_one hne_ab
                        have hqabZ : (1 : ℤ) ≤ a ^ 2 + b ^ 2 + a * b := by
                          unfold hexQ at hqab; exact_mod_cast hqab
                        rw [ha, hb]; nlinarith
                      have hQ3 : (3 : ℝ) ≤ hexQ (da : ℝ) (db : ℝ) := hexQ_int_ge_three hQgt1
                      have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) := by
                        have hle : Real.sqrt 3 ≤ Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) :=
                          Real.sqrt_le_sqrt (by simpa [da, db] using hQ3)
                        linarith [sqrt_three_gt_seventeen_tenths]
                      have hsub_ge := hexQ_sub_dir_ge ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) (3 / 4) θ (by norm_num)
                      have h1 : ((q.1 : ℝ) - i₀) - (3 / 4) * hexDirA θ =
                          (q.1 : ℝ) - ((i₀ : ℝ) + (3 / 4) * hexDirA θ) := by ring
                      have h2 : ((q.2 : ℝ) - j₀) - (3 / 4) * hexDirB θ =
                          (q.2 : ℝ) - ((j₀ : ℝ) + (3 / 4) * hexDirB θ) := by ring
                      rw [h1, h2] at hsub_ge
                      nlinarith
                  nlinarith
        have hcard : ((hexTri m).card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
          exact_mod_cast hexTri_card_le m
        have hgap : Real.exp (-L * (9 / 16)) ≤
            Real.exp (-L * (23 / 80)) * Real.exp (-(L / 4)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have hsmall : ((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 4)) < 1 := by
          rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; linarith
        have hlt_rest : ((hexTri m).card : ℝ) * Real.exp (-L * (9 / 16)) <
            Real.exp (-L * (23 / 80)) := by
          calc ((hexTri m).card : ℝ) * Real.exp (-L * (9 / 16))
              ≤ ((m : ℝ) + 1) ^ 2 * (Real.exp (-L * (23 / 80)) * Real.exp (-(L / 4))) :=
                mul_le_mul hcard hgap (Real.exp_pos _).le (by positivity)
            _ = Real.exp (-L * (23 / 80)) * (((m : ℝ) + 1) ^ 2 * Real.exp (-(L / 4))) := by ring
            _ < Real.exp (-L * (23 / 80)) * 1 := mul_lt_mul_of_pos_left hsmall (Real.exp_pos _)
            _ = Real.exp (-L * (23 / 80)) := mul_one _
        linarith)
      -- 3. `hderiv_pos`: normalized radial derivative strictly positive on `r ∈ [2/5, 3/4]`.
      (fun θ r hr ↦ by
        have hdv := deriv_oddViroPoly_hexLogMap m i₀ j₀ L
          ((i₀ : ℝ) + r * hexDirA θ) ((j₀ : ℝ) + r * hexDirB θ) (hexDirA θ) (hexDirB θ)
        dsimp only at hdv
        change 0 < sgn * _
        rw [hdv]
        apply mul_pos (mul_pos hL_pos (Real.exp_pos _))
        -- Pick the nearest hexagonal neighbor `qstar` with `hexInner d u ≥ √3`.
        obtain ⟨d, hd_mem, hd_in⟩ := exists_hexNbr_inner_ge_sqrt3 θ
        let qstar : ℕ × ℕ := ((i₀ + d.1).toNat, (j₀ + d.2).toNat)
        have hqs_eq : (qstar.1 : ℤ) - i₀ = d.1 ∧ (qstar.2 : ℤ) - j₀ = d.2 := by
          rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨by dsimp [qstar]; omega, by dsimp [qstar]; omega⟩
        have hqs_tri : qstar ∈ hexTri m := by
          rw [mem_hexTri]
          rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [qstar] <;> omega
        have hqs_ne : qstar ≠ (i₀, j₀) := by
          intro hEq
          have h1 : (qstar.1 : ℤ) - i₀ = 0 := by rw [hEq]; simp
          have h2 : (qstar.2 : ℤ) - j₀ = 0 := by rw [hEq]; simp
          rw [hqs_eq.1] at h1; rw [hqs_eq.2] at h2
          rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at h1 h2
        have hqs_sign : oddEffSign i₀ j₀ qstar.1 qstar.2 = 1 := by
          apply oddEffSign_nbrs
          rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl hqs_eq
          · exact Or.inr (Or.inl hqs_eq)
          · exact Or.inr (Or.inr (Or.inl hqs_eq))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hqs_eq)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqs_eq))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hqs_eq))))
        let T : ℕ × ℕ → ℝ := fun q ↦
          oddEffSign i₀ j₀ q.1 q.2 *
            hexInner ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
              ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)) (hexDirA θ) (hexDirB θ) *
            Real.exp (-L * hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
              ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)))
        change 0 < ∑ q ∈ hexTri m, T q
        -- Extract the two dominant positive terms: center `(i₀, j₀)` and nearest neighbor `qstar`.
        have hsplit1 := Finset.add_sum_erase (hexTri m) T hp_tri
        have hqs_mem2 : qstar ∈ (hexTri m).erase (i₀, j₀) := Finset.mem_erase.mpr ⟨hqs_ne, hqs_tri⟩
        have hsplit2 := Finset.add_sum_erase ((hexTri m).erase (i₀, j₀)) T hqs_mem2
        rw [← hsplit1, ← hsplit2]
        have hu := hexQ_hexDir θ
        have hT_center : (4 / 5 : ℝ) * Real.exp (-L * r ^ 2) ≤ T (i₀, j₀) := by
          dsimp only [T]
          rw [oddEffSign_center]
          have hIn0 : hexInner ((i₀ : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
              ((j₀ : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)) (hexDirA θ) (hexDirB θ) = -(2 * r) := by
            unfold hexQ at hu; unfold hexInner; linear_combination -2 * r * hu
          have hQ0 : hexQ ((i₀ : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
              ((j₀ : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)) = r ^ 2 := by
            unfold hexQ at hu ⊢; linear_combination r ^ 2 * hu
          rw [hIn0, hQ0]
          have hr1 : 2 / 5 ≤ r := hr.1
          nlinarith [Real.exp_pos (-L * r ^ 2)]
        let qstar_ub : ℝ := 1 + r ^ 2 - (17 / 10) * r
        have hT_qstar : (1 / 5 : ℝ) * Real.exp (-L * qstar_ub) ≤ T qstar := by
          dsimp only [T]
          rw [hqs_sign, one_mul]
          have h1 : (qstar.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ) =
              (d.1 : ℝ) - r * hexDirA θ := by
            have : (qstar.1 : ℝ) - (i₀ : ℝ) = (d.1 : ℝ) := by exact_mod_cast hqs_eq.1
            linarith
          have h2 : (qstar.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ) =
              (d.2 : ℝ) - r * hexDirB θ := by
            have : (qstar.2 : ℝ) - (j₀ : ℝ) = (d.2 : ℝ) := by exact_mod_cast hqs_eq.2
            linarith
          rw [h1, h2]
          have hIn_qs : hexInner ((d.1 : ℝ) - r * hexDirA θ) ((d.2 : ℝ) - r * hexDirB θ)
              (hexDirA θ) (hexDirB θ) =
              hexInner (d.1 : ℝ) (d.2 : ℝ) (hexDirA θ) (hexDirB θ) - 2 * r := by
            unfold hexQ at hu; unfold hexInner; linear_combination -2 * r * hu
          have hdQ : hexQ (d.1 : ℝ) (d.2 : ℝ) = 1 := by
            rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold hexQ; norm_num)
          have hQ_qs : hexQ ((d.1 : ℝ) - r * hexDirA θ) ((d.2 : ℝ) - r * hexDirB θ) =
              1 + r ^ 2 - r * hexInner (d.1 : ℝ) (d.2 : ℝ) (hexDirA θ) (hexDirB θ) := by
            unfold hexQ at hu hdQ ⊢; unfold hexInner; linear_combination hdQ + r ^ 2 * hu
          rw [hIn_qs, hQ_qs]
          have hcoef : (1 / 5 : ℝ) ≤ hexInner (d.1 : ℝ) (d.2 : ℝ) (hexDirA θ) (hexDirB θ) - 2 * r := by
            linarith [sqrt_three_gt_seventeen_tenths, hr.2]
          have hexp_le : Real.exp (-L * qstar_ub) ≤
              Real.exp (-L * (1 + r ^ 2 - r * hexInner (d.1 : ℝ) (d.2 : ℝ) (hexDirA θ) (hexDirB θ))) := by
            apply Real.exp_le_exp.mpr
            dsimp only [qstar_ub]
            nlinarith [sqrt_three_gt_seventeen_tenths, hr.1]
          nlinarith [Real.exp_pos (-L * qstar_ub)]
        let qmin : ℝ := min (r ^ 2) qstar_ub
        have hdom : (1 / 5 : ℝ) * Real.exp (-L * qmin) ≤ T (i₀, j₀) + T qstar := by
          rcases le_total (r ^ 2) qstar_ub with hle | hle
          · have hqm : qmin = r ^ 2 := min_eq_left hle
            rw [hqm]
            have hqs_nn : 0 ≤ T qstar := le_trans (by positivity) hT_qstar
            linarith [Real.exp_pos (-L * r ^ 2)]
          · have hqm : qmin = qstar_ub := min_eq_right hle
            rw [hqm]
            have hc_nn : 0 ≤ T (i₀, j₀) := le_trans (by positivity) hT_center
            linarith
        -- Uniform `1/10` gap: `qmin + 1/10 ≤ 1 - r^2` on `[2/5, 3/4]`.
        have hgap_10 : qmin + 1 / 10 ≤ 1 - r ^ 2 := by
          rcases le_total r (3 / 5) with hle | hge
          · have h1 : qmin ≤ r ^ 2 := min_le_left _ _
            nlinarith [hr.1]
          · have h1 : qmin ≤ qstar_ub := min_le_right _ _
            dsimp only [qstar_ub] at h1
            nlinarith [hr.2]
        -- Lower bound every remaining term `T q` by `-4 * (m + 1) * exp(-L * (1 - r^2))`.
        let Srem := ((hexTri m).erase (i₀, j₀)).erase qstar
        have hrem_ge : -((Srem.card : ℝ) * (4 * ((m : ℝ) + 1) * Real.exp (-L * (1 - r ^ 2)))) ≤
            ∑ q ∈ Srem, T q := by
          calc -((Srem.card : ℝ) * (4 * ((m : ℝ) + 1) * Real.exp (-L * (1 - r ^ 2))))
              = ∑ _q ∈ Srem, (-(4 * ((m : ℝ) + 1) * Real.exp (-L * (1 - r ^ 2)))) := by simp
            _ ≤ ∑ q ∈ Srem, T q := by
                refine Finset.sum_le_sum fun q hq ↦ ?_
                have hq_ne : q ≠ (i₀, j₀) := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
                have hq_tri : q ∈ hexTri m := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
                rw [mem_hexTri] at hq_tri
                set da : ℤ := (q.1 : ℤ) - i₀
                set db : ℤ := (q.2 : ℤ) - j₀
                have hneZ : da ≠ 0 ∨ db ≠ 0 := by
                  by_contra h0; push Not at h0; apply hq_ne; ext <;> omega
                have hQge1 : (1 : ℝ) ≤ hexQ (da : ℝ) (db : ℝ) := hexQ_int_ge_one hneZ
                have hIn_eq : hexInner ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
                    ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)) (hexDirA θ) (hexDirB θ) =
                    hexInner (da : ℝ) (db : ℝ) (hexDirA θ) (hexDirB θ) - 2 * r := by
                  have h1 : (q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ) =
                      (da : ℝ) - r * hexDirA θ := by simp [da]; ring
                  have h2 : (q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ) =
                      (db : ℝ) - r * hexDirB θ := by simp [db]; ring
                  rw [h1, h2]; unfold hexQ at hu; unfold hexInner; linear_combination -2 * r * hu
                have hQ_eq : hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
                    ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)) =
                    hexQ (da : ℝ) (db : ℝ) + r ^ 2 -
                      r * hexInner (da : ℝ) (db : ℝ) (hexDirA θ) (hexDirB θ) := by
                  have h1 : (q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ) =
                      (da : ℝ) - r * hexDirA θ := by simp [da]; ring
                  have h2 : (q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ) =
                      (db : ℝ) - r * hexDirB θ := by simp [db]; ring
                  rw [h1, h2]; unfold hexQ at hu ⊢; unfold hexInner; linear_combination r ^ 2 * hu
                -- Upper bound `|hexInner da db u - 2r| ≤ 4 * (m + 1)`.
                have hcoef_le : |hexInner (da : ℝ) (db : ℝ) (hexDirA θ) (hexDirB θ) - 2 * r| ≤
                    4 * ((m : ℝ) + 1) := by
                  have hcs := abs_hexInner_le_two_mul_sqrt (da : ℝ) (db : ℝ) (hexDirA θ) (hexDirB θ)
                  rw [hexQ_hexDir θ, mul_one] at hcs
                  have hda_le : |(da : ℝ)| ≤ (m : ℝ) := by
                    rw [abs_le]; constructor <;>
                    · have : -(m : ℤ) ≤ da ∧ da ≤ m := by omega
                      exact_mod_cast (by first | exact this.1 | exact this.2)
                  have hdb_le : |(db : ℝ)| ≤ (m : ℝ) := by
                    rw [abs_le]; constructor <;>
                    · have : -(m : ℤ) ≤ db ∧ db ≤ m := by omega
                      exact_mod_cast (by first | exact this.1 | exact this.2)
                  have hQ_ub : hexQ (da : ℝ) (db : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
                    unfold hexQ
                    have h1 : (da : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
                      rw [← sq_abs]; nlinarith [abs_nonneg (da : ℝ)]
                    have h2 : (db : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
                      rw [← sq_abs]; nlinarith [abs_nonneg (db : ℝ)]
                    have h3 : (da : ℝ) * (db : ℝ) ≤ (m : ℝ) ^ 2 := by
                      have := abs_mul (da : ℝ) (db : ℝ)
                      nlinarith [le_abs_self ((da : ℝ) * (db : ℝ)), abs_nonneg (da : ℝ),
                        abs_nonneg (db : ℝ)]
                    linarith
                  have hsqrt_ub : Real.sqrt (hexQ (da : ℝ) (db : ℝ)) ≤ 2 * (m : ℝ) := by
                    calc Real.sqrt (hexQ (da : ℝ) (db : ℝ))
                        ≤ Real.sqrt ((2 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hQ_ub
                      _ = 2 * (m : ℝ) := Real.sqrt_sq (by positivity)
                  have htri := abs_sub (hexInner (da : ℝ) (db : ℝ) (hexDirA θ) (hexDirB θ)) (2 * r)
                  have hr2 : |2 * r| ≤ 2 := by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
                  linarith
                -- If `T q ≥ 0`, bound is trivial; otherwise `hexQ ≥ 1 - r^2`.
                by_cases hTnn : 0 ≤ T q
                · linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * ((m : ℝ) + 1))
                    (Real.exp_pos (-L * (1 - r ^ 2))).le]
                · push Not at hTnn
                  have hQ_ge_1mr2 : 1 - r ^ 2 ≤
                      hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
                        ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)) := by
                    by_cases hQ1 : da ^ 2 + db ^ 2 + da * db = 1
                    · -- `q` is one of the 6 neighbors, so `oddEffSign = 1`.
                      have hnbr : (da = 1 ∧ db = 0) ∨ (da = -1 ∧ db = 0) ∨
                          (da = 0 ∧ db = 1) ∨ (da = 0 ∧ db = -1) ∨
                          (da = 1 ∧ db = -1) ∨ (da = -1 ∧ db = 1) := by
                        have h4 : (2 * da + db) ^ 2 + 3 * db ^ 2 = 4 := by linarith
                        have hdb_le : db ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * da + db)]
                        have hdb_bd : -1 ≤ db ∧ db ≤ 1 := by constructor <;> nlinarith
                        have hdb_c : db = -1 ∨ db = 0 ∨ db = 1 := by omega
                        rcases hdb_c with h | h | h
                        · have h1sq : (2 * da - 1) ^ 2 = 1 := by nlinarith
                          have hda_bd : 0 ≤ da ∧ da ≤ 1 := by constructor <;> nlinarith
                          have : da = 0 ∨ da = 1 := by omega
                          rcases this with h' | h' <;> [exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h⟩)));
                            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h⟩))))]
                        · have h1sq : da ^ 2 = 1 := by nlinarith
                          have hda_bd : -1 ≤ da ∧ da ≤ 1 := by constructor <;> nlinarith
                          have hda_ne0 : da ≠ 0 := by intro h0; rw [h0] at h1sq; norm_num at h1sq
                          have : da = 1 ∨ da = -1 := by omega
                          rcases this with h' | h' <;> [exact Or.inl ⟨h', h⟩; exact Or.inr (Or.inl ⟨h', h⟩)]
                        · have h1sq : (2 * da + 1) ^ 2 = 1 := by nlinarith
                          have hda_bd : -1 ≤ da ∧ da ≤ 0 := by constructor <;> nlinarith
                          have : da = 0 ∨ da = -1 := by omega
                          rcases this with h' | h' <;> [exact Or.inr (Or.inr (Or.inl ⟨h', h⟩));
                            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h', h⟩))))]
                      have hsign1 : oddEffSign i₀ j₀ q.1 q.2 = 1 := oddEffSign_nbrs hnbr
                      have hIn_neg : hexInner (da : ℝ) (db : ℝ) (hexDirA θ) (hexDirB θ) - 2 * r < 0 := by
                        dsimp only [T] at hTnn
                        rw [hsign1, one_mul, hIn_eq] at hTnn
                        exact (mul_neg_iff.mp hTnn).resolve_left
                          (fun h ↦ not_lt_of_ge (Real.exp_pos _).le h.2) |>.1
                      rw [hQ_eq]
                      nlinarith [hr.1]
                    · -- Not a neighbor: `hexQ da db ≥ 3`, so `hexQ(d - r u) ≥ (√3 - 3/4)² ≥ 1 - r²`.
                      have hQgt1 : (1 : ℤ) < da ^ 2 + db ^ 2 + da * db := by
                        have hge1Z : (1 : ℤ) ≤ da ^ 2 + db ^ 2 + da * db := by
                          unfold hexQ at hQge1; exact_mod_cast hQge1
                        omega
                      have hQ3 : (3 : ℝ) ≤ hexQ (da : ℝ) (db : ℝ) := hexQ_int_ge_three hQgt1
                      have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) := by
                        have hle : Real.sqrt 3 ≤ Real.sqrt (hexQ ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀)) :=
                          Real.sqrt_le_sqrt (by simpa [da, db] using hQ3)
                        linarith [sqrt_three_gt_seventeen_tenths]
                      have hsub_ge := hexQ_sub_dir_ge ((q.1 : ℝ) - i₀) ((q.2 : ℝ) - j₀) r θ
                        (by linarith [hr.1])
                      have h1 : ((q.1 : ℝ) - i₀) - r * hexDirA θ =
                          (q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ) := by ring
                      have h2 : ((q.2 : ℝ) - j₀) - r * hexDirB θ =
                          (q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ) := by ring
                      rw [h1, h2] at hsub_ge
                      nlinarith [hr.1, hr.2]
                  -- Combine `|coef| ≤ 4*(m+1)` and `exp(-L * Q) ≤ exp(-L * (1 - r^2))`.
                  dsimp only [T]
                  rw [hIn_eq]
                  have habsT : |oddEffSign i₀ j₀ q.1 q.2 *
                      (hexInner (da : ℝ) (db : ℝ) (hexDirA θ) (hexDirB θ) - 2 * r) *
                      Real.exp (-L * hexQ ((q.1 : ℝ) - ((i₀ : ℝ) + r * hexDirA θ))
                        ((q.2 : ℝ) - ((j₀ : ℝ) + r * hexDirB θ)))| ≤
                      4 * ((m : ℝ) + 1) * Real.exp (-L * (1 - r ^ 2)) := by
                    rw [abs_mul, abs_mul, oddEffSign_abs_one, one_mul, abs_of_pos (Real.exp_pos _)]
                    exact mul_le_mul hcoef_le (Real.exp_le_exp.mpr (by nlinarith))
                      (Real.exp_pos _).le (by positivity)
                  exact (neg_le_of_abs_le habsT)
        have hScard : (Srem.card : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
          have h1 : Srem.card ≤ (hexTri m).card :=
            le_trans Finset.card_erase_le Finset.card_erase_le
          exact_mod_cast le_trans h1 (hexTri_card_le m)
        have hexp_gap : Real.exp (-L * (1 - r ^ 2)) ≤
            Real.exp (-L * qmin) * Real.exp (-(L / 10)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have hsmall : 4 * ((m : ℝ) + 1) ^ 3 * Real.exp (-(L / 10)) < 1 / 5 := by
          rw [Real.exp_neg]
          have : 20 * ((m : ℝ) + 1) ^ 3 * (Real.exp (L / 10))⁻¹ < 1 := by
            rw [mul_inv_lt_iff₀ (Real.exp_pos _)]; linarith
          linarith
        have hrem_ge2 : -(4 * ((m : ℝ) + 1) ^ 3 * Real.exp (-L * qmin) * Real.exp (-(L / 10))) ≤
            ∑ q ∈ Srem, T q := by
          have hmul1 : (Srem.card : ℝ) * (4 * ((m : ℝ) + 1) * Real.exp (-L * (1 - r ^ 2))) ≤
              4 * ((m : ℝ) + 1) ^ 3 * (Real.exp (-L * qmin) * Real.exp (-(L / 10))) := by
            have h1 : (Srem.card : ℝ) * (4 * ((m : ℝ) + 1)) ≤ 4 * ((m : ℝ) + 1) ^ 3 := by
              nlinarith
            calc (Srem.card : ℝ) * (4 * ((m : ℝ) + 1) * Real.exp (-L * (1 - r ^ 2)))
                = ((Srem.card : ℝ) * (4 * ((m : ℝ) + 1))) * Real.exp (-L * (1 - r ^ 2)) := by ring
              _ ≤ (4 * ((m : ℝ) + 1) ^ 3) * (Real.exp (-L * qmin) * Real.exp (-(L / 10))) :=
                  mul_le_mul h1 hexp_gap (Real.exp_pos _).le (by positivity)
          linarith
        have hlt_rem : 4 * ((m : ℝ) + 1) ^ 3 * Real.exp (-L * qmin) * Real.exp (-(L / 10)) <
            (1 / 5 : ℝ) * Real.exp (-L * qmin) := by
          calc 4 * ((m : ℝ) + 1) ^ 3 * Real.exp (-L * qmin) * Real.exp (-(L / 10))
              = (4 * ((m : ℝ) + 1) ^ 3 * Real.exp (-(L / 10))) * Real.exp (-L * qmin) := by ring
            _ < (1 / 5 : ℝ) * Real.exp (-L * qmin) :=
                mul_lt_mul_of_pos_right hsmall (Real.exp_pos _)
        linarith)
    exact ⟨O, hW⟩
  -- Index the `(hexInt m).card = Hnodal m` ovals by `Fin (Hnodal m)`.
  have hcard_eq : (hexInt m).card = Hnodal m := by
    rw [hexInt_card, Hnodal_odd hodd]
  let equiv : Fin (Hnodal m) ≃ {p : ℕ × ℕ // p ∈ hexInt m} :=
    (Finset.equivFinOfCardEq hcard_eq).symm
  choose O_of hW_of using hoval
  let O₀ : Fin (Hnodal m) → SmoothOval f₀ := fun k ↦ O_of (equiv k).1 (equiv k).2
  refine ⟨f₀, O₀, oddViroPoly_totalDegree_le m L, ?_⟩
  -- Pairwise disjointness: distinct interior points either lie in different quadrants or have Q ≥ 4.
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  have hw₁ : q ∈ (O₀ k₁).W := (O₀ k₁).hγW hq₁
  have hw₂ : q ∈ (O₀ k₂).W := (O₀ k₂).hγW hq₂
  rw [hW_of (equiv k₁).1 (equiv k₁).2] at hw₁
  rw [hW_of (equiv k₂).1 (equiv k₂).2] at hw₂
  set p₁ := (equiv k₁).1
  set p₂ := (equiv k₂).1
  have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (equiv.injective (Subtype.ext h))
  -- Check if `p₁` and `p₂` have the same parity in both coordinates.
  by_cases hpar2 : Even p₁.2 ↔ Even p₂.2
  · by_cases hpar1 : Even p₁.1 ↔ Even p₂.1
    · -- Same quadrant: `p₁ - p₂ = (2a, 2b) ≠ (0, 0)` so `hexQ (p₁ - p₂) ≥ 4`,
      -- contradicting `hexQ (α - p₁) < 9/16` and `hexQ (α - p₂) < 9/16`.
      set α := (hexLogInv L q.1 q.2).1
      set β := (hexLogInv L q.1 q.2).2
      have htri := hexQ_add_le (α - (p₁.1 : ℝ)) (β - (p₁.2 : ℝ))
        ((p₂.1 : ℝ) - α) ((p₂.2 : ℝ) - β)
      have hsym : hexQ ((p₂.1 : ℝ) - α) ((p₂.2 : ℝ) - β) = hexQ (α - (p₂.1 : ℝ)) (β - (p₂.2 : ℝ)) := by
        unfold hexQ; ring
      have hsum1 : α - (p₁.1 : ℝ) + ((p₂.1 : ℝ) - α) = ((p₂.1 : ℤ) - p₁.1 : ℤ) := by
        push_cast; ring
      have hsum2 : β - (p₁.2 : ℝ) + ((p₂.2 : ℝ) - β) = ((p₂.2 : ℤ) - p₁.2 : ℤ) := by
        push_cast; ring
      rw [hsum1, hsum2, hsym] at htri
      have hlt : hexQ (((p₂.1 : ℤ) - p₁.1 : ℤ) : ℝ) (((p₂.2 : ℤ) - p₁.2 : ℤ) : ℝ) < 9 / 4 := by
        have h1 : hexQ (α - (p₁.1 : ℝ)) (β - (p₁.2 : ℝ)) < 9 / 16 := by
          simpa using hw₁.2.2
        have h2 : hexQ (α - (p₂.1 : ℝ)) (β - (p₂.2 : ℝ)) < 9 / 16 := by
          simpa using hw₂.2.2
        linarith
      have hda_even : 2 ∣ ((p₂.1 : ℤ) - p₁.1) := by
        rw [Nat.even_iff, Nat.even_iff] at hpar1; omega
      have hdb_even : 2 ∣ ((p₂.2 : ℤ) - p₁.2) := by
        rw [Nat.even_iff, Nat.even_iff] at hpar2; omega
      rcases hda_even with ⟨a, ha⟩
      rcases hdb_even with ⟨b, hb⟩
      have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h0; push Not at h0; apply hp_ne; ext <;> omega
      have hQ1 : (1 : ℝ) ≤ hexQ (a : ℝ) (b : ℝ) := hexQ_int_ge_one hne_ab
      have hQ4 : (4 : ℝ) ≤ hexQ (((p₂.1 : ℤ) - p₁.1 : ℤ) : ℝ) (((p₂.2 : ℤ) - p₁.2 : ℤ) : ℝ) := by
        have haR : (((p₂.1 : ℤ) - p₁.1 : ℤ) : ℝ) = 2 * (a : ℝ) := by exact_mod_cast ha
        have hbR : (((p₂.2 : ℤ) - p₁.2 : ℤ) : ℝ) = 2 * (b : ℝ) := by exact_mod_cast hb
        rw [haR, hbR]
        unfold hexQ at hQ1 ⊢
        have h4 : (2 * (a : ℝ)) ^ 2 + (2 * (b : ℝ)) ^ 2 + (2 * (a : ℝ)) * (2 * (b : ℝ)) =
            4 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (a : ℝ) * (b : ℝ)) := by ring
        linarith
      linarith
    · -- Opposite `y`-sign: `(-1)^p₁.1 = -(-1)^p₂.1`.
      have hopp : (-1 : ℝ) ^ p₁.1 = -((-1 : ℝ) ^ p₂.1) := by
        rcases Nat.even_or_odd p₁.1 with h1 | h1 <;> rcases Nat.even_or_odd p₂.1 with h2 | h2
        · exfalso; exact hpar1 ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        · rw [h1.neg_one_pow, h2.neg_one_pow]; norm_num
        · rw [h1.neg_one_pow, h2.neg_one_pow]; norm_num
        · exfalso; exact hpar1 ⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr h1),
            fun h ↦ absurd h (Nat.not_even_iff_odd.mpr h2)⟩
      have h1 := hw₁.2.1
      have h2 := hw₂.2.1
      rw [hopp] at h1
      linarith
  · -- Opposite `x`-sign: `(-1)^p₁.2 = -(-1)^p₂.2`.
    have hopp : (-1 : ℝ) ^ p₁.2 = -((-1 : ℝ) ^ p₂.2) := by
      rcases Nat.even_or_odd p₁.2 with h1 | h1 <;> rcases Nat.even_or_odd p₂.2 with h2 | h2
      · exfalso; exact hpar2 ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · rw [h1.neg_one_pow, h2.neg_one_pow]; norm_num
      · rw [h1.neg_one_pow, h2.neg_one_pow]; norm_num
      · exfalso; exact hpar2 ⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr h1),
          fun h ↦ absurd h (Nat.not_even_iff_odd.mpr h2)⟩
    have h1 := hw₁.1
    have h2 := hw₂.1
    rw [hopp] at h1
    linarith

end LogarithmicRigidity
