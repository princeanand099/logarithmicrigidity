/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.FormalBlowupCore

/-!
# Formal Weierstrass Division, Weierstrass Preparation, and Prime Factors in `ℂ[[x, y]]`

Proves from first principles on top of Mathlib `v4.35.0` (zero custom axioms):
1. Slice decomposition `sliceX` / `ofSlices` identifying `ℂ[[x, y]]` with `ℂ[[y]][[x]]`.
2. Formal Weierstrass Division (`weierstrass_division` and `weierstrass_division_unique`).
3. Formal Weierstrass Preparation (`weierstrass_preparation`).
4. Primality lift from monic Weierstrass polynomials in `ℂ[[x]][y]` to `ℂ[[x, y]]`.
5. Existence of a prime factor dividing any nonzero non-unit `f ∈ ℂ[[x, y]]`
   (`exists_prime_dvd_of_nonunit`) and separatrix inheritance (`invariant_of_prime_dvd`).
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-! ## 1. Slice Decomposition `ℂ[[x, y]] ≃ ℂ[[y]][[x]]` -/

/-- The `x^i`-slice of `f ∈ ℂ[[x, y]]`, viewed as a univariate power series in `y`. -/
noncomputable def sliceX (f : MvPowerSeries (Fin 2) ℂ) (i : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun j ↦ coeff (Finsupp.single 0 i + Finsupp.single 1 j) f

/-- Reconstruct `f ∈ ℂ[[x, y]]` from its sequence of `x^i`-slices in `ℂ[[y]]`. -/
noncomputable def ofSlices (s : ℕ → PowerSeries ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun e ↦ PowerSeries.coeff (e 1) (s (e 0))

lemma coeff_sliceX (f : MvPowerSeries (Fin 2) ℂ) (i j : ℕ) :
    PowerSeries.coeff j (sliceX f i) = coeff (Finsupp.single 0 i + Finsupp.single 1 j) f := by
  simp [sliceX]

lemma coeff_ofSlices (s : ℕ → PowerSeries ℂ) (e : Fin 2 →₀ ℕ) :
    coeff e (ofSlices s) = PowerSeries.coeff (e 1) (s (e 0)) := by
  rfl

lemma sliceX_ofSlices (s : ℕ → PowerSeries ℂ) (i : ℕ) :
    sliceX (ofSlices s) i = s i := by
  ext j
  rw [coeff_sliceX, coeff_ofSlices]
  simp

lemma ofSlices_sliceX (f : MvPowerSeries (Fin 2) ℂ) :
    ofSlices (sliceX f) = f := by
  ext e
  rw [coeff_ofSlices, coeff_sliceX, ← fin2_finsupp_eq e]

lemma sliceX_zero (i : ℕ) : sliceX 0 i = 0 := by
  ext j; simp [coeff_sliceX]

lemma sliceX_add (f g : MvPowerSeries (Fin 2) ℂ) (i : ℕ) :
    sliceX (f + g) i = sliceX f i + sliceX g i := by
  ext j; simp [coeff_sliceX, map_add]

lemma sliceX_sub (f g : MvPowerSeries (Fin 2) ℂ) (i : ℕ) :
    sliceX (f - g) i = sliceX f i - sliceX g i := by
  ext j; simp [coeff_sliceX, map_sub]

lemma sliceX_neg (f : MvPowerSeries (Fin 2) ℂ) (i : ℕ) :
    sliceX (-f) i = -sliceX f i := by
  ext j; simp [coeff_sliceX, map_neg]

lemma sliceX_mul (f g : MvPowerSeries (Fin 2) ℂ) (i : ℕ) :
    sliceX (f * g) i =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i, sliceX f ab.1 * sliceX g ab.2 := by
  classical
  ext j
  rw [coeff_sliceX, coeff_mul, map_sum]
  simp_rw [PowerSeries.coeff_mul, coeff_sliceX]
  have hsig :
      (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal i).sigma
          (fun _ ↦ Finset.HasAntidiagonal.antidiagonal j),
        coeff (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.2.1) f *
        coeff (Finsupp.single 0 x.1.2 + Finsupp.single 1 x.2.2) g) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
        ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal j,
          coeff (Finsupp.single 0 ab.1 + Finsupp.single 1 cd.1) f *
          coeff (Finsupp.single 0 ab.2 + Finsupp.single 1 cd.2) g :=
    Finset.sum_sigma _ _ _
  rw [← hsig]
  refine Finset.sum_bij (fun x _ ↦ ⟨(x.1 0, x.2 0), (x.1 1, x.2 1)⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx
    have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hx
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  · intro x _ y _ hxy
    have h1 := (Sigma.mk.inj hxy).1
    have h2 := eq_of_heq (Sigma.mk.inj hxy).2
    have h01 := (Prod.mk.inj h1).1
    have h02 := (Prod.mk.inj h1).2
    have h11 := (Prod.mk.inj h2).1
    have h12 := (Prod.mk.inj h2).2
    refine Prod.ext ?_ ?_
    · ext s; fin_cases s <;> [exact h01; exact h11]
    · ext s; fin_cases s <;> [exact h02; exact h12]
  · intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hab
    rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hab
    refine ⟨(Finsupp.single 0 a + Finsupp.single 1 c,
             Finsupp.single 0 b + Finsupp.single 1 d), ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext s; fin_cases s <;> simp [hab.1, hab.2]
    · simp
  · intro x _; simp only [← fin2_finsupp_eq]

lemma sliceX_X1_pow (d i : ℕ) :
    sliceX ((X 1 : MvPowerSeries (Fin 2) ℂ) ^ d) i =
      if i = 0 then PowerSeries.X ^ d else 0 := by
  ext j
  rw [coeff_sliceX, X_pow_eq, coeff_monomial]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, Finsupp.single_zero, zero_add, PowerSeries.coeff_X_pow]
    by_cases hjd : j = d
    · subst hjd; simp
    · have hne : (Finsupp.single (1 : Fin 2) j) ≠ Finsupp.single 1 d := by
        intro h; apply hjd
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simpa using this
      simp [hjd, hne]
  · simp only [hi, ↓reduceIte, map_zero]
    have hne : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j ≠ Finsupp.single 1 d := by
      intro h; apply hi
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      simpa using this
    simp [hne]

/-! ## 2. Univariate Head/Tail Split and `y`-Regularity -/

/-- Truncate a univariate power series to degree `< d`. -/
noncomputable def psHead (d : ℕ) (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun j ↦ if j < d then PowerSeries.coeff j p else 0

/-- Shift a univariate power series down by `X^d`. -/
noncomputable def psTail (d : ℕ) (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun j ↦ PowerSeries.coeff (j + d) p

lemma coeff_psHead (d : ℕ) (p : PowerSeries ℂ) (j : ℕ) :
    PowerSeries.coeff j (psHead d p) = if j < d then PowerSeries.coeff j p else 0 := by
  simp [psHead]

lemma coeff_psTail (d : ℕ) (p : PowerSeries ℂ) (j : ℕ) :
    PowerSeries.coeff j (psTail d p) = PowerSeries.coeff (j + d) p := by
  simp [psTail]

lemma coeff_X_pow_mul_ps (d : ℕ) (p : PowerSeries ℂ) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.X ^ d * p) =
      if d ≤ j then PowerSeries.coeff (j - d) p else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hj : d ≤ j
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single (d, j - d)]
    · rw [PowerSeries.coeff_X_pow]; simp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [PowerSeries.coeff_X_pow]
      split_ifs with hx1
      · exfalso; apply hne; exact Prod.ext hx1 (by omega)
      · simp
    · intro hnot; exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [PowerSeries.coeff_X_pow]
    split_ifs with hx1
    · exfalso; omega
    · simp

lemma psHead_add_X_pow_mul_psTail (d : ℕ) (p : PowerSeries ℂ) :
    psHead d p + PowerSeries.X ^ d * psTail d p = p := by
  ext j
  rw [map_add, coeff_psHead, coeff_X_pow_mul_ps, coeff_psTail]
  by_cases hj : j < d
  · have hnot : ¬ (d ≤ j) := by omega
    simp [hj, hnot]
  · have hge : d ≤ j := by omega
    simp only [hj, ↓reduceIte, hge, zero_add, Nat.sub_add_cancel hge]

/-- A power series `g ∈ ℂ[[x, y]]` is `y`-regular of order `d` if `g(0, y)` vanishes to
exact order `d`. -/
def IsYRegular (g : MvPowerSeries (Fin 2) ℂ) (d : ℕ) : Prop :=
  (∀ j < d, PowerSeries.coeff j (sliceX g 0) = 0) ∧
  PowerSeries.coeff d (sliceX g 0) ≠ 0

lemma sliceX0_eq_X_pow_mul_unit {g : MvPowerSeries (Fin 2) ℂ} {d : ℕ}
    (hg : IsYRegular g d) :
    ∃ u₀ : (PowerSeries ℂ)ˣ, sliceX g 0 = PowerSeries.X ^ d * (u₀ : PowerSeries ℂ) := by
  have hu : IsUnit (psTail d (sliceX g 0)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_psTail, zero_add]
    exact isUnit_iff_ne_zero.mpr hg.2
  rcases hu with ⟨u₀, hu₀⟩
  refine ⟨u₀, ?_⟩
  rw [hu₀]
  have hhead : psHead d (sliceX g 0) = 0 := by
    ext j; rw [coeff_psHead, map_zero]
    split_ifs with hj
    · exact hg.1 j hj
    · rfl
  have h := psHead_add_X_pow_mul_psTail d (sliceX g 0)
  rw [hhead, zero_add] at h
  exact h.symm

/-! ## 3. Formal Weierstrass Division Theorem -/

/-- Recursive construction of the quotient slices in Weierstrass division. -/
noncomputable def weierstrassQSlices (g h : MvPowerSeries (Fin 2) ℂ) (d : ℕ)
    (u₀Inv : PowerSeries ℂ) (i : ℕ) : PowerSeries ℂ :=
  let rhs := sliceX h i -
    ∑ k ∈ Finset.range i,
      (if _hk : k < i then weierstrassQSlices g h d u₀Inv k else 0) * sliceX g (i - k)
  psTail d rhs * u₀Inv
termination_by i

lemma weierstrassQSlices_eq (g h : MvPowerSeries (Fin 2) ℂ) (d : ℕ)
    (u₀Inv : PowerSeries ℂ) (i : ℕ) :
    weierstrassQSlices g h d u₀Inv i =
      psTail d (sliceX h i - ∑ k ∈ Finset.range i,
        weierstrassQSlices g h d u₀Inv k * sliceX g (i - k)) * u₀Inv := by
  conv_lhs => rw [weierstrassQSlices]
  have hsum : ∑ k ∈ Finset.range i,
      (if hk : k < i then weierstrassQSlices g h d u₀Inv k else 0) * sliceX g (i - k) =
      ∑ k ∈ Finset.range i, weierstrassQSlices g h d u₀Inv k * sliceX g (i - k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; simp only [hk, ↓reduceDIte]
  rw [hsum]

/-- **Formal Weierstrass Division Theorem** in `ℂ[[x, y]]`: if `g` is `y`-regular of order `d`,
every `h ∈ ℂ[[x, y]]` can be written as `h = q * g + r` with `r` of `y`-degree `< d`. -/
theorem weierstrass_division {g : MvPowerSeries (Fin 2) ℂ} {d : ℕ}
    (hg : IsYRegular g d) (h : MvPowerSeries (Fin 2) ℂ) :
    ∃ q r : MvPowerSeries (Fin 2) ℂ,
      h = q * g + r ∧ ∀ e : Fin 2 →₀ ℕ, d ≤ e 1 → coeff e r = 0 := by
  obtain ⟨u₀, hu₀⟩ := sliceX0_eq_X_pow_mul_unit hg
  let qS : ℕ → PowerSeries ℂ := weierstrassQSlices g h d (↑u₀⁻¹ : PowerSeries ℂ)
  let rS : ℕ → PowerSeries ℂ := fun i ↦
    psHead d (sliceX h i - ∑ k ∈ Finset.range i, qS k * sliceX g (i - k))
  refine ⟨ofSlices qS, ofSlices rS, ?_, ?_⟩
  · rw [← ofSlices_sliceX h, ← ofSlices_sliceX (ofSlices qS * g + ofSlices rS)]
    congr 1; funext i
    rw [sliceX_add, sliceX_mul, sliceX_ofSlices]
    have hsplit : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
        sliceX (ofSlices qS) ab.1 * sliceX g ab.2 =
        qS i * sliceX g 0 + ∑ k ∈ Finset.range i, qS k * sliceX g (i - k) := by
      have hbi : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
          sliceX (ofSlices qS) ab.1 * sliceX g ab.2 =
          ∑ k ∈ Finset.range (i + 1), qS k * sliceX g (i - k) := by
        refine Finset.sum_bij (fun ab _ ↦ ab.1) ?_ ?_ ?_ ?_
        · intro ab hab
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          rw [Finset.mem_range]; omega
        · intro ab₁ hab₁ ab₂ hab₂ hEq
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab₁ hab₂
          exact Prod.ext hEq (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨(k, i - k), ?_, rfl⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
        · intro ab hab
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          rw [sliceX_ofSlices, show ab.2 = i - ab.1 by omega]
      rw [hbi, Finset.sum_range_succ, Nat.sub_self, add_comm]
    rw [hsplit]
    have hq_i : qS i * sliceX g 0 =
        PowerSeries.X ^ d * psTail d (sliceX h i -
          ∑ k ∈ Finset.range i, qS k * sliceX g (i - k)) := by
      change weierstrassQSlices g h d (↑u₀⁻¹ : PowerSeries ℂ) i * sliceX g 0 = _
      rw [weierstrassQSlices_eq, hu₀]
      calc psTail d (sliceX h i - ∑ k ∈ Finset.range i, qS k * sliceX g (i - k)) *
              (↑u₀⁻¹ : PowerSeries ℂ) * (PowerSeries.X ^ d * (u₀ : PowerSeries ℂ))
          = PowerSeries.X ^ d *
              psTail d (sliceX h i - ∑ k ∈ Finset.range i, qS k * sliceX g (i - k)) *
              ((↑u₀⁻¹ : PowerSeries ℂ) * (u₀ : PowerSeries ℂ)) := by ring
        _ = PowerSeries.X ^ d *
              psTail d (sliceX h i - ∑ k ∈ Finset.range i, qS k * sliceX g (i - k)) := by
            rw [Units.inv_mul, mul_one]
    rw [hq_i]
    have hht := psHead_add_X_pow_mul_psTail d
      (sliceX h i - ∑ k ∈ Finset.range i, qS k * sliceX g (i - k))
    change sliceX h i = _ + _ + psHead d _
    linear_combination -hht
  · intro e he
    rw [coeff_ofSlices, coeff_psHead]
    have hnot : ¬ (e 1 < d) := by omega
    simp [hnot]

/-- Uniqueness of the quotient and remainder in Formal Weierstrass Division. -/
theorem weierstrass_division_unique {g : MvPowerSeries (Fin 2) ℂ} {d : ℕ}
    (hg : IsYRegular g d) {q₁ q₂ r₁ r₂ : MvPowerSeries (Fin 2) ℂ}
    (heq : q₁ * g + r₁ = q₂ * g + r₂)
    (hr₁ : ∀ e : Fin 2 →₀ ℕ, d ≤ e 1 → coeff e r₁ = 0)
    (hr₂ : ∀ e : Fin 2 →₀ ℕ, d ≤ e 1 → coeff e r₂ = 0) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  obtain ⟨u₀, hu₀⟩ := sliceX0_eq_X_pow_mul_unit hg
  have hzero : (q₁ - q₂) * g + (r₁ - r₂) = 0 := by linear_combination heq
  set dq := q₁ - q₂
  set dr := r₁ - r₂
  have hdr_deg : ∀ i j, d ≤ j → PowerSeries.coeff j (sliceX dr i) = 0 := by
    intro i j hj
    rw [coeff_sliceX, map_sub]
    have h1 : coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) r₁ = 0 :=
      hr₁ _ (by simp; omega)
    have h2 : coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) r₂ = 0 :=
      hr₂ _ (by simp; omega)
    rw [h1, h2, sub_zero]
  have hboth : ∀ i : ℕ, sliceX dq i = 0 ∧ sliceX dr i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hi := congr_arg (fun f ↦ sliceX f i) hzero
      rw [sliceX_add, sliceX_mul, sliceX_zero] at hi
      have hsum : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
          sliceX dq ab.1 * sliceX g ab.2 = sliceX dq i * sliceX g 0 := by
        rw [Finset.sum_eq_single (i, 0)]
        · intro ab hab hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          have hlt : ab.1 < i := by
            by_contra hge
            apply hne; exact Prod.ext (by omega) (by omega)
          rw [(ih ab.1 hlt).1, zero_mul]
        · intro hnot; exfalso; apply hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      rw [hsum, hu₀] at hi
      have hdr0 : sliceX dr i = 0 := by
        ext j
        rw [map_zero]
        by_cases hj : d ≤ j
        · exact hdr_deg i j hj
        · have hcj := congr_arg (PowerSeries.coeff j) hi
          rw [map_add, map_zero, show sliceX dq i * (PowerSeries.X ^ d * (u₀ : PowerSeries ℂ)) =
              PowerSeries.X ^ d * (sliceX dq i * (u₀ : PowerSeries ℂ)) by ring,
            coeff_X_pow_mul_ps, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_add] at hcj
          exact hcj
      rw [hdr0, add_zero] at hi
      have hdq0 : sliceX dq i = 0 := by
        have hmul : PowerSeries.X ^ d * (sliceX dq i * (u₀ : PowerSeries ℂ)) = 0 := by
          linear_combination hi
        have h1 : sliceX dq i * (u₀ : PowerSeries ℂ) = 0 := by
          ext j
          have hcj := congr_arg (PowerSeries.coeff (j + d)) hmul
          rw [coeff_X_pow_mul_ps, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : d ≤ j + d) h), Nat.add_sub_cancel, map_zero] at hcj
          exact hcj
        have h2 := congr_arg (· * (↑u₀⁻¹ : PowerSeries ℂ)) h1
        rw [mul_assoc, Units.mul_inv, mul_one, zero_mul] at h2
        exact h2
      exact ⟨hdq0, hdr0⟩
  constructor
  · apply sub_eq_zero.mp
    change dq = 0
    rw [← ofSlices_sliceX dq]
    ext e; rw [coeff_ofSlices, (hboth (e 0)).1, map_zero, map_zero]
  · apply sub_eq_zero.mp
    change dr = 0
    rw [← ofSlices_sliceX dr]
    ext e; rw [coeff_ofSlices, (hboth (e 0)).2, map_zero, map_zero]

/-! ## 4. Embedding `ℂ[[x]][y] → ℂ[[x, y]]` and Weierstrass Preparation -/

/-- Canonical `ℂ`-algebra embedding `ℂ[[x]][y] ↪ ℂ[[x, y]]`. -/
noncomputable def polyToMvPS : Polynomial (PowerSeries ℂ) →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ where
  toFun P := fun e ↦ PowerSeries.coeff (e 0) (P.coeff (e 1))
  map_one' := by
    ext e
    change PowerSeries.coeff (e 0) ((1 : Polynomial (PowerSeries ℂ)).coeff (e 1)) = coeff e 1
    simp only [Polynomial.coeff_one, coeff_one]
    by_cases h1 : e 1 = 0
    · simp only [h1, ↓reduceIte, PowerSeries.coeff_one]
      have hiff : e 0 = 0 ↔ e = 0 := by
        constructor
        · intro h0; ext s; fin_cases s <;> simp [h0, h1]
        · intro h; simp [h]
      split_ifs with ha hb hb
      · rfl
      · exact absurd (hiff.mp ha) hb
      · exact absurd (hiff.mpr hb) ha
      · rfl
    · have hne : e ≠ 0 := fun h ↦ h1 (by simp [h])
      simp [h1, hne]
  map_mul' P Q := by
    classical
    ext e
    let fP : MvPowerSeries (Fin 2) ℂ := fun e ↦ PowerSeries.coeff (e 0) (P.coeff (e 1))
    let fQ : MvPowerSeries (Fin 2) ℂ := fun e ↦ PowerSeries.coeff (e 0) (Q.coeff (e 1))
    change PowerSeries.coeff (e 0) ((P * Q).coeff (e 1)) = coeff e (fP * fQ)
    rw [coeff_mul, Polynomial.coeff_mul, map_sum]
    simp_rw [PowerSeries.coeff_mul]
    have hsig :
        (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (e 1)).sigma
            (fun _ ↦ Finset.HasAntidiagonal.antidiagonal (e 0)),
          PowerSeries.coeff x.2.1 (P.coeff x.1.1) *
          PowerSeries.coeff x.2.2 (Q.coeff x.1.2)) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (e 1),
          ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal (e 0),
            PowerSeries.coeff cd.1 (P.coeff ab.1) *
            PowerSeries.coeff cd.2 (Q.coeff ab.2) :=
      Finset.sum_sigma _ _ _
    rw [← hsig]
    symm
    refine Finset.sum_bij (fun x _ ↦ ⟨(x.1 1, x.2 1), (x.1 0, x.2 0)⟩) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : x.1 + x.2 = e := by simpa using hx
      clear hx; rename' hx' => hx
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.HasAntidiagonal.mem_antidiagonal]
      have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx
      have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hx
      simp at h0 h1; exact ⟨h1, h0⟩
    · intro x _ y _ hxy
      have h1 := (Sigma.mk.inj hxy).1
      have h2 := eq_of_heq (Sigma.mk.inj hxy).2
      have h11 := (Prod.mk.inj h1).1
      have h12 := (Prod.mk.inj h1).2
      have h01 := (Prod.mk.inj h2).1
      have h02 := (Prod.mk.inj h2).2
      refine Prod.ext ?_ ?_
      · ext s; fin_cases s <;> [exact h01; exact h11]
      · ext s; fin_cases s <;> [exact h02; exact h12]
    · intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hab
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.HasAntidiagonal.mem_antidiagonal] at hab
      refine ⟨(Finsupp.single 0 c + Finsupp.single 1 a,
               Finsupp.single 0 d + Finsupp.single 1 b), ?_, ?_⟩
      · simpa using (by ext s; fin_cases s <;> simp [hab.1, hab.2] : (Finsupp.single (0 : Fin 2) c + Finsupp.single 1 a) + (Finsupp.single 0 d + Finsupp.single 1 b) = e)
      · simp
    · intro x _; rfl
  map_zero' := by ext e; exact map_zero _
  map_add' P Q := by ext e; exact map_add _ _ _
  commutes' c := by
    ext e
    change PowerSeries.coeff (e 0) ((Polynomial.C (PowerSeries.C c)).coeff (e 1)) = coeff e (C c)
    simp only [coeff_C]
    rw [Polynomial.coeff_C]
    by_cases h1 : e 1 = 0
    · simp only [h1, ↓reduceIte, PowerSeries.coeff_C]
      have hiff : e 0 = 0 ↔ e = 0 := by
        constructor
        · intro h0; ext s; fin_cases s <;> simp [h0, h1]
        · intro h; simp [h]
      split_ifs with ha hb hb
      · rfl
      · exact absurd (hiff.mp ha) hb
      · exact absurd (hiff.mpr hb) ha
      · rfl
    · have hne : e ≠ 0 := fun h ↦ h1 (by simp [h])
      simp [h1, hne]

lemma coeff_polyToMvPS (P : Polynomial (PowerSeries ℂ)) (e : Fin 2 →₀ ℕ) :
    coeff e (polyToMvPS P) = PowerSeries.coeff (e 0) (P.coeff (e 1)) := rfl

lemma polyToMvPS_injective : Function.Injective polyToMvPS := by
  intro P Q hEq
  ext j i
  have h := congr_arg (coeff (Finsupp.single 0 i + Finsupp.single 1 j)) hEq
  simpa [coeff_polyToMvPS] using h

lemma polyToMvPS_X_pow (d : ℕ) :
    polyToMvPS (Polynomial.X ^ d) = (X 1 : MvPowerSeries (Fin 2) ℂ) ^ d := by
  ext e
  rw [coeff_polyToMvPS, Polynomial.coeff_X_pow, X_pow_eq, coeff_monomial]
  by_cases h1 : e 1 = d
  · simp only [h1, ↓reduceIte, PowerSeries.coeff_one]
    have hiff : e 0 = 0 ↔ e = Finsupp.single 1 d := by
      constructor
      · intro h0; ext s; fin_cases s <;> simp [h0, h1]
      · intro h; simp [h]
    split_ifs with ha hb hb
    · rfl
    · exact absurd (hiff.mp ha) hb
    · exact absurd (hiff.mpr hb) ha
    · rfl
  · have hne : e ≠ Finsupp.single 1 d := fun h ↦ h1 (by simp [h])
    simp [h1, hne]

/-- Convert any `r ∈ ℂ[[x, y]]` of `y`-degree `< d` into a polynomial in `ℂ[[x]][y]`
of degree `< d`. -/
lemma exists_poly_of_yDeg_lt {r : MvPowerSeries (Fin 2) ℂ} {d : ℕ}
    (hr : ∀ e : Fin 2 →₀ ℕ, d ≤ e 1 → coeff e r = 0) :
    ∃ R : Polynomial (PowerSeries ℂ),
      (∀ j, d ≤ j → R.coeff j = 0) ∧ polyToMvPS R = r := by
  let R : Polynomial (PowerSeries ℂ) :=
    ∑ j ∈ Finset.range d,
      Polynomial.C (PowerSeries.mk fun i ↦ coeff (Finsupp.single 0 i + Finsupp.single 1 j) r) *
        Polynomial.X ^ j
  have hR_coeff : ∀ j, R.coeff j =
      if j < d then PowerSeries.mk fun i ↦ coeff (Finsupp.single 0 i + Finsupp.single 1 j) r
      else 0 := by
    intro j
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j < d
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
        (fun hnot ↦ by simp at hnot; omega)]
      simp
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finset.mem_range] at hb
      simp [show j ≠ b by omega]
  refine ⟨R, ?_, ?_⟩
  · intro j hj; rw [hR_coeff, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · ext e
    rw [coeff_polyToMvPS, hR_coeff]
    by_cases h1 : e 1 < d
    · simp only [h1, ↓reduceIte, PowerSeries.coeff_mk, ← fin2_finsupp_eq e]
    · simp only [h1, ↓reduceIte, map_zero]
      exact (hr e (by omega)).symm

/-- A monic Weierstrass polynomial of degree `d` in `ℂ[[x]][y]`. -/
def IsWeierstrassPoly (W : Polynomial (PowerSeries ℂ)) (d : ℕ) : Prop :=
  W.Monic ∧ W.natDegree = d ∧ ∀ j < d, PowerSeries.constantCoeff (W.coeff j) = 0

lemma isYRegular_of_isWeierstrassPoly {W : Polynomial (PowerSeries ℂ)} {d : ℕ}
    (hW : IsWeierstrassPoly W d) :
    IsYRegular (polyToMvPS W) d := by
  rcases hW with ⟨hmon, hdeg, hlow⟩
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [coeff_sliceX, coeff_polyToMvPS]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hlow j hj
  · rw [coeff_sliceX, coeff_polyToMvPS]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, add_zero, zero_add, PowerSeries.coeff_zero_eq_constantCoeff]
    rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff, map_one]
    exact one_ne_zero

/-- **Formal Weierstrass Preparation Theorem**: every `y`-regular `g ∈ ℂ[[x, y]]` of order `d`
equals `u * polyToMvPS W` for a unit `u ∈ ℂ[[x, y]]ˣ` and a monic Weierstrass polynomial
`W ∈ ℂ[[x]][y]` of degree `d`. -/
theorem weierstrass_preparation {g : MvPowerSeries (Fin 2) ℂ} {d : ℕ}
    (hg : IsYRegular g d) :
    ∃ (u : (MvPowerSeries (Fin 2) ℂ)ˣ) (W : Polynomial (PowerSeries ℂ)),
      IsWeierstrassPoly W d ∧ g = (u : MvPowerSeries (Fin 2) ℂ) * polyToMvPS W := by
  obtain ⟨u₀, hu₀⟩ := sliceX0_eq_X_pow_mul_unit hg
  obtain ⟨q, r, hdiv, hr_deg⟩ := weierstrass_division hg ((X 1 : MvPowerSeries (Fin 2) ℂ) ^ d)
  obtain ⟨R, hR_deg, hR_eq⟩ := exists_poly_of_yDeg_lt hr_deg
  have h0 := congr_arg (fun f ↦ sliceX f 0) hdiv
  rw [sliceX_X1_pow, sliceX_add, sliceX_mul] at h0; simp only [↓reduceIte] at h0
  have hanti0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by
    ext ⟨a, b⟩; simp
  rw [hanti0, Finset.sum_singleton, hu₀] at h0
  have hr0 : sliceX r 0 = 0 := by
    ext j
    rw [map_zero]
    by_cases hj : d ≤ j
    · rw [coeff_sliceX]; exact hr_deg _ (by simp; omega)
    · have hcj := congr_arg (PowerSeries.coeff j) h0
      rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega), map_add,
        show sliceX q 0 * (PowerSeries.X ^ d * (u₀ : PowerSeries ℂ)) =
          PowerSeries.X ^ d * (sliceX q 0 * (u₀ : PowerSeries ℂ)) by ring,
        coeff_X_pow_mul_ps, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_add] at hcj
      exact hcj.symm
  rw [hr0, add_zero] at h0
  have hq0 : sliceX q 0 * (u₀ : PowerSeries ℂ) = 1 := by
    ext j
    have hcj := congr_arg (PowerSeries.coeff (j + d)) h0
    rw [PowerSeries.coeff_X_pow,
      show sliceX q 0 * (PowerSeries.X ^ d * (u₀ : PowerSeries ℂ)) =
        PowerSeries.X ^ d * (sliceX q 0 * (u₀ : PowerSeries ℂ)) by ring,
      coeff_X_pow_mul_ps, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : d ≤ j + d) h), Nat.add_sub_cancel] at hcj
    rw [PowerSeries.coeff_one]
    by_cases hj : j = 0
    · subst hj; simpa using hcj.symm
    · simp only [hj, ↓reduceIte]
      have hne : j + d ≠ d := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hcj
      exact hcj.symm
  have hq_unit : IsUnit q := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hcc : constantCoeff q * PowerSeries.constantCoeff (u₀ : PowerSeries ℂ) = 1 := by
      have h := congr_arg PowerSeries.constantCoeff hq0
      rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_sliceX] at h
      simpa [coeff_zero_eq_constantCoeff] using h
    exact isUnit_iff_exists_inv.mpr ⟨_, hcc⟩
  rcases hq_unit with ⟨uq, huq⟩
  let W : Polynomial (PowerSeries ℂ) := Polynomial.X ^ d - R
  have hW_coeff : ∀ j, W.coeff j = (if j = d then 1 else 0) - R.coeff j := by
    intro j; simp [W, Polynomial.coeff_X_pow]
  have hW_deg : W.natDegree = d := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      rw [hW_coeff, ite_eq_right_iff.mpr (fun h ↦ by omega), hR_deg j (by omega), sub_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hW_coeff]; simp only [↓reduceIte, hR_deg d le_rfl, sub_zero]
      exact one_ne_zero
  have hW_monic : W.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hW_deg, hW_coeff]; simp only [↓reduceIte]; rw [
      hR_deg d le_rfl, sub_zero]
  have hW_low : ∀ j < d, PowerSeries.constantCoeff (W.coeff j) = 0 := by
    intro j hj
    rw [hW_coeff, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_sub, map_neg, neg_eq_zero]
    have h1 := congr_arg (PowerSeries.coeff j) hr0
    rw [coeff_sliceX, ← hR_eq, coeff_polyToMvPS] at h1
    rw [(PowerSeries.coeff j).map_zero] at h1
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h1
  refine ⟨uq⁻¹, W, ⟨hW_monic, hW_deg, hW_low⟩, ?_⟩
  have hWg : polyToMvPS W = q * g := by
    rw [show W = Polynomial.X ^ d - R from rfl, map_sub, polyToMvPS_X_pow, hR_eq]
    linear_combination hdiv
  rw [hWg, ← huq, ← mul_assoc, Units.inv_mul, one_mul]

/-! ## 5. Primality Lift from `ℂ[[x]][y]` to `ℂ[[x, y]]` -/

/-- Any monic Weierstrass polynomial `W ∈ ℂ[[x]][y]` that is prime in `ℂ[[x]][y]` remains
prime in `ℂ[[x, y]]`. -/
theorem prime_polyToMvPS_of_isWeierstrassPoly {W : Polynomial (PowerSeries ℂ)} {d : ℕ}
    (hW : IsWeierstrassPoly W d) (hd : 1 ≤ d) (hprime : Prime W) :
    Prime (polyToMvPS W) := by
  have hreg := isYRegular_of_isWeierstrassPoly hW
  refine ⟨?_, ?_, ?_⟩
  · intro h0; exact hprime.ne_zero (polyToMvPS_injective (by rwa [map_zero]))
  · intro hu
    have hcc := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
    have hz : constantCoeff (polyToMvPS W) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_polyToMvPS]
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hW.2.2 0 (by omega)
    rw [hz] at hcc
    exact zero_ne_one (isUnit_zero_iff.mp hcc)
  · intro a b hab
    obtain ⟨qa, ra, ha, hra⟩ := weierstrass_division hreg a
    obtain ⟨qb, rb, hb, hrb⟩ := weierstrass_division hreg b
    obtain ⟨Ra, hRa_deg, hRa_eq⟩ := exists_poly_of_yDeg_lt hra
    obtain ⟨Rb, hRb_deg, hRb_eq⟩ := exists_poly_of_yDeg_lt hrb
    have hdvd_r : polyToMvPS W ∣ polyToMvPS (Ra * Rb) := by
      rw [map_mul, hRa_eq, hRb_eq]
      rcases hab with ⟨k, hk⟩
      refine ⟨k - qa * qb * polyToMvPS W - qa * rb - qb * ra, ?_⟩
      rw [ha, hb] at hk; linear_combination hk
    -- Divide `Ra * Rb` by the monic polynomial `W` in `ℂ[[x]][y]`.
    let Q := (Ra * Rb) /ₘ W
    let Rem := (Ra * Rb) %ₘ W
    have hdiv_poly : Rem + W * Q = Ra * Rb := Polynomial.modByMonic_add_div (Ra * Rb) W
    have hRem_deg : ∀ e : Fin 2 →₀ ℕ, d ≤ e 1 → coeff e (polyToMvPS Rem) = 0 := by
      intro e he
      rw [coeff_polyToMvPS]
      by_cases hRem0 : Rem = 0
      · simp [hRem0]
      · have hlt : Rem.natDegree < W.natDegree := by
          have h1 := Polynomial.degree_modByMonic_lt (Ra * Rb) hW.1
          rw [Polynomial.degree_eq_natDegree hRem0, Polynomial.degree_eq_natDegree hW.1.ne_zero] at h1
          exact_mod_cast h1
        rw [hW.2.1] at hlt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    rcases hdvd_r with ⟨u, hu⟩
    have hRem_eq : (u - polyToMvPS Q) * polyToMvPS W + 0 = 0 * polyToMvPS W + polyToMvPS Rem := by
      have h1 := congr_arg polyToMvPS hdiv_poly
      rw [map_add, map_mul] at h1
      linear_combination -hu - h1
    have hRem0_ps : (0 : MvPowerSeries (Fin 2) ℂ) = polyToMvPS Rem :=
      (weierstrass_division_unique hreg hRem_eq (fun _ _ ↦ by simp) hRem_deg).2
    have hRem0 : Rem = 0 := polyToMvPS_injective (by rw [map_zero]; exact hRem0_ps.symm)
    have hW_dvd_poly : W ∣ Ra * Rb := ⟨Q, by rw [← hdiv_poly, hRem0, zero_add]⟩
    rcases hprime.dvd_or_dvd hW_dvd_poly with ⟨c, hc⟩ | ⟨c, hc⟩
    · left
      refine ⟨qa + polyToMvPS c, ?_⟩
      rw [ha, ← hRa_eq, hc, map_mul]; ring
    · right
      refine ⟨qb + polyToMvPS c, ?_⟩
      rw [hb, ← hRb_eq, hc, map_mul]; ring

/-! ## 6. `UniqueFactorizationMonoid (PowerSeries ℂ)` and Prime Factors in `ℂ[[x, y]]` -/

/-- Every nonzero element of `PowerSeries ℂ` factors as `X^n * u` with `u` a unit. -/
private lemma powerSeries_eq_X_pow_mul_unit (f : PowerSeries ℂ) (hf : f ≠ 0) :
    ∃ (n : ℕ) (u : (PowerSeries ℂ)ˣ), f = PowerSeries.X ^ n * (u : PowerSeries ℂ) := by
  classical
  have hex : ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
    by_contra h; push Not at h; exact hf (by ext n; exact h n)
  set n := Nat.find hex
  have hn_ne : PowerSeries.coeff n f ≠ 0 := Nat.find_spec hex
  have hn_min : ∀ j < n, PowerSeries.coeff j f = 0 := fun j hj ↦ by
    by_contra hne; exact Nat.find_min hex hj hne
  have hu : IsUnit (psTail n f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_psTail, zero_add]
    exact isUnit_iff_ne_zero.mpr hn_ne
  rcases hu with ⟨u, hu⟩
  refine ⟨n, u, ?_⟩
  rw [hu]
  have hhead : psHead n f = 0 := by
    ext j; rw [coeff_psHead, map_zero]
    split_ifs with hj
    · exact hn_min j hj
    · rfl
  have h := psHead_add_X_pow_mul_psTail n f
  rw [hhead, zero_add] at h
  exact h.symm

/-- Every ideal of `PowerSeries ℂ` is principal (`IsPrincipalIdealRing (PowerSeries ℂ)`). -/
private theorem powerSeries_isPrincipalIdealRing : IsPrincipalIdealRing (PowerSeries ℂ) := by
  classical
  refine ⟨fun I ↦ ?_⟩
  by_cases hI : ∀ f ∈ I, f = 0
  · refine ⟨0, ?_⟩
    ext x; simp only [Submodule.mem_span_singleton, smul_eq_mul, mul_zero]
    exact ⟨fun hx ↦ ⟨0, (hI x hx).symm⟩, fun ⟨_, h⟩ ↦ by rw [← h]; exact I.zero_mem⟩
  · push Not at hI
    have hex : ∃ n : ℕ, ∃ f ∈ I, f ≠ 0 ∧ PowerSeries.coeff n f ≠ 0 := by
      rcases hI with ⟨f, hfI, hf0⟩
      have hex' : ∃ n, PowerSeries.coeff n f ≠ 0 := by
        by_contra h; push Not at h; exact hf0 (by ext n; exact h n)
      rcases hex' with ⟨n, hn⟩
      exact ⟨n, f, hfI, hf0, hn⟩
    set n := Nat.find hex
    obtain ⟨f₀, hf₀I, hf₀_ne, hf₀_c⟩ := Nat.find_spec hex
    have hn_min : ∀ g ∈ I, ∀ j < n, PowerSeries.coeff j g = 0 := by
      intro g hgI j hj
      by_contra hne
      have hg0 : g ≠ 0 := fun h ↦ hne (by simp [h])
      exact Nat.find_min hex hj ⟨g, hgI, hg0, hne⟩
    have hf₀_fac : ∃ u₀ : (PowerSeries ℂ)ˣ, f₀ = PowerSeries.X ^ n * (u₀ : PowerSeries ℂ) := by
      have hu : IsUnit (psTail n f₀) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
          coeff_psTail, zero_add]
        exact isUnit_iff_ne_zero.mpr hf₀_c
      rcases hu with ⟨u₀, hu₀⟩
      refine ⟨u₀, ?_⟩
      rw [hu₀]
      have hhead : psHead n f₀ = 0 := by
        ext j; rw [coeff_psHead, map_zero]
        split_ifs with hj
        · exact hn_min f₀ hf₀I j hj
        · rfl
      have h := psHead_add_X_pow_mul_psTail n f₀
      rw [hhead, zero_add] at h
      exact h.symm
    obtain ⟨u₀, hu₀⟩ := hf₀_fac
    have hXn_mem : (PowerSeries.X : PowerSeries ℂ) ^ n ∈ I := by
      have h1 : f₀ * (↑u₀⁻¹ : PowerSeries ℂ) ∈ I := I.mul_mem_right _ hf₀I
      rwa [hu₀, mul_assoc, Units.mul_inv, mul_one] at h1
    refine ⟨PowerSeries.X ^ n, ?_⟩
    ext g
    simp only [Submodule.mem_span_singleton, smul_eq_mul]
    constructor
    · intro hgI
      have hhead : psHead n g = 0 := by
        ext j; rw [coeff_psHead, map_zero]
        split_ifs with hj
        · exact hn_min g hgI j hj
        · rfl
      have h := psHead_add_X_pow_mul_psTail n g
      rw [hhead, zero_add] at h
      exact ⟨psTail n g, by rw [mul_comm]; exact h⟩
    · rintro ⟨q, rfl⟩
      exact I.mul_mem_left q hXn_mem

/-- Every monic Weierstrass polynomial `W ∈ ℂ[[x]][y]` of degree `d ≥ 1` has a monic
Weierstrass prime divisor `W₁ ∈ ℂ[[x]][y]` of degree `d₁ ≥ 1`. -/
private lemma exists_weierstrass_prime_dvd {W : Polynomial (PowerSeries ℂ)} {d : ℕ}
    (hW : IsWeierstrassPoly W d) (hd : 1 ≤ d) :
    ∃ (W₁ : Polynomial (PowerSeries ℂ)) (d₁ : ℕ),
      1 ≤ d₁ ∧ IsWeierstrassPoly W₁ d₁ ∧ Prime W₁ ∧ W₁ ∣ W := by
  let _ : IsPrincipalIdealRing (PowerSeries ℂ) := powerSeries_isPrincipalIdealRing
  let _ : UniqueFactorizationMonoid (PowerSeries ℂ) :=
    PrincipalIdealRing.to_uniqueFactorizationMonoid
  have hW_ne : W ≠ 0 := hW.1.ne_zero
  have hW_not_unit : ¬ IsUnit W := by
    intro hu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hWdeg := hW.2.1; omega
  obtain ⟨P, hP_irr, hP_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hW_not_unit hW_ne
  rcases hP_dvd with ⟨Q, hQ⟩
  -- Evaluate `W = P * Q` at `x = 0` in `ℂ[y]`: `Y^d = P₀(Y) * Q₀(Y)`.
  let φ : Polynomial (PowerSeries ℂ) →+* Polynomial ℂ :=
    Polynomial.mapRingHom PowerSeries.constantCoeff
  have hφW : φ W = Polynomial.X ^ d := by
    ext j
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_X_pow]
    by_cases hj : j < d
    · simp only [show j ≠ d by omega, ↓reduceIte]
      exact hW.2.2 j hj
    · by_cases hjd : j = d
      · subst hjd; simp only [↓reduceIte]; rw [← hW.2.1, ← Polynomial.leadingCoeff, hW.1.leadingCoeff, map_one]
      · simp only [hjd, ↓reduceIte]
        have hWdeg := hW.2.1; rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hPQ0 : φ P * φ Q = Polynomial.X ^ d := by
    rw [← map_mul, ← hQ, hφW]
  -- In `ℂ[y]`, every divisor of `X^d` is `c * X^k` with `c ≠ 0`.
  have hdvd_X_pow : ∀ (A : Polynomial ℂ), A ∣ Polynomial.X ^ d →
      ∃ (c : ℂ) (k : ℕ), c ≠ 0 ∧ A = Polynomial.C c * Polynomial.X ^ k := by
    intro A hA
    obtain ⟨k, hle, hass⟩ := (dvd_prime_pow Polynomial.prime_X d).mp hA
    rcases hass with ⟨u, hu⟩
    have hc_ne : ((↑u⁻¹ : Polynomial ℂ)).coeff 0 ≠ 0 := by
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit u⁻¹.isUnit
      intro h0
      have hu0 : (↑u⁻¹ : Polynomial ℂ) = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero]
      exact u⁻¹.ne_zero hu0
    have hu_eq : (↑u⁻¹ : Polynomial ℂ) = Polynomial.C ((↑u⁻¹ : Polynomial ℂ).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit u⁻¹.isUnit)
    refine ⟨(↑u⁻¹ : Polynomial ℂ).coeff 0, k, hc_ne, ?_⟩
    rw [← hu_eq, mul_comm, ← hu, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨cP, dP, hcP, hP0⟩ := hdvd_X_pow (φ P) ⟨φ Q, hPQ0.symm⟩
  obtain ⟨cQ, dQ, hcQ, hQ0⟩ := hdvd_X_pow (φ Q) ⟨φ P, by rw [mul_comm]; exact hPQ0.symm⟩
  have hsum_d : dP + dQ = d := by
    have hdeg1 := congr_arg Polynomial.natDegree hPQ0
    rw [hP0, hQ0, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_mul
        (mul_ne_zero (Polynomial.C_ne_zero.mpr hcP) (pow_ne_zero dP Polynomial.X_ne_zero))
        (mul_ne_zero (Polynomial.C_ne_zero.mpr hcQ) (pow_ne_zero dQ Polynomial.X_ne_zero)),
      Polynomial.natDegree_C_mul hcP, Polynomial.natDegree_C_mul hcQ,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg1
    exact hdeg1
  have hP_ne : P ≠ 0 := hP_irr.ne_zero
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hW_ne (by rw [hQ, h0, mul_zero])
  have hleP : dP ≤ P.natDegree := by
    have h1 : (φ P).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
    rwa [hP0, Polynomial.natDegree_C_mul hcP, Polynomial.natDegree_X_pow] at h1
  have hleQ : dQ ≤ Q.natDegree := by
    have h1 : (φ Q).natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    rwa [hQ0, Polynomial.natDegree_C_mul hcQ, Polynomial.natDegree_X_pow] at h1
  have hdegPQ : P.natDegree + Q.natDegree = d := by
    rw [← Polynomial.natDegree_mul hP_ne hQ_ne, ← hQ, hW.2.1]
  have hdP_eq : P.natDegree = dP := by omega
  -- `P.leadingCoeff` has nonzero constant term `cP`, so it is a unit in `ℂ[[x]]`.
  have hlead_cc : PowerSeries.constantCoeff P.leadingCoeff = cP := by
    have h1 := congr_arg (fun f : Polynomial ℂ ↦ f.coeff dP) hP0
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at h1
    rwa [← hdP_eq] at h1
  have hlead_unit : IsUnit P.leadingCoeff := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hlead_cc]
    exact isUnit_iff_ne_zero.mpr hcP
  rcases hlead_unit with ⟨ul, hul⟩
  -- Normalize `W₁ := C ul⁻¹ * P`: monic Weierstrass of degree `dP ≥ 1` and prime in `ℂ[[x]][y]`.
  let W₁ : Polynomial (PowerSeries ℂ) := Polynomial.C (↑ul⁻¹ : PowerSeries ℂ) * P
  have hW₁_deg : W₁.natDegree = dP := by
    simp only [W₁]; rw [Polynomial.natDegree_C_mul (Units.ne_zero ul⁻¹), hdP_eq]
  have hW₁_monic : W₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hW₁_deg, Polynomial.coeff_C_mul,
      ← hdP_eq, ← Polynomial.leadingCoeff, ← hul, Units.inv_mul]
  have hW₁_low : ∀ j < dP, PowerSeries.constantCoeff (W₁.coeff j) = 0 := by
    intro j hj
    rw [Polynomial.coeff_C_mul, map_mul]
    have h1 := congr_arg (fun f : Polynomial ℂ ↦ f.coeff j) hP0
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, show j ≠ dP by omega, ↓reduceIte, mul_zero] at h1
    rw [h1, mul_zero]
  have hW₁_pos : 1 ≤ dP := by
    by_contra h0
    have hdP0 : dP = 0 := by omega
    have hP_unit : IsUnit P := by
      have hP_eq : P = Polynomial.C P.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdP_eq, hdP0]
        exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      rw [hP_eq, ← hul]
      exact ul.isUnit.map Polynomial.C
    exact hP_irr.not_isUnit hP_unit
  have hCu_unit : IsUnit (Polynomial.C (↑ul⁻¹ : PowerSeries ℂ)) :=
    ul⁻¹.isUnit.map Polynomial.C
  have hW₁_prime : Prime W₁ := by
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
    exact (Associated.prime ⟨hCu_unit.unit, by simp [W₁, mul_comm]⟩) hP_prime
  have hW₁_dvd : W₁ ∣ W := by
    refine ⟨Polynomial.C (ul : PowerSeries ℂ) * Q, ?_⟩
    rw [hQ]
    dsimp only [W₁]
    rw [mul_assoc, mul_left_comm P, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  exact ⟨W₁, dP, hW₁_pos, ⟨hW₁_monic, hW₁_deg, hW₁_low⟩, hW₁_prime, hW₁_dvd⟩

/-! ## 7. Linear Shear to `y`-Regularity and Main Factorization Theorems -/

/-- Any nonzero non-unit `f ∈ ℂ[[x, y]]` admits a prime divisor `p ∈ ℂ[[x, y]]` with
`constantCoeff p = 0`. -/
theorem exists_prime_dvd_of_nonunit (f : MvPowerSeries (Fin 2) ℂ)
    (hf0 : f ≠ 0) (hcc : constantCoeff f = 0) :
    ∃ p : MvPowerSeries (Fin 2) ℂ, Prime p ∧ constantCoeff p = 0 ∧ p ∣ f := by
  classical
  have hex : ∃ n : ℕ, ∃ e : Fin 2 →₀ ℕ, totalDeg e = n ∧ coeff e f ≠ 0 :=
    exists_totalDeg_coeff_ne_zero f hf0
  set d := Nat.find hex
  obtain ⟨e₀, he₀_deg, he₀_ne⟩ := Nat.find_spec hex
  change totalDeg e₀ = d at he₀_deg
  have hd_min : ∀ e : Fin 2 →₀ ℕ, totalDeg e < d → coeff e f = 0 := fun e he ↦ by
    by_contra hne; exact Nat.find_min hex he ⟨e, rfl, hne⟩
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have he0 : e₀ = 0 := by
      ext s; fin_cases s <;> simp only [totalDeg] at he₀_deg <;> simp <;> omega
    rw [he0, coeff_zero_eq_constantCoeff] at he₀_ne
    exact he₀_ne hcc
  -- Pick `c ∈ ℂ` so that the degree-`d` homogeneous part `H(c, 1) ≠ 0`.
  let H : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) f) * Polynomial.X ^ k
  have hH_ne : H ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (e₀ 0)) h0
    simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    have he0_le : e₀ 0 < d + 1 := by simp only [totalDeg] at he₀_deg; omega
    rw [Finset.sum_eq_single (e₀ 0) (fun b _ hb ↦ by simp [hb.symm])
      (fun hnot ↦ by simp at hnot; omega)] at hc
    simp only [↓reduceIte, mul_one] at hc
    have heq : Finsupp.single (0 : Fin 2) (e₀ 0) + Finsupp.single 1 (d - e₀ 0) = e₀ := by
      ext s; fin_cases s <;> simp only [totalDeg] at he₀_deg <;> simp ; omega
    rw [heq] at hc
    exact he₀_ne hc
  obtain ⟨c, -, hc⟩ := Set.Infinite.exists_notMem_finite
    (Set.infinite_univ (α := ℂ)) (Finset.finite_toSet H.roots.toFinset)
  have hHc_ne : H.eval c ≠ 0 := fun hroot ↦
    hc (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH_ne).mpr hroot))
  -- Apply the invertible linear shear `Φ(x, y) = (x + c y, y)`, `Ψ(x, y) = (x - c y, y)`.
  let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0 + C c * X 1, X 1]
  let Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0 - C c * X 1, X 1]
  have hΦ0 : ∀ j, constantCoeff (Φ j) = 0 := fun j ↦ by
    fin_cases j <;> simp [Φ, map_add, map_mul, constantCoeff_X]
  have hΨ0 : ∀ j, constantCoeff (Ψ j) = 0 := fun j ↦ by
    fin_cases j <;> simp [Ψ, map_sub, map_mul, constantCoeff_X]
  have hsubΦ := hasSubst_of_constantCoeff_zero hΦ0
  have hsubΨ := hasSubst_of_constantCoeff_zero hΨ0
  have hΨΦ : (fun s : Fin 2 ↦ subst Ψ (Φ s)) = X := by
    funext j; fin_cases j
    · dsimp only [Φ, Fin.mk_zero, Matrix.cons_val_zero]; rw [← substAlgHom_apply hsubΨ]
      have hC : substAlgHom (R := ℂ) hsubΨ (C c) = C c := AlgHom.commutes _ c
      rw [map_add, map_mul, hC, substAlgHom_X, substAlgHom_X]
      simp only [Ψ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · exact subst_X hsubΨ 1
  have hΦΨ : (fun s : Fin 2 ↦ subst Φ (Ψ s)) = X := by
    funext j; fin_cases j
    · dsimp only [Ψ, Fin.mk_zero, Matrix.cons_val_zero]; rw [← substAlgHom_apply hsubΦ]
      have hC : substAlgHom (R := ℂ) hsubΦ (C c) = C c := AlgHom.commutes _ c
      rw [map_sub, map_mul, hC, substAlgHom_X, substAlgHom_X]
      simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · exact subst_X hsubΦ 1
  -- Show `g := subst Φ f` is `y`-regular of order `d`.
  set g := subst Φ f
  have hprod_evalU0 : ∀ (e : Fin 2 →₀ ℕ) (j : ℕ),
      coeff (Finsupp.single 1 j) (e.prod fun s m ↦ (Φ s) ^ m) =
        if j = e 0 + e 1 then c ^ (e 0) else 0 := by
    intro e j
    rw [fin2_finsupp_prod e (fun s m ↦ (Φ s) ^ m) (fun _ ↦ pow_zero _)]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hbin : (X 0 + C c * X 1 : MvPowerSeries (Fin 2) ℂ) ^ (e 0) =
        ∑ r ∈ Finset.range (e 0 + 1),
          C (((e 0).choose r : ℂ) * c ^ (e 0 - r)) * (X 0 ^ r * X 1 ^ (e 0 - r)) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_pow, ← map_pow, map_mul, map_natCast, map_pow]; ring
    rw [hbin, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single 0]
    · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, one_mul,
        mul_assoc, ← pow_add, coeff_C_mul, X_pow_eq, coeff_monomial]
      by_cases h1 : j = e 0 + e 1
      · subst h1; simp
      · have hne : (Finsupp.single (1 : Fin 2) j) ≠ Finsupp.single 1 (e 0 + e 1) := by
          intro h; apply h1
          have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) h; simpa using this
        rw [ite_eq_right h1, ite_eq_right hne, mul_zero]
    · intro r _ hr
      rw [mul_assoc, coeff_C_mul, mul_assoc (X 0 ^ r), ← pow_add, coeff_X0_pow_mul_X1_pow]
      have hne : Finsupp.single (1 : Fin 2) j ≠
          Finsupp.single 0 r + Finsupp.single 1 (e 0 - r + e 1) := by
        intro h; apply hr
        have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
        simpa using this.symm
      rw [ite_eq_right hne, mul_zero]
    · intro h0; simp at h0
  have hg_reg : IsYRegular g d := by
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [coeff_sliceX]
      simp only [Finsupp.single_zero, zero_add]
      rw [coeff_subst hsubΦ]
      refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
      rw [hprod_evalU0 e j]
      by_cases he : j = e 0 + e 1
      · have hlt : totalDeg e < d := by simp only [totalDeg]; omega
        rw [hd_min e hlt, zero_smul]
      · simp [he]
    · rw [coeff_sliceX]
      simp only [Finsupp.single_zero, zero_add]
      rw [coeff_subst hsubΦ]
      let S : Finset (Fin 2 →₀ ℕ) :=
        (Finset.range (d + 1)).image (fun k ↦ Finsupp.single (0 : Fin 2) k + Finsupp.single 1 (d - k))
      have hsupp : Function.support (fun e : Fin 2 →₀ ℕ ↦
          coeff e f • coeff (Finsupp.single 1 d) (e.prod fun s m ↦ (Φ s) ^ m)) ⊆
          (S : Set (Fin 2 →₀ ℕ)) := by
        intro e he
        rw [Function.mem_support, hprod_evalU0 e d] at he
        have hd_eq : d = e 0 + e 1 := by by_contra hne; simp [hne] at he
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨e 0, Finset.mem_range.mpr (by omega), ?_⟩
        ext s; fin_cases s <;> simp ; omega
      rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image]
      · have hEq : ∑ k ∈ Finset.range (d + 1),
            coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 (d - k)) f •
              coeff (Finsupp.single 1 d)
                ((Finsupp.single (0 : Fin 2) k + Finsupp.single 1 (d - k)).prod
                  fun s m ↦ (Φ s) ^ m) = H.eval c := by
          simp only [H, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [hprod_evalU0 _ d]
          have hdk : k + (d - k) = d := by omega
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
            zero_ne_one, one_ne_zero, add_zero, zero_add, hdk, smul_eq_mul]
        rw [hEq]
        exact hHc_ne
      · intro k₁ _ k₂ _ hEq
        have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hEq
        simpa using this
  -- Apply Weierstrass Preparation + UFD factorization in `ℂ[[x]][y]`, then pull back via `Ψ`.
  obtain ⟨u, W, hW, hg_eq⟩ := weierstrass_preparation hg_reg
  obtain ⟨W₁, d₁, hd₁, hW₁, hW₁_prime, hW₁_dvd⟩ := exists_weierstrass_prime_dvd hW hd_pos
  have hP_prime : Prime (polyToMvPS W₁) := prime_polyToMvPS_of_isWeierstrassPoly hW₁ hd₁ hW₁_prime
  have hP_dvd_g : polyToMvPS W₁ ∣ g := by
    rcases hW₁_dvd with ⟨Q, hQ⟩
    refine ⟨(u : MvPowerSeries (Fin 2) ℂ) * polyToMvPS Q, ?_⟩
    rw [hg_eq, hQ, map_mul]; ring
  let p := subst Ψ (polyToMvPS W₁)
  -- `subst Ψ` is a ring automorphism with inverse `subst Φ`, so it preserves `Prime` and `∣`.
  have hΨ_inv : ∀ x : MvPowerSeries (Fin 2) ℂ, subst Φ (subst Ψ x) = x := fun x ↦ by
    rw [subst_comp_subst_apply hsubΨ hsubΦ, hΦΨ, subst_self_eq]
  have hΦ_inv : ∀ x : MvPowerSeries (Fin 2) ℂ, subst Ψ (subst Φ x) = x := fun x ↦ by
    rw [subst_comp_subst_apply hsubΦ hsubΨ, hΨΦ, subst_self_eq]
  refine ⟨p, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro hp0
      have h1 := congr_arg (subst Φ) hp0
      rw [hΨ_inv, ← substAlgHom_apply hsubΦ, map_zero] at h1
      exact hP_prime.ne_zero h1
    · intro hpu
      have hu' : IsUnit (polyToMvPS W₁) := by
        rcases hpu with ⟨v, hv⟩
        refine isUnit_iff_exists_inv.mpr ⟨subst Φ (↑v⁻¹ : MvPowerSeries (Fin 2) ℂ), ?_⟩
        have h1 : substAlgHom (R := ℂ) hsubΦ (p * (↑v⁻¹ : MvPowerSeries (Fin 2) ℂ)) =
            substAlgHom (R := ℂ) hsubΦ 1 := by rw [← hv, Units.mul_inv]
        rw [map_mul, map_one] at h1
        simp only [substAlgHom_apply] at h1
        rwa [hΨ_inv] at h1
      exact hP_prime.not_isUnit hu'
    · intro a b hab
      rcases hab with ⟨q, hq⟩
      have h1 := congr_arg (substAlgHom (R := ℂ) hsubΦ) hq
      simp only [map_mul] at h1
      simp only [substAlgHom_apply] at h1
      rw [hΨ_inv] at h1
      rcases hP_prime.dvd_or_dvd ⟨subst Φ q, h1⟩ with ⟨c, hc⟩ | ⟨c, hc⟩
      · left
        refine ⟨subst Ψ c, ?_⟩
        have h2 := congr_arg (substAlgHom (R := ℂ) hsubΨ) hc
        rw [map_mul] at h2
        simp only [substAlgHom_apply] at h2
        rwa [hΦ_inv] at h2
      · right
        refine ⟨subst Ψ c, ?_⟩
        have h2 := congr_arg (substAlgHom (R := ℂ) hsubΨ) hc
        rw [map_mul] at h2
        simp only [substAlgHom_apply] at h2
        rwa [hΦ_inv] at h2
  · have hW₁_cc : constantCoeff (polyToMvPS W₁) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_polyToMvPS]
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hW₁.2.2 0 (by omega)
    exact constantCoeff_subst_zero hΨ0 hW₁_cc
  · rcases hP_dvd_g with ⟨q, hq⟩
    refine ⟨subst Ψ q, ?_⟩
    have h1 := congr_arg (substAlgHom (R := ℂ) hsubΨ) hq
    rw [map_mul] at h1
    simp only [substAlgHom_apply] at h1; change subst Ψ (subst Φ f) = p * subst Ψ q at h1
    rwa [hΦ_inv] at h1

/-- **Separatrix Inheritance for Prime Factors**: if `f ≠ 0` is formally invariant under
`a dx + b dy` and `p` is a prime divisor of `f` in `ℂ[[x, y]]`, then `p` is also formally
invariant under `a dx + b dy`. -/
theorem invariant_of_prime_dvd {a b f p : MvPowerSeries (Fin 2) ℂ}
    (hf0 : f ≠ 0) (hp : Prime p) (hpf : p ∣ f)
    (hinv : f ∣ (a * psDeriv 1 f - b * psDeriv 0 f)) :
    p ∣ (a * psDeriv 1 p - b * psDeriv 0 p) := by
  classical
  have hp_cc : constantCoeff p = 0 := by
    by_contra hne
    exact hp.not_isUnit ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hne))
  -- Upper bound on the multiplicity `e` of `p` dividing `f`.
  obtain ⟨N, eN, heN_deg, heN_ne⟩ := exists_totalDeg_coeff_ne_zero f hf0
  have hpow_van : ∀ (k : ℕ) (e : Fin 2 →₀ ℕ), totalDeg e < k → coeff e (p ^ k) = 0 := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ m ih =>
      intro e he
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg e := by rw [← totalDeg_add, hx]
      by_cases hx2 : x.2 = 0
      · rw [hx2, coeff_zero_eq_constantCoeff, hp_cc, mul_zero]
      · have hpos : 1 ≤ totalDeg x.2 := by
          by_contra h0
          apply hx2; ext s; fin_cases s <;> simp only [totalDeg] at h0 <;> simp <;> omega
        rw [ih x.1 (by omega), zero_mul]
  have hbound : ∀ k : ℕ, N < k → ¬ (p ^ k ∣ f) := by
    intro k hk ⟨q, hq⟩
    apply heN_ne
    rw [hq]
    exact coeff_mul_eq_zero_of_totalDeg_lt (k := k) (m := 0) (hpow_van k)
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by omega)
  have hex_not : ∃ k : ℕ, ¬ (p ^ (k + 1) ∣ f) := ⟨N, hbound (N + 1) (by omega)⟩
  set e := Nat.find hex_not
  have he_not : ¬ (p ^ (e + 1) ∣ f) := Nat.find_spec hex_not
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, zero_add, pow_one] at he_not
    exact he_not hpf
  have he_dvd : p ^ e ∣ f := by
    have hlt : e - 1 < e := by omega
    have h := Nat.find_min hex_not hlt
    push Not at h
    rwa [show e - 1 + 1 = e by omega] at h
  rcases he_dvd with ⟨q, hq⟩
  have hnpq : ¬ (p ∣ q) := by
    intro ⟨q', hq'⟩
    exact he_not ⟨q', by rw [hq, hq', pow_succ]; ring⟩
  have hD_f : a * psDeriv 1 f - b * psDeriv 0 f =
      C (e : ℂ) * p ^ (e - 1) * q * (a * psDeriv 1 p - b * psDeriv 0 p) +
      p ^ e * (a * psDeriv 1 q - b * psDeriv 0 q) := by
    rw [hq, psDeriv_mul, psDeriv_mul, psDeriv_pow, psDeriv_pow]
    ring
  have hdvd_pe : p ^ e ∣ C (e : ℂ) * p ^ (e - 1) * q * (a * psDeriv 1 p - b * psDeriv 0 p) := by
    have h1 : p ^ e ∣ (a * psDeriv 1 f - b * psDeriv 0 f) := dvd_trans ⟨q, hq⟩ hinv
    rw [hD_f] at h1
    have h2 := dvd_sub h1 (dvd_mul_right (p ^ e) (a * psDeriv 1 q - b * psDeriv 0 q))
    simpa [add_sub_cancel_right] using h2
  rcases hdvd_pe with ⟨k, hk⟩
  have hpe_split : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ, show e - 1 + 1 = e by omega]
  have hpe_ne : p ^ (e - 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcancel : C (e : ℂ) * (q * (a * psDeriv 1 p - b * psDeriv 0 p)) = p * k := by
    apply mul_left_cancel₀ hpe_ne
    calc p ^ (e - 1) * (C (e : ℂ) * (q * (a * psDeriv 1 p - b * psDeriv 0 p)))
        = C (e : ℂ) * p ^ (e - 1) * q * (a * psDeriv 1 p - b * psDeriv 0 p) := by ring
      _ = p ^ e * k := hk
      _ = p ^ (e - 1) * (p * k) := by rw [hpe_split]; ring
  have heC_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_dvd_prod : p ∣ q * (a * psDeriv 1 p - b * psDeriv 0 p) := by
    refine ⟨C (e : ℂ)⁻¹ * k, ?_⟩
    have h1 := congr_arg (C (e : ℂ)⁻¹ * ·) hcancel
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ heC_ne, map_one, one_mul] at h1
    linear_combination h1
  exact (hp.dvd_or_dvd hp_dvd_prod).resolve_left hnpq

end LogarithmicRigidity
