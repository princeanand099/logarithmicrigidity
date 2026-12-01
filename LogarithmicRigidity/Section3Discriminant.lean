/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Polynomial.Basic
import LogarithmicRigidity.Section3BlowupRigidity

/-!
# Section 3 Discriminant & Coordinate Swap for Local Carnicer Induction

This module provides the two algebraic engines needed for the lexicographic induction in
Carnicer's tangency inequality (`Section3CarnicerTangency`), with zero custom axioms:

1. **Sylvester Discriminant over `ℂ[[x]]`**:
   For a monic degree-`m` (`m ≥ 2`) Weierstrass polynomial `W ∈ ℂ[[x]][y]`:
   - `sylvesterMatrix W m : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) (PowerSeries ℂ)`
   - `discPS W m := (sylvesterMatrix W m).det`
   - `discPS_ne_zero_of_squarefree`: if `polyToMvPS W` is squarefree in `ℂ[[x, y]]`,
     then `discPS W m ≠ 0`.
   - `discPS_blowXC_scale`: if `subst (blowXC c) (polyToMvPS W) = X 0 ^ m * polyToMvPS W'`
     with `W'` monic of degree `m`, then `discPS W m = PowerSeries.X ^ (m * (m - 1)) * discPS W' m`.
   - `discOrder_strict_decrease`: for `m ≥ 2`, `psOrder1D (discPS W' m) < psOrder1D (discPS W m)`.
2. **Coordinate Swap Automorphism (`swapXY`)**:
   - Swapping `X 0 ↔ X 1` in `MvPowerSeries (Fin 2) ℂ` preserves `IsNonDicriticalGerm`
     (via `isNonDicriticalGerm_swapXY`), giving Chart 2 (`x = x' y', y = y'`) directly from
     `isNonDicriticalGerm_blowXC 0`.
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-! ## 1. Univariate Power-Series Order (`psOrder1D`) -/

/-- Exact `x`-order of a nonzero `φ ∈ ℂ[[x]]` (and `0` if `φ = 0`). -/
noncomputable def psOrder1D (φ : PowerSeries ℂ) : ℕ :=
  sInf { n : ℕ | PowerSeries.coeff n φ ≠ 0 }

lemma coeff_psOrder1D_ne_zero {φ : PowerSeries ℂ} (hφ : φ ≠ 0) :
    PowerSeries.coeff (psOrder1D φ) φ ≠ 0 := by
  have hne : { n : ℕ | PowerSeries.coeff n φ ≠ 0 }.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hφ; ext n; by_contra hc
    exact (Set.eq_empty_iff_forall_notMem.mp hemp n) hc
  exact Nat.sInf_mem hne

lemma coeff_eq_zero_of_lt_psOrder1D {φ : PowerSeries ℂ} {n : ℕ} (hn : n < psOrder1D φ) :
    PowerSeries.coeff n φ = 0 := by
  by_contra hc
  exact not_lt_of_ge (Nat.sInf_le hc) hn

lemma psOrder1D_X_pow_mul (k : ℕ) {φ : PowerSeries ℂ} (hφ : φ ≠ 0) :
    psOrder1D (PowerSeries.X ^ k * φ) = k + psOrder1D φ := by
  apply le_antisymm
  · refine Nat.sInf_le ?_
    change PowerSeries.coeff (k + psOrder1D φ) (PowerSeries.X ^ k * φ) ≠ 0
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    exact coeff_psOrder1D_ne_zero hφ
  · refine le_csInf ?_ ?_
    · refine ⟨k + psOrder1D φ, ?_⟩
      change PowerSeries.coeff (k + psOrder1D φ) (PowerSeries.X ^ k * φ) ≠ 0
      rw [PowerSeries.coeff_X_pow_mul']
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
      exact coeff_psOrder1D_ne_zero hφ
    · intro n hn
      rw [Set.mem_setOf_eq, PowerSeries.coeff_X_pow_mul'] at hn
      by_cases hle : k ≤ n
      · rw [if_pos hle] at hn
        have hle' : psOrder1D φ ≤ n - k := Nat.sInf_le hn
        omega
      · rw [if_neg hle] at hn; exact absurd rfl hn

/-! ## 2. Sylvester Matrix and Discriminant over Any Commutative Ring -/

/-- The `(2m - 1) × (2m - 1)` Sylvester matrix of `W` (degree `≤ m`) and `W' = derivative W`
(degree `≤ m - 1`) over any commutative ring `R`, representing the linear map
`(A, B) ↦ A * W + B * W'` from `R[y]_{< m-1} × R[y]_{< m}` to `R[y]_{< 2m-1}` in the
standard monomial basis `1, y, ..., y^{2m-2}` (columns = input basis, rows = output coeff). -/
noncomputable def sylvesterMatrix {R : Type*} [CommRing R] (W : Polynomial R) (m : ℕ) :
    Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) R :=
  Matrix.of fun i j ↦
    if j.1 < m - 1 then
      if j.1 ≤ i.1 then W.coeff (i.1 - j.1) else 0
    else
      let k := j.1 - (m - 1)
      if k ≤ i.1 then (Polynomial.derivative W).coeff (i.1 - k) else 0

/-- Discriminant (resultant of `W` and `W'`) in `R`. -/
noncomputable def discPoly {R : Type*} [CommRing R] (W : Polynomial R) (m : ℕ) : R :=
  (sylvesterMatrix W m).det

lemma map_sylvesterMatrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W : Polynomial R) (m : ℕ) :
    (sylvesterMatrix W m).map f = sylvesterMatrix (W.map f) m := by
  ext i j
  simp only [Matrix.map_apply, sylvesterMatrix, Matrix.of_apply]
  split_ifs
  · rw [Polynomial.coeff_map]
  · rw [map_zero]
  · rw [Polynomial.derivative_map, Polynomial.coeff_map]
  · rw [map_zero]

lemma map_discPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W : Polynomial R) (m : ℕ) :
    f (discPoly W m) = discPoly (W.map f) m := by
  unfold discPoly
  rw [RingHom.map_det]
  change ((sylvesterMatrix W m).map f).det = _
  rw [map_sylvesterMatrix]

/-- Action of `sylvesterMatrix W m` on a column vector `v : Fin (2m - 1) → R`:
its `i`-th entry is the `i`-th coefficient of `A * W + B * W'` where
`A = ∑_{j < m-1} v_j y^j` and `B = ∑_{k < m} v_{m-1+k} y^k`. -/
lemma sylvesterMatrix_mulVec_eq {R : Type*} [CommRing R] {W : Polynomial R} {m : ℕ} (hm : 2 ≤ m)
    (v : Fin (2 * m - 1) → R) (i : Fin (2 * m - 1)) :
    (sylvesterMatrix W m).mulVec v i =
      ((∑ j : Fin (m - 1), Polynomial.C (v ⟨j.1, by omega⟩) * Polynomial.X ^ j.1) * W +
       (∑ k : Fin m, Polynomial.C (v ⟨m - 1 + k.1, by omega⟩) * Polynomial.X ^ k.1) *
         Polynomial.derivative W).coeff i.1 := by
  rw [Matrix.mulVec, dotProduct]
  rw [Polynomial.coeff_add, Finset.sum_mul, Finset.sum_mul,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ (n : ℕ) (a : R) (P : Polynomial R),
      (Polynomial.C a * Polynomial.X ^ n * P).coeff i.1 =
        if n ≤ i.1 then P.coeff (i.1 - n) * a else 0 := by
    intro n a P
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> ring
  simp only [hterm]
  -- Split `∑ j : Fin (2*m - 1)` into `j.1 < m - 1` and `m - 1 ≤ j.1`.
  have hsplit : ∀ f : Fin (2 * m - 1) → R,
      ∑ j : Fin (2 * m - 1), f j =
        (∑ j : Fin (m - 1), f ⟨j.1, by omega⟩) +
        (∑ k : Fin m, f ⟨m - 1 + k.1, by omega⟩) := by
    intro f
    have heq : 2 * m - 1 = (m - 1) + m := by omega
    let e : Fin (m - 1) ⊕ Fin m ≃ Fin (2 * m - 1) :=
      finSumFinEquiv.trans (finCongr heq.symm)
    rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
    rfl
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sylvesterMatrix, Matrix.of_apply, j.2, ↓reduceIte]
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnot : ¬ (m - 1 + k.1 < m - 1) := by omega
    simp only [sylvesterMatrix, Matrix.of_apply, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    split_ifs <;> ring

/-! ## 3. Non-Vanishing of `discPoly W m` for Squarefree Weierstrass Polynomials -/

/-- If `W ∈ ℂ[[x]][y]` is a Weierstrass polynomial of degree `m ≥ 2` such that `polyToMvPS W`
is squarefree in `ℂ[[x, y]]`, then `discPoly W m ≠ 0`. -/
theorem discPoly_ne_zero_of_squarefree {W : Polynomial (PowerSeries ℂ)} {m : ℕ} (hm : 2 ≤ m)
    (hW : IsWeierstrassPoly W m) (hsqf : Squarefree (polyToMvPS W)) :
    discPoly W m ≠ 0 := by
  classical
  intro hdet0
  let R := PowerSeries ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let WK : Polynomial K := W.map ι
  have hWK_monic : WK.Monic := hW.1.map ι
  have hWK_deg : WK.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hW.2.1]
  have hdetK : (sylvesterMatrix WK m).det = 0 := by
    change discPoly WK m = 0
    rw [← map_discPoly ι W m, hdet0, map_zero]
  -- Over the field `K`, a singular matrix has a nonzero vector in its kernel!
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetK
  let A : Polynomial K := ∑ j : Fin (m - 1), Polynomial.C (v ⟨j.1, by omega⟩) * Polynomial.X ^ j.1
  let B : Polynomial K := ∑ k : Fin m, Polynomial.C (v ⟨m - 1 + k.1, by omega⟩) * Polynomial.X ^ k.1
  have hA_deg : A.natDegree < m - 1 ∨ A = 0 := by
    by_cases hA0 : A = 0
    · exact Or.inr hA0
    · left
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j _ ↦ ?_⟩
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) j.2
  have hB_deg : B.natDegree < m ∨ B = 0 := by
    by_cases hB0 : B = 0
    · exact Or.inr hB0
    · left
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun k _ ↦ ?_⟩
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) k.2
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h0; push Not at h0
    apply hv_ne; funext idx
    by_cases hlt : idx.1 < m - 1
    · have hcoeff := congr_arg (fun P : Polynomial K ↦ P.coeff idx.1) h0.1
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
      rw [Finset.sum_eq_single (⟨idx.1, hlt⟩ : Fin (m - 1))] at hcoeff
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff; exact hcoeff
      · intro j _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          show idx.1 ≠ j.1 from fun h ↦ hne (Fin.ext h.symm)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hk : idx.1 - (m - 1) < m := by omega
      have hcoeff := congr_arg (fun P : Polynomial K ↦ P.coeff (idx.1 - (m - 1))) h0.2
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
      rw [Finset.sum_eq_single (⟨idx.1 - (m - 1), hk⟩ : Fin m)] at hcoeff
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hcoeff
        have hidx : (⟨m - 1 + (idx.1 - (m - 1)), by omega⟩ : Fin (2 * m - 1)) = idx := by
          ext; dsimp; omega
        rwa [hidx] at hcoeff
      · intro k _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          show idx.1 - (m - 1) ≠ k.1 from fun h ↦ hne (Fin.ext h.symm)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hAW_BW' : A * WK + B * Polynomial.derivative WK = 0 := by
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < 2 * m - 1
    · have h1 := sylvesterMatrix_mulVec_eq (W := WK) hm v ⟨n, hn⟩
      have h2 := congr_fun hv_ker ⟨n, hn⟩
      rw [h2] at h1
      exact h1.symm
    · rw [Polynomial.coeff_add]
      have h1 : (A * WK).coeff n = 0 := by
        rcases hA_deg with hlt | hA0
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt Polynomial.natDegree_mul_le (by rw [hWK_deg]; omega))
        · rw [hA0]; simp
      have h2 : (B * Polynomial.derivative WK).coeff n = 0 := by
        rcases hB_deg with hlt | hB0
        · have hdeg' : (Polynomial.derivative WK).natDegree ≤ m - 1 := by
            exact le_trans (Polynomial.natDegree_derivative_le WK) (by rw [hWK_deg])
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega))
        · rw [hB0]; simp
      rw [h1, h2, add_zero]
  -- Deduce `B ≠ 0` and `gcd WK (derivative WK)` has degree ≥ 1 in `K[y]`.
  have hB_ne : B ≠ 0 := by
    intro hB0; rw [hB0, zero_mul, add_zero] at hAW_BW'
    have hA0 : A = 0 := (mul_eq_zero.mp hAW_BW').resolve_right hWK_monic.ne_zero
    exact hAB_ne.elim (· hA0) (· hB0)
  have hWK'_ne : Polynomial.derivative WK ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : Polynomial K ↦ P.coeff (m - 1)) h0
    have hm1 : m - 1 + 1 = m := by omega
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, hm1] at hc
    have hlc : WK.coeff m = 1 := by
      rw [← hWK_deg, ← Polynomial.leadingCoeff, hWK_monic.leadingCoeff]
    rw [hlc, one_mul, ← Nat.cast_add_one, hm1] at hc
    have hm0 : (m : ℂ) = 0 := by
      have hC0 : PowerSeries.C (m : ℂ) = 0 := hι_inj (by simpa [ι] using hc)
      simpa using congr_arg PowerSeries.constantCoeff hC0
    exact (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)) hm0
  set D := EuclideanDomain.gcd WK (Polynomial.derivative WK)
  have hD_deg : 1 ≤ D.natDegree := by
    by_contra h0
    have hD_unit : IsUnit D := by
      have hD_ne : D ≠ 0 := fun hz ↦
        hWK_monic.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left WK _))
      have hd0 : D.natDegree = 0 := by omega
      have hc0 : D.coeff 0 ≠ 0 := fun h ↦ hD_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
    have hcop : IsCoprime WK (Polynomial.derivative WK) := by
      rcases hD_unit with ⟨uD, huD⟩
      refine ⟨(↑(uD⁻¹) : Polynomial K) * EuclideanDomain.gcdA WK (Polynomial.derivative WK),
        (↑(uD⁻¹) : Polynomial K) * EuclideanDomain.gcdB WK (Polynomial.derivative WK), ?_⟩
      have hgab := EuclideanDomain.gcd_eq_gcd_ab WK (Polynomial.derivative WK)
      calc (↑(uD⁻¹) : Polynomial K) * EuclideanDomain.gcdA WK (Polynomial.derivative WK) * WK +
            (↑(uD⁻¹) : Polynomial K) * EuclideanDomain.gcdB WK (Polynomial.derivative WK) * Polynomial.derivative WK
          = (↑(uD⁻¹) : Polynomial K) * D := by linear_combination -(↑(uD⁻¹) : Polynomial K) * hgab
        _ = 1 := by rw [huD, Units.inv_mul]
    have hWK_dvd_B : WK ∣ B := hcop.dvd_of_dvd_mul_right ⟨-A, by linear_combination hAW_BW'⟩
    have hle : WK.natDegree ≤ B.natDegree := Polynomial.natDegree_le_of_dvd hWK_dvd_B hB_ne
    rcases hB_deg with hlt | hB0
    · rw [hWK_deg] at hle; omega
    · exact hB_ne hB0
  -- Clear denominators of `D` to get a non-unit factor `Q ∈ R[y]` with `Q^2 ∣ W` in `K[y]` → `R[y]`!
  -- Actually even cleaner: pick an irreducible monic factor `P` of `D` in `K[y]` (`deg P ≥ 1`);
  -- then `P ∣ WK` and `P ∣ WK'`, so `P^2 ∣ WK` in `K[y]`. By Gauss's lemma over UFD `R = ℂ[[x]]`
  -- (using `PowerSeries.isPrincipalIdealRing` / `UniqueFactorizationMonoid`), `P` comes from a
  -- non-unit `P₀ ∈ R[y]` with `P₀^2 ∣ W`, hence `(polyToMvPS P₀)^2 ∣ polyToMvPS W`, contradicting `hsqf`!
  have hD_ne : D ≠ 0 := fun hz ↦
    hWK_monic.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left WK _))
  have hD_nu : ¬ IsUnit D := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨P, hP_irr, hP_dvd_D⟩ := WfDvdMonoid.exists_irreducible_factor hD_nu hD_ne
  have hP_deg : 1 ≤ P.natDegree := by
    by_contra h0; have hd0 : P.natDegree = 0 := by omega
    have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP_irr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
    exact hP_irr.not_isUnit (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
  have hP_dvd_WK : P ∣ WK := dvd_trans hP_dvd_D (EuclideanDomain.gcd_dvd_left _ _)
  have hP_dvd_WK' : P ∣ Polynomial.derivative WK := dvd_trans hP_dvd_D (EuclideanDomain.gcd_dvd_right _ _)
  have hP2_dvd_WK : P * P ∣ WK := by
    rcases hP_dvd_WK with ⟨Q, hQ⟩
    have hderiv : Polynomial.derivative WK = Polynomial.derivative P * Q + P * Polynomial.derivative Q := by
      rw [hQ, Polynomial.derivative_mul]
    have hP_dvd_P'Q : P ∣ Polynomial.derivative P * Q := by
      have h1 := dvd_sub hP_dvd_WK' (dvd_mul_right P (Polynomial.derivative Q))
      rwa [hderiv, add_sub_cancel_right] at h1
    have hP_not_dvd_P' : ¬ (P ∣ Polynomial.derivative P) := by
      intro hd
      have hP'_ne : Polynomial.derivative P ≠ 0 := by
        intro h0
        have hc := congr_arg (fun F : Polynomial K ↦ F.coeff (P.natDegree - 1)) h0
        have hpd : P.natDegree - 1 + 1 = P.natDegree := by omega
        rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, hpd, ← Nat.cast_add_one, hpd] at hc
        have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_irr.ne_zero
        have hdeg_ne : ((P.natDegree : ℕ) : K) ≠ 0 := by
          intro hz
          have hC0 : PowerSeries.C (P.natDegree : ℂ) = 0 := hι_inj (by simpa [ι] using hz)
          have : (P.natDegree : ℂ) = 0 := by simpa using congr_arg PowerSeries.constantCoeff hC0
          exact (Nat.cast_ne_zero.mpr (by omega : P.natDegree ≠ 0)) this
        exact mul_ne_zero hlc hdeg_ne hc
      have hle := Polynomial.natDegree_le_of_dvd hd hP'_ne
      have hlt : (Polynomial.derivative P).natDegree < P.natDegree :=
        lt_of_le_of_lt Polynomial.natDegree_derivative_le (by omega)
      omega
    have hP_dvd_Q : P ∣ Q := (hP_prime.dvd_or_dvd hP_dvd_P'Q).resolve_left hP_not_dvd_P'
    rcases hP_dvd_Q with ⟨Q', hQ'⟩
    exact ⟨Q', by rw [hQ, hQ']; ring⟩
  -- Write `WK = P * P * QK` in `K[y]`; since `W` is monic in `R[y]` and `R = ℂ[[x]]` is a DVR (hence UFD),
  -- clear denominators of `P` and `QK` and cancel the `X`-content in `R = ℂ[[x]]`!
  have hclear : ∀ E : Polynomial K, ∃ (s : R) (E₀ : Polynomial R),
      s ≠ 0 ∧ E₀.map ι = Polynomial.C (ι s) * E := by
    intro E
    have hex : ∀ j : ℕ, ∃ (a b : R), b ≠ 0 ∧ ι b * E.coeff j = ι a := by
      intro j
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (E.coeff j)
      exact ⟨a, b.1, nonZeroDivisors.ne_zero b.2, by simpa [ι, mul_comm] using hab⟩
    choose num den hden hmul using hex
    let S : R := ∏ j ∈ E.support, den j
    have hS_ne : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden j
    let E₀ : Polynomial R :=
      ∑ j ∈ E.support, Polynomial.C ((∏ k ∈ E.support.erase j, den k) * num j) * Polynomial.X ^ j
    refine ⟨S, E₀, hS_ne, ?_⟩
    ext j
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, E₀, Polynomial.finsetSum_coeff,
      Polynomial.coeff_X_pow]
    by_cases hj : j ∈ E.support
    · rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (fun hnot ↦ absurd hj hnot)]
      simp only [↓reduceIte, mul_one, map_mul]
      have hS_split : S = (∏ k ∈ E.support.erase j, den k) * den j :=
        (Finset.prod_erase_mul E.support den hj).symm
      rw [hS_split, map_mul, mul_assoc, hmul j]
    · have hEj0 : E.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [hEj0, mul_zero]
      have hsum0 : (∑ x ∈ E.support,
          (∏ k ∈ E.support.erase x, den k) * num x * (if j = x then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [show j ≠ x by intro h; subst h; exact hj hx]
      rw [hsum0, map_zero]
  rcases hP2_dvd_WK with ⟨QK, hQK⟩
  obtain ⟨s₁, P₁, hs₁, hP₁⟩ := hclear P
  obtain ⟨s₂, Q₁, hs₂, hQ₁⟩ := hclear QK
  -- Pull out `PowerSeries.X`-powers from `P₁` and `Q₁` so each is primitive (some coeff has `constantCoeff ≠ 0`).
  have hprim : ∀ (F : Polynomial R), F ≠ 0 →
      ∃ (r : ℕ) (F₀ : Polynomial R), F = Polynomial.C (PowerSeries.X ^ r) * F₀ ∧
        ∃ j, PowerSeries.constantCoeff (F₀.coeff j) ≠ 0 := by
    intro F hF
    have hne : { n : ℕ | ∃ j, PowerSeries.coeff n (F.coeff j) ≠ 0 }.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hF; ext j n
      by_contra hc; exact (Set.eq_empty_iff_forall_notMem.mp hemp n) ⟨j, hc⟩
    set r := sInf { n : ℕ | ∃ j, PowerSeries.coeff n (F.coeff j) ≠ 0 }
    obtain ⟨j₀, hj₀⟩ := Nat.sInf_mem hne
    let F₀ : Polynomial R :=
      ∑ j ∈ F.support,
        Polynomial.C (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + r) (F.coeff j)) * Polynomial.X ^ j
    refine ⟨r, F₀, ?_, j₀, ?_⟩
    · ext j n
      rw [Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      simp only [F₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hj : j ∈ F.support
      · rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (fun hnot ↦ absurd hj hnot)]
        simp only [↓reduceIte, mul_one]
        split_ifs with hle
        · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hle]
        · by_contra hc
          exact hle (Nat.sInf_le ⟨j, hc⟩)
      · have hFj0 : F.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
        rw [hFj0, map_zero]
        have hsum0 : (∑ x ∈ F.support,
            (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + r) (F.coeff x)) * (if j = x then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [show j ≠ x by intro h; subst h; exact hj hx]
        rw [hsum0]; split_ifs <;> simp
    · simp only [F₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hj₀_mem : j₀ ∈ F.support := Polynomial.mem_support_iff.mpr fun h0 ↦ by
        rw [h0, map_zero] at hj₀; exact hj₀ rfl
      rw [Finset.sum_eq_single j₀ (fun b _ hb ↦ by simp [hb.symm]) (fun hnot ↦ absurd hj₀_mem hnot)]
      simp only [↓reduceIte, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk,
        zero_add]
      exact hj₀
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hP₁
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr fun h ↦ hs₁ (hι_inj (by rwa [map_zero])))
      hP_irr.ne_zero hP₁.symm
  have hQK_ne : QK ≠ 0 := fun h0 ↦ hWK_monic.ne_zero (by rw [hQK, h0, mul_zero])
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hQ₁
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr fun h ↦ hs₂ (hι_inj (by rwa [map_zero])))
      hQK_ne hQ₁.symm
  obtain ⟨r₁, P₀, hP₀_eq, jP, hjP⟩ := hprim P₁ hP₁_ne
  obtain ⟨r₂, Q₀, hQ₀_eq, jQ, hjQ⟩ := hprim Q₁ hQ₁_ne
  -- In `R[y]`, `C (s₁^2 * s₂) * W = C (X^(2*r₁ + r₂)) * (P₀ * P₀ * Q₀)`.
  have hring_eq : Polynomial.C (s₁ * s₁ * s₂) * W =
      Polynomial.C (PowerSeries.X ^ (2 * r₁ + r₂)) * (P₀ * P₀ * Q₀) := by
    apply Polynomial.map_injective ι hι_inj
    simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
    have h1 : Polynomial.C (ι s₁) * Polynomial.C (ι s₁) * Polynomial.C (ι s₂) * WK =
        (Polynomial.C (ι s₁) * P) * (Polynomial.C (ι s₁) * P) * (Polynomial.C (ι s₂) * QK) := by
      rw [hQK]; ring
    rw [show W.map ι = WK from rfl, h1, ← hP₁, ← hQ₁, hP₀_eq, hQ₀_eq]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_pow]
    rw [show 2 * r₁ + r₂ = r₁ + r₁ + r₂ by omega, pow_add, pow_add]
    ring
  -- Factor `s₁ * s₁ * s₂ = X^a * u` with `u` a unit in `R = ℂ[[x]]`.
  have hs_ne : s₁ * s₁ * s₂ ≠ 0 := mul_ne_zero (mul_ne_zero hs₁ hs₁) hs₂
  set a := psOrder1D (s₁ * s₁ * s₂)
  let u : R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + a) (s₁ * s₁ * s₂)
  have hu_unit : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [u, PowerSeries.coeff_mk, zero_add]
    exact isUnit_iff_ne_zero.mpr (coeff_psOrder1D_ne_zero hs_ne)
  have hs_fac : s₁ * s₁ * s₂ = PowerSeries.X ^ a * u := by
    ext n; rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · simp only [u, PowerSeries.coeff_mk, Nat.sub_add_cancel hle]
    · exact coeff_eq_zero_of_lt_psOrder1D (by omega)
  -- Since `P₀` and `Q₀` are primitive (nonzero mod `X`), `P₀ * P₀ * Q₀` is also primitive!
  -- And `W` is monic (hence primitive), so `a = 2 * r₁ + r₂`!
  have hprim_mul : ∀ (F G : Polynomial R),
      (∃ j, PowerSeries.constantCoeff (F.coeff j) ≠ 0) →
      (∃ j, PowerSeries.constantCoeff (G.coeff j) ≠ 0) →
      ∃ j, PowerSeries.constantCoeff ((F * G).coeff j) ≠ 0 := by
    intro F G ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have hF' : F.map PowerSeries.constantCoeff ≠ 0 := fun h0 ↦
      hj₁ (by simpa [Polynomial.coeff_map] using congr_arg (fun q : Polynomial ℂ ↦ q.coeff j₁) h0)
    have hG' : G.map PowerSeries.constantCoeff ≠ 0 := fun h0 ↦
      hj₂ (by simpa [Polynomial.coeff_map] using congr_arg (fun q : Polynomial ℂ ↦ q.coeff j₂) h0)
    have hFG' : (F * G).map PowerSeries.constantCoeff ≠ 0 := by
      rw [Polynomial.map_mul]; exact mul_ne_zero hF' hG'
    by_contra h0; push Not at h0
    apply hFG'; ext j; rw [Polynomial.coeff_map, Polynomial.coeff_zero]; exact h0 j
  obtain ⟨jPQ, hjPQ⟩ := hprim_mul (P₀ * P₀) Q₀ (hprim_mul P₀ P₀ ⟨jP, hjP⟩ ⟨jP, hjP⟩) ⟨jQ, hjQ⟩
  have hord_eq : a = 2 * r₁ + r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Cancel `X^a`: `C u * W = C (X^(2*r₁ + r₂ - a)) * (P₀ * P₀ * Q₀)`.
      have h1 : Polynomial.C (PowerSeries.X ^ a) * (Polynomial.C u * W) =
          Polynomial.C (PowerSeries.X ^ a) * (Polynomial.C (PowerSeries.X ^ (2 * r₁ + r₂ - a)) * (P₀ * P₀ * Q₀)) := by
        calc Polynomial.C (PowerSeries.X ^ a) * (Polynomial.C u * W)
            = Polynomial.C (PowerSeries.X ^ a * u) * W := by rw [← mul_assoc, ← Polynomial.C_mul]
          _ = Polynomial.C (PowerSeries.X ^ (2 * r₁ + r₂)) * (P₀ * P₀ * Q₀) := by rw [← hs_fac, hring_eq]
          _ = Polynomial.C (PowerSeries.X ^ a) *
                (Polynomial.C (PowerSeries.X ^ (2 * r₁ + r₂ - a)) * (P₀ * P₀ * Q₀)) := by
              conv_lhs => rw [show 2 * r₁ + r₂ = a + (2 * r₁ + r₂ - a) by omega, pow_add, Polynomial.C_mul, mul_assoc]
      have hX_ne : (Polynomial.C (PowerSeries.X ^ a : R) : Polynomial R) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero a PowerSeries.X_ne_zero)
      have h2 := mul_left_cancel₀ hX_ne h1
      have hc := congr_arg (fun F : Polynomial R ↦ PowerSeries.constantCoeff (F.coeff m)) h2
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, map_mul, map_mul,
        ← hW.2.1, ← Polynomial.leadingCoeff, hW.1.leadingCoeff, map_one, mul_one,
        map_pow, PowerSeries.constantCoeff_X,
        zero_pow (by omega : 2 * r₁ + r₂ - a ≠ 0), zero_mul] at hc
      exact (PowerSeries.isUnit_iff_constantCoeff.mp hu_unit).ne_zero hc
    · have h1 : Polynomial.C (PowerSeries.X ^ (2 * r₁ + r₂)) * (Polynomial.C (PowerSeries.X ^ (a - (2 * r₁ + r₂)) * u) * W) =
          Polynomial.C (PowerSeries.X ^ (2 * r₁ + r₂)) * (P₀ * P₀ * Q₀) := by
        rw [← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, ← pow_add,
          Nat.add_sub_cancel' (by omega), ← hs_fac, hring_eq]
      have hX_ne : (Polynomial.C (PowerSeries.X ^ (2 * r₁ + r₂) : R) : Polynomial R) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero _ PowerSeries.X_ne_zero)
      have h2 := mul_left_cancel₀ hX_ne h1
      have hc := congr_arg (fun F : Polynomial R ↦ PowerSeries.constantCoeff (F.coeff jPQ)) h2
      rw [Polynomial.coeff_C_mul, map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (by omega : a - (2 * r₁ + r₂) ≠ 0), zero_mul, zero_mul] at hc
      exact hjPQ hc.symm
  -- Cancel `X^a` and `u`: `W = P₀ * P₀ * (C u⁻¹ * Q₀)`!
  rcases hu_unit with ⟨u', hu'⟩
  have hW_fac : W = P₀ * P₀ * (Polynomial.C (↑(u'⁻¹) : R) * Q₀) := by
    have h1 : Polynomial.C (PowerSeries.X ^ a) * (Polynomial.C u * W) =
        Polynomial.C (PowerSeries.X ^ a) * (P₀ * P₀ * Q₀) := by
      rw [← mul_assoc, ← Polynomial.C_mul, ← hs_fac, hring_eq, ← hord_eq]
    have hX_ne : (Polynomial.C (PowerSeries.X ^ a : R) : Polynomial R) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero a PowerSeries.X_ne_zero)
    have h2 : Polynomial.C u * W = P₀ * P₀ * Q₀ := mul_left_cancel₀ hX_ne h1
    have h3 := congr_arg (Polynomial.C (↑(u'⁻¹) : R) * ·) h2
    rw [← mul_assoc, ← Polynomial.C_mul, ← hu', Units.inv_mul, map_one, one_mul] at h3
    rw [h3]; ring
  -- Now `(polyToMvPS P₀) ^ 2 ∣ polyToMvPS W`, so `IsUnit (polyToMvPS P₀)` by `hsqf`!
  have hP₀_unit : IsUnit (polyToMvPS P₀) := by
    apply hsqf (polyToMvPS P₀)
    refine ⟨polyToMvPS (Polynomial.C (↑(u'⁻¹) : R) * Q₀), ?_⟩
    rw [← map_mul, ← map_mul, ← hW_fac]
  -- Contradiction: `P₀` has `P₀.natDegree = P.natDegree ≥ 1`, and `polyToMvPS P₀ ∣ polyToMvPS W`
  -- with `IsUnit (polyToMvPS P₀)` forces `constantCoeff (P₀.coeff 0) ≠ 0`, contradicting `W(0, y) = y^m`!
  have hcc_P₀ : PowerSeries.constantCoeff (P₀.coeff 0) ≠ 0 := by
    have h1 := (MvPowerSeries.isUnit_iff_constantCoeff).mp hP₀_unit
    rw [← coeff_zero_eq_constantCoeff, coeff_polyToMvPS] at h1
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h1.ne_zero
  -- Check `W.map constantCoeff = X^m`: then `(P₀.map constantCoeff) ∣ X^m`, so `P₀.coeff 0` has `constantCoeff = 0`
  -- unless `P₀.map constantCoeff` is a nonzero constant — in which case `constantCoeff (P₀.coeff j) = 0` for `j ≥ 1`,
  -- Wait: `P₀` has `P₀.map ι = C (ι s₁ / ι (X^r₁)) * P` of degree `≥ 1`, AND `W = P₀^2 * R₀`, so
  -- `(P₀.map constantCoeff)^2 * (R₀.map constantCoeff) = X^m` in `ℂ[y]`, hence `P₀.map constantCoeff = c * y^d`!
  -- Since `constantCoeff (P₀.coeff 0) ≠ 0`, `d = 0`, so `P₀.map constantCoeff = C c` (`c ≠ 0`),
  -- meaning `P₀(0, y) = c ≠ 0`, so `P₀` is a unit in `ℂ[[x, y]]` — WAIT: `P₀` is a polynomial in `ℂ[[x]][y]`
  -- of degree `≥ 1` whose leading coeff is divisible by `X`! That's IMPOSSIBLE because `W` is MONIC (`W = P₀^2 * R₀`
  -- forces `leadingCoeff P₀` to be a unit in `ℂ[[x]]`, so `constantCoeff (leadingCoeff P₀) ≠ 0`, hence
  -- `deg (P₀.map constantCoeff) = P₀.natDegree ≥ 1`, contradicting `P₀.map constantCoeff = C c`!)
  have hP₀_deg : 1 ≤ P₀.natDegree := by
    have h1 : (P₀.map ι).natDegree = P.natDegree := by
      have h2 : Polynomial.C (ι (PowerSeries.X ^ r₁)) * P₀.map ι = Polynomial.C (ι s₁) * P := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← hP₀_eq, hP₁]
      have hX_ne : ι (PowerSeries.X ^ r₁) ≠ 0 := fun h ↦
        pow_ne_zero r₁ PowerSeries.X_ne_zero (hι_inj (by rwa [map_zero]))
      have hs1_ne : ι s₁ ≠ 0 := fun h ↦ hs₁ (hι_inj (by rwa [map_zero]))
      have hdeg := congr_arg Polynomial.natDegree h2
      rw [Polynomial.natDegree_C_mul hX_ne, Polynomial.natDegree_C_mul hs1_ne] at hdeg
      exact hdeg
    have hle : (P₀.map ι).natDegree ≤ P₀.natDegree := Polynomial.natDegree_map_le
    omega
  have hP₀_lc_unit : IsUnit P₀.leadingCoeff := by
    have h1 : (P₀ * (P₀ * (Polynomial.C (↑(u'⁻¹) : R) * Q₀))).leadingCoeff = 1 := by
      rw [← mul_assoc, ← hW_fac]; exact hW.1.leadingCoeff
    rw [Polynomial.leadingCoeff_mul] at h1
    exact ⟨⟨P₀.leadingCoeff, (P₀ * (Polynomial.C (↑(u'⁻¹) : R) * Q₀)).leadingCoeff,
      h1, by rw [mul_comm, h1]⟩, rfl⟩
  have hP₀_map_deg : (P₀.map PowerSeries.constantCoeff).natDegree = P₀.natDegree := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hP₀_lc_unit).ne_zero
  have hW_map : W.map PowerSeries.constantCoeff = Polynomial.X ^ m := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    by_cases hj : j = m
    · subst hj; rw [if_pos rfl, ← hW.2.1, ← Polynomial.leadingCoeff, hW.1.leadingCoeff, map_one]
    · rw [if_neg hj]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact hW.2.2 j hlt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hW.2.1]; exact hgt), map_zero]
  have hP₀_dvd_Xm : P₀.map PowerSeries.constantCoeff ∣ Polynomial.X ^ m := by
    rw [← hW_map, hW_fac, Polynomial.map_mul, Polynomial.map_mul]
    exact ⟨P₀.map PowerSeries.constantCoeff *
      (Polynomial.C (↑(u'⁻¹) : R) * Q₀).map PowerSeries.constantCoeff, by ring⟩
  -- Any divisor of `X^m` of degree `≥ 1` in `ℂ[y]` is divisible by `X`, so its constant term is `0`!
  have hP₀_map_ne : P₀.map PowerSeries.constantCoeff ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP₀_map_deg; omega
  have hX_dvd : Polynomial.X ∣ P₀.map PowerSeries.constantCoeff := by
    have hdeg_ne : (P₀.map PowerSeries.constantCoeff).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hP₀_map_ne, hP₀_map_deg]
      exact_mod_cast (by omega : P₀.natDegree ≠ 0)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (P₀.map PowerSeries.constantCoeff) hdeg_ne
    have hc0 : c = 0 := by
      rcases hP₀_dvd_Xm with ⟨T, hT⟩
      have h1 := congr_arg (Polynomial.eval c) hT
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul] at h1
      rw [hc, zero_mul] at h1
      exact (pow_eq_zero_iff (by omega : m ≠ 0)).mp h1
    subst hc0
    simpa using Polynomial.dvd_iff_isRoot.mpr hc
  rcases hX_dvd with ⟨T, hT⟩
  have h0 := congr_arg (fun q : Polynomial ℂ ↦ q.coeff 0) hT
  rw [Polynomial.coeff_map, Polynomial.coeff_X_mul_zero] at h0
  exact hcc_P₀ h0

/-! ## 4. Blow-Up Scaling of the Discriminant (`discPoly_blowXC_scale`) -/

/-- Upper-triangular matrix `changeBasisMat c x n : Matrix (Fin n) (Fin n) R` representing
the linear map `P(y) ↦ P(c * x + x * y₁)` on `R[y]_{< n}`: column `j` is the expansion of
`(c * x + x * y₁)^j = ∑_{i ≤ j} C(j, i) * c^(j - i) * x^j * y₁^i`. -/
noncomputable def changeBasisMat {R : Type*} [CommRing R] (c x : R) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then ((Nat.choose j.1 i.1 : ℕ) : R) * c ^ (j.1 - i.1) * x ^ j.1 else 0

lemma det_changeBasisMat {R : Type*} [CommRing R] (c x : R) (n : ℕ) :
    (changeBasisMat c x n).det = x ^ (n * (n - 1) / 2) := by
  have htri : (changeBasisMat c x n).BlockTriangular id := by
    intro i j hij
    simp only [changeBasisMat, Matrix.of_apply]
    have hnot : ¬ (i.1 ≤ j.1) := by exact not_le.mpr hij
    rw [if_neg hnot]
  rw [Matrix.det_of_upperTriangular htri]
  have hdiag : ∀ i : Fin n, changeBasisMat c x n i i = x ^ i.1 := by
    intro i
    simp [changeBasisMat]
  simp_rw [hdiag]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]

/-- Exact action of `changeBasisMat c x n` on polynomial coefficients:
for `P` of degree `< n`, `(P.comp (C (c * x) + C x * X)).coeff i` equals
`∑_{j : Fin n} changeBasisMat c x n i j * P.coeff j.1`. -/
lemma coeff_comp_affine_eq_changeBasisMat {R : Type*} [CommRing R] (c x : R) {n : ℕ}
    {P : Polynomial R} (hP : ∀ k, n ≤ k → P.coeff k = 0) (i : Fin n) :
    (P.comp (Polynomial.C (c * x) + Polynomial.C x * Polynomial.X)).coeff i.1 =
      ∑ j : Fin n, changeBasisMat c x n i j * P.coeff j.1 := by
  have hP_sum : P = ∑ j : Fin n, Polynomial.C (P.coeff j.1) * Polynomial.X ^ j.1 := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hne
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          show k ≠ j.1 from fun h ↦ hne (Fin.ext h.symm)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [hP k (by omega)]
      symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k ≠ j.1 by omega]
  conv_lhs => rw [hP_sum]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul, mul_comm (P.coeff j.1)]
  congr 1
  -- Expand `(C (c * x) + C x * X) ^ j.1` by `add_pow`.
  rw [add_pow, Polynomial.finsetSum_coeff]
  by_cases hij : i.1 ≤ j.1
  · simp only [changeBasisMat, Matrix.of_apply, hij, ↓reduceIte]
    rw [Finset.sum_eq_single (j.1 - i.1)]
    · rw [Nat.sub_sub_self hij, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← mul_assoc,
        ← Polynomial.C_mul,
        show Polynomial.C ((c * x) ^ (j.1 - i.1) * x ^ i.1) * Polynomial.X ^ i.1 *
            ((Nat.choose j.1 (j.1 - i.1) : ℕ) : Polynomial R) =
          Polynomial.C (((Nat.choose j.1 (j.1 - i.1) : ℕ) : R) *
            ((c * x) ^ (j.1 - i.1) * x ^ i.1)) * Polynomial.X ^ i.1 by
          simp only [map_mul, map_natCast]; ring]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
        Nat.choose_symm hij, mul_pow]
      have hpow : x ^ (j.1 - i.1) * x ^ i.1 = x ^ j.1 := by
        rw [← pow_add, Nat.sub_add_cancel hij]
      linear_combination ((Nat.choose j.1 i.1 : ℕ) : R) * c ^ (j.1 - i.1) * hpow
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        show Polynomial.C ((c * x) ^ k * x ^ (j.1 - k)) * Polynomial.X ^ (j.1 - k) *
            ((Nat.choose j.1 k : ℕ) : Polynomial R) =
          Polynomial.C (((Nat.choose j.1 k : ℕ) : R) *
            ((c * x) ^ k * x ^ (j.1 - k))) * Polynomial.X ^ (j.1 - k) by
          simp only [map_mul, map_natCast]; ring]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [changeBasisMat, Matrix.of_apply, hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      show Polynomial.C ((c * x) ^ k * x ^ (j.1 - k)) * Polynomial.X ^ (j.1 - k) *
          ((Nat.choose j.1 k : ℕ) : Polynomial R) =
        Polynomial.C (((Nat.choose j.1 k : ℕ) : R) *
          ((c * x) ^ k * x ^ (j.1 - k))) * Polynomial.X ^ (j.1 - k) by
        simp only [map_mul, map_natCast]; ring]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

set_option maxHeartbeats 800000 in
-- large block-matrix determinant calculation over `PowerSeries ℂ`
/-- **Exact Blow-Up Discriminant Scaling**:
If `W, W' ∈ R[y]` (e.g. `R = PowerSeries ℂ`) satisfy `W.comp (C (c * x) + C x * X) = C (x^m) * W'`
with `x` a non-zero-divisor (e.g. `PowerSeries.X`), `W.natDegree ≤ m`, `W'.natDegree ≤ m`, and `m ≥ 2`,
then `discPoly W m = x ^ (m * (m - 1)) * discPoly W' m`. -/
theorem discPoly_blowXC_scale {W W' : Polynomial (PowerSeries ℂ)} {m : ℕ} (hm : 2 ≤ m) (c : ℂ)
    (hW_deg : W.natDegree ≤ m) (hW'_deg : W'.natDegree ≤ m)
    (hcomp : W.comp (Polynomial.C (PowerSeries.C c * PowerSeries.X) +
      Polynomial.C PowerSeries.X * Polynomial.X) = Polynomial.C (PowerSeries.X ^ m) * W') :
    discPoly W m = PowerSeries.X ^ (m * (m - 1)) * discPoly W' m := by
  let x : PowerSeries ℂ := PowerSeries.X
  let cR : PowerSeries ℂ := PowerSeries.C c
  let L : Polynomial (PowerSeries ℂ) := Polynomial.C (cR * x) + Polynomial.C x * Polynomial.X
  -- Chain rule for derivative: `W'.derivative * C (x^(m-1)) = (derivative W).comp L`!
  have hcomp' : (Polynomial.derivative W).comp L = Polynomial.C (x ^ (m - 1)) * Polynomial.derivative W' := by
    have h1 := congr_arg Polynomial.derivative hcomp
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul] at h1
    have hL' : Polynomial.derivative L = Polynomial.C x := by
      simp [L, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X]
    rw [hL'] at h1
    have hxpow : (Polynomial.C (x ^ m) : Polynomial (PowerSeries ℂ)) =
        Polynomial.C x * Polynomial.C (x ^ (m - 1)) := by
      rw [← Polynomial.C_mul, ← pow_succ', show m - 1 + 1 = m by omega]
    rw [hxpow, mul_assoc] at h1
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr PowerSeries.X_ne_zero) h1
  -- Build the block-diagonal input matrix `M_in = diag(x^m * Φ_{m-1}, x^(m-1) * Φ_m)`.
  let M_out : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) (PowerSeries ℂ) :=
    changeBasisMat cR x (2 * m - 1)
  let M_in : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) (PowerSeries ℂ) :=
    Matrix.of fun i j ↦
      if hi : i.1 < m - 1 then
        if hj : j.1 < m - 1 then
          x ^ m * changeBasisMat cR x (m - 1) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else 0
      else
        if hj : j.1 < m - 1 then 0
        else x ^ (m - 1) * changeBasisMat cR x m ⟨i.1 - (m - 1), by omega⟩ ⟨j.1 - (m - 1), by omega⟩
  -- Key matrix identity: `M_out * sylvesterMatrix W m = sylvesterMatrix W' m * M_in`!
  have hmat_eq : M_out * sylvesterMatrix W m = sylvesterMatrix W' m * M_in := by
    ext i j
    -- Column `j` of `M_out * S(W)` is the `L`-substitution of column `j` of `S(W)`.
    by_cases hj : j.1 < m - 1
    · -- First block (`j < m - 1`): `P_j = X^j * W` has degree `< 2m - 1`,
      -- and `P_j.comp L = L^j * W.comp L = (x^m * L^j) * W'`.
      have hLHS : (M_out * sylvesterMatrix W m) i j =
          ((Polynomial.X ^ j.1 * W).comp L).coeff i.1 := by
        rw [coeff_comp_affine_eq_changeBasisMat cR x (n := 2 * m - 1) (fun k hk ↦ by
          by_cases hW0 : W = 0
          · simp [hW0]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X_pow]; omega)))]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        simp only [sylvesterMatrix, Matrix.of_apply, hj, ↓reduceIte, Polynomial.coeff_X_pow_mul']
      have hRHS : (sylvesterMatrix W' m * M_in) i j =
          ((Polynomial.C (x ^ m) * L ^ j.1) * W').coeff i.1 := by
        rw [Matrix.mul_apply]
        -- Only `k < m - 1` contribute to `M_in k j`.
        have hsum_split : ∑ k : Fin (2 * m - 1), sylvesterMatrix W' m i k * M_in k j =
            ∑ k : Fin (m - 1), sylvesterMatrix W' m i ⟨k.1, by omega⟩ *
              (x ^ m * changeBasisMat cR x (m - 1) k ⟨j.1, hj⟩) := by
          have heq : 2 * m - 1 = (m - 1) + m := by omega
          let e : Fin (m - 1) ⊕ Fin m ≃ Fin (2 * m - 1) :=
            finSumFinEquiv.trans (finCongr heq.symm)
          rw [← Fintype.sum_equiv e (fun t ↦ sylvesterMatrix W' m i (e t) * M_in (e t) j) _ (fun _ ↦ rfl),
            Fintype.sum_sum_type]
          have h2 : ∑ t : Fin m, sylvesterMatrix W' m i (e (Sum.inr t)) * M_in (e (Sum.inr t)) j = 0 := by
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            have hge : ¬ ((e (Sum.inr t)).1 < m - 1) := by simp [e]
            simp [M_in, hge, hj]
          rw [h2, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hek : e (Sum.inl k) = ⟨k.1, by omega⟩ := by ext; simp [e]
          rw [hek]; simp [M_in, k.2, hj]
        rw [hsum_split]
        have hLj : L ^ j.1 = ∑ k : Fin (m - 1),
            Polynomial.C (changeBasisMat cR x (m - 1) k ⟨j.1, hj⟩) * Polynomial.X ^ k.1 := by
          apply Polynomial.ext; intro r
          rw [Polynomial.finsetSum_coeff]
          by_cases hr : r < m - 1
          · rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin (m - 1))]
            · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
              have h1 := coeff_comp_affine_eq_changeBasisMat cR x (n := m - 1)
                (P := (Polynomial.X : Polynomial (PowerSeries ℂ)) ^ j.1)
                (fun k hk ↦ by rw [Polynomial.coeff_X_pow, if_neg (by omega)]) ⟨r, hr⟩
              rw [Polynomial.pow_comp, Polynomial.X_comp] at h1
              rw [h1, Finset.sum_eq_single (⟨j.1, hj⟩ : Fin (m - 1))]
              · simp [Polynomial.coeff_X_pow]
              · intro t _ ht; simp [Polynomial.coeff_X_pow, show t.1 ≠ j.1 from fun h ↦ ht (Fin.ext h)]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · intro k _ hk; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                show r ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have hL_deg : (L ^ j.1).natDegree ≤ j.1 := by
              refine le_trans Polynomial.natDegree_pow_le ?_
              have h1 : L.natDegree ≤ 1 := by
                refine le_trans (Polynomial.natDegree_add_le _ _) ?_
                rw [Polynomial.natDegree_C, max_le_iff]
                exact ⟨Nat.zero_le 1, le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le⟩
              exact le_trans (Nat.mul_le_mul_left _ h1) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ k.1 by omega]
        rw [hLj, Finset.mul_sum, Finset.sum_mul, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (Polynomial.C (x ^ m) * (Polynomial.C (changeBasisMat cR x (m - 1) k ⟨j.1, hj⟩) *
            Polynomial.X ^ k.1)) * W' =
            Polynomial.C (x ^ m * changeBasisMat cR x (m - 1) k ⟨j.1, hj⟩) *
            (Polynomial.X ^ k.1 * W') by
          rw [map_mul, mul_assoc, mul_assoc]]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        simp only [sylvesterMatrix, Matrix.of_apply, k.2, ↓reduceIte]
        split_ifs
        · exact mul_comm _ _
        · rw [zero_mul, mul_zero]
      have hcompL : W.comp L = Polynomial.C (x ^ m) * W' := hcomp
      rw [hLHS, hRHS, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, hcompL]
      congr 1
      rw [← mul_assoc, mul_comm (L ^ j.1) (Polynomial.C (x ^ m))]
    · -- Second block (`m - 1 ≤ j`): `P_j = X^k * W'` (`k = j - (m - 1) < m`).
      set k := j.1 - (m - 1)
      have hk : k < m := by omega
      have hLHS : (M_out * sylvesterMatrix W m) i j =
          ((Polynomial.X ^ k * Polynomial.derivative W).comp L).coeff i.1 := by
        rw [coeff_comp_affine_eq_changeBasisMat cR x (n := 2 * m - 1) (fun r hr ↦ by
          by_cases hW'0 : Polynomial.derivative W = 0
          · simp [hW'0]
          · have hdeg' : (Polynomial.derivative W).natDegree ≤ m - 1 :=
              le_trans (Polynomial.natDegree_derivative_le W) (by omega)
            exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X_pow]; omega)))]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        simp only [sylvesterMatrix, Matrix.of_apply, hj, ↓reduceIte, Polynomial.coeff_X_pow_mul']
        rfl
      have hRHS : (sylvesterMatrix W' m * M_in) i j =
          ((Polynomial.C (x ^ (m - 1)) * L ^ k) * Polynomial.derivative W').coeff i.1 := by
        rw [Matrix.mul_apply]
        have hsum_split : ∑ r : Fin (2 * m - 1), sylvesterMatrix W' m i r * M_in r j =
            ∑ t : Fin m, sylvesterMatrix W' m i ⟨m - 1 + t.1, by omega⟩ *
              (x ^ (m - 1) * changeBasisMat cR x m t ⟨k, hk⟩) := by
          have heq : 2 * m - 1 = (m - 1) + m := by omega
          let e : Fin (m - 1) ⊕ Fin m ≃ Fin (2 * m - 1) :=
            finSumFinEquiv.trans (finCongr heq.symm)
          rw [← Fintype.sum_equiv e (fun s ↦ sylvesterMatrix W' m i (e s) * M_in (e s) j) _ (fun _ ↦ rfl),
            Fintype.sum_sum_type]
          have h1 : ∑ t : Fin (m - 1), sylvesterMatrix W' m i (e (Sum.inl t)) * M_in (e (Sum.inl t)) j = 0 := by
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            have hlt : (e (Sum.inl t)).1 < m - 1 := by simp [e]
            simp [M_in, hlt, hj]
          rw [h1, zero_add]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have het : e (Sum.inr t) = ⟨m - 1 + t.1, by omega⟩ := by ext; simp [e]
          rw [het]
          have hge : ¬ (m - 1 + t.1 < m - 1) := by omega
          simp [M_in, hge, hj, k]
        rw [hsum_split]
        have hLk : L ^ k = ∑ t : Fin m,
            Polynomial.C (changeBasisMat cR x m t ⟨k, hk⟩) * Polynomial.X ^ t.1 := by
          apply Polynomial.ext; intro r
          rw [Polynomial.finsetSum_coeff]
          by_cases hr : r < m
          · rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin m)]
            · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
              have h1 := coeff_comp_affine_eq_changeBasisMat cR x (n := m)
                (P := (Polynomial.X : Polynomial (PowerSeries ℂ)) ^ k)
                (fun s hs ↦ by rw [Polynomial.coeff_X_pow, if_neg (by omega)]) ⟨r, hr⟩
              rw [Polynomial.pow_comp, Polynomial.X_comp] at h1
              rw [h1, Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
              · simp [Polynomial.coeff_X_pow]
              · intro s _ hs; simp [Polynomial.coeff_X_pow, show s.1 ≠ k from fun h ↦ hs (Fin.ext h)]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · intro t _ ht; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                show r ≠ t.1 from fun h ↦ ht (Fin.ext h.symm)]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have hL_deg : (L ^ k).natDegree ≤ k := by
              refine le_trans Polynomial.natDegree_pow_le ?_
              have h1 : L.natDegree ≤ 1 := by
                refine le_trans (Polynomial.natDegree_add_le _ _) ?_
                rw [Polynomial.natDegree_C, max_le_iff]
                exact ⟨Nat.zero_le 1, le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le⟩
              exact le_trans (Nat.mul_le_mul_left _ h1) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            symm; refine Finset.sum_eq_zero fun t _ ↦ ?_
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ t.1 by omega]
        rw [hLk, Finset.mul_sum, Finset.sum_mul, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show (Polynomial.C (x ^ (m - 1)) * (Polynomial.C (changeBasisMat cR x m t ⟨k, hk⟩) *
            Polynomial.X ^ t.1)) * Polynomial.derivative W' =
            Polynomial.C (x ^ (m - 1) * changeBasisMat cR x m t ⟨k, hk⟩) *
            (Polynomial.X ^ t.1 * Polynomial.derivative W') by
          rw [map_mul, mul_assoc, mul_assoc]]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        have hge : ¬ (m - 1 + t.1 < m - 1) := by omega
        simp only [sylvesterMatrix, Matrix.of_apply, hge, ↓reduceIte, Nat.add_sub_cancel_left]
        split_ifs
        · exact mul_comm _ _
        · rw [zero_mul, mul_zero]
      rw [hLHS, hRHS, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, hcomp']
      congr 1
      rw [← mul_assoc, mul_comm (L ^ k) (Polynomial.C (x ^ (m - 1)))]
  -- Take determinants of `M_out * sylvesterMatrix W m = sylvesterMatrix W' m * M_in`!
  have hdet_eq := congr_arg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_mul] at hdet_eq
  have hdet_out : M_out.det = x ^ ((2 * m - 1) * (2 * m - 2) / 2) := det_changeBasisMat cR x (2 * m - 1)
  have hdet_in : M_in.det = x ^ ((2 * m - 1) * (2 * m - 2) / 2 + m * (m - 1)) := by
    have htri : M_in.BlockTriangular id := by
      intro i j hij
      simp only [M_in, Matrix.of_apply]
      split_ifs with hi hj hj
      · have hnot : ¬ (i.1 ≤ j.1) := not_le.mpr hij
        simp [changeBasisMat, hnot]
      · rfl
      · rfl
      · have hij' : j.1 < i.1 := hij
        have hnot : ¬ (i.1 - (m - 1) ≤ j.1 - (m - 1)) := by omega
        simp [changeBasisMat, hnot]
    rw [Matrix.det_of_upperTriangular htri]
    have heq : 2 * m - 1 = (m - 1) + m := by omega
    let e : Fin (m - 1) ⊕ Fin m ≃ Fin (2 * m - 1) := finSumFinEquiv.trans (finCongr heq.symm)
    rw [← Fintype.prod_equiv e (fun t ↦ M_in (e t) (e t)) _ (fun _ ↦ rfl), Fintype.prod_sum_type]
    have h1 : ∏ t : Fin (m - 1), M_in (e (Sum.inl t)) (e (Sum.inl t)) =
        x ^ (m * (m - 1) + (m - 1) * (m - 2) / 2) := by
      have hterm : ∀ t : Fin (m - 1), M_in (e (Sum.inl t)) (e (Sum.inl t)) = x ^ (m + t.1) := by
        intro t
        have he1 : (e (Sum.inl t)).1 = t.1 := by simp [e]
        have hlt : (e (Sum.inl t)).1 < m - 1 := by rw [he1]; exact t.2
        simp only [M_in, Matrix.of_apply, hlt, ↓reduceDIte, changeBasisMat, le_refl, ↓reduceIte,
          he1, pow_add]
      simp_rw [hterm]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm (m - 1) m,
        Fin.sum_univ_eq_sum_range (fun k ↦ k) (m - 1), Finset.sum_range_id,
        show m - 1 - 1 = m - 2 by omega]
    have h2 : ∏ t : Fin m, M_in (e (Sum.inr t)) (e (Sum.inr t)) =
        x ^ ((m - 1) * m + m * (m - 1) / 2) := by
      have hterm : ∀ t : Fin m, M_in (e (Sum.inr t)) (e (Sum.inr t)) = x ^ ((m - 1) + t.1) := by
        intro t
        have he2 : (e (Sum.inr t)).1 = m - 1 + t.1 := by simp [e]
        have hge : ¬ ((e (Sum.inr t)).1 < m - 1) := by rw [he2]; omega
        simp only [M_in, Matrix.of_apply, hge, ↓reduceDIte, changeBasisMat, le_refl, ↓reduceIte,
          he2, Nat.add_sub_cancel_left, pow_add]
      simp_rw [hterm]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm m (m - 1),
        Fin.sum_univ_eq_sum_range (fun k ↦ k) m, Finset.sum_range_id]
    rw [h1, h2, ← pow_add]
    congr 1
    -- Exact arithmetic identity:
    -- `m(m-1) + (m-1)(m-2)/2 + (m-1)m + m(m-1)/2 = (2m-1)(2m-2)/2 + m(m-1)`.
    have hdiv1 : (2 * m - 1) * (2 * m - 2) / 2 = (2 * m - 1) * (m - 1) := by
      rw [show 2 * m - 2 = 2 * (m - 1) by omega, ← mul_assoc, mul_comm (2 * m - 1) 2, mul_assoc,
        Nat.mul_div_right _ (by decide : 0 < 2)]
    have hdiv2 : (m - 1) * (m - 2) / 2 + m * (m - 1) / 2 = (m - 1) * (m - 1) := by
      have heven1 : 2 ∣ (m - 1) * (m - 2) := by
        rcases Nat.even_or_odd (m - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨q * (m - 2), by rw [hq]; ring⟩
        · exact ⟨(m - 1) * q, by rw [show m - 2 = 2 * q by omega]; ring⟩
      have heven2 : 2 ∣ m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨q * (m - 1), by rw [hq]; ring⟩
        · exact ⟨m * q, by rw [show m - 1 = 2 * q by omega]; ring⟩
      obtain ⟨a, ha⟩ := heven1
      obtain ⟨b, hb⟩ := heven2
      rw [ha, hb, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]
      have hsum : (m - 1) * (m - 2) + m * (m - 1) = 2 * ((m - 1) * (m - 1)) := by
        rw [mul_comm m (m - 1), ← mul_add, show m - 2 + m = 2 * (m - 1) by omega]; ring
      have h2ab : 2 * (a + b) = 2 * ((m - 1) * (m - 1)) := by linarith
      omega
    rw [hdiv1]
    have hlin : m * (m - 1) + (m - 1) * (m - 2) / 2 + ((m - 1) * m + m * (m - 1) / 2) =
        2 * (m * (m - 1)) + ((m - 1) * (m - 2) / 2 + m * (m - 1) / 2) := by ring
    rw [hlin, hdiv2]
    have hstep : (2 * m - 1) * (m - 1) + m * (m - 1) = (3 * m - 1) * (m - 1) := by
      rw [← add_mul]; congr 1; omega
    have hstep2 : 2 * (m * (m - 1)) + (m - 1) * (m - 1) = (3 * m - 1) * (m - 1) := by
      rw [show 2 * (m * (m - 1)) = (2 * m) * (m - 1) by ring, ← add_mul]; congr 1; omega
    omega
  rw [hdet_out, hdet_in, pow_add] at hdet_eq
  have hcancel : x ^ ((2 * m - 1) * (2 * m - 2) / 2) * discPoly W m =
      x ^ ((2 * m - 1) * (2 * m - 2) / 2) * (x ^ (m * (m - 1)) * discPoly W' m) := by
    unfold discPoly
    rw [hdet_eq]; ring
  exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hcancel

/-! ## 5. Coordinate Swap Automorphism `swapXY` -/

/-- Swap `X 0 ↔ X 1` in `MvPowerSeries (Fin 2) ℂ`. -/
noncomputable def swapXY (f : MvPowerSeries (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun e ↦ coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0)) f

lemma coeff_swapXY (f : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    coeff e (swapXY f) = coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0)) f := rfl

lemma swapXY_swapXY (f : MvPowerSeries (Fin 2) ℂ) : swapXY (swapXY f) = f := by
  ext e
  rw [coeff_swapXY, coeff_swapXY]
  have hidx : Finsupp.single (0 : Fin 2) ((Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single (1 : Fin 2) (e 0) : Fin 2 →₀ ℕ) 1) +
      Finsupp.single (1 : Fin 2) ((Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single (1 : Fin 2) (e 0) : Fin 2 →₀ ℕ) 0) = e := by
    ext i; fin_cases i <;> simp
  rw [hidx]

lemma swapXY_add (f g : MvPowerSeries (Fin 2) ℂ) : swapXY (f + g) = swapXY f + swapXY g := by
  ext e; simp [coeff_swapXY]

lemma swapXY_sub (f g : MvPowerSeries (Fin 2) ℂ) : swapXY (f - g) = swapXY f - swapXY g := by
  ext e; simp [coeff_swapXY]

lemma swapXY_neg (f : MvPowerSeries (Fin 2) ℂ) : swapXY (-f) = -swapXY f := by
  ext e; simp [coeff_swapXY]

lemma swapXY_one : swapXY (1 : MvPowerSeries (Fin 2) ℂ) = 1 := by
  ext e; rw [coeff_swapXY, coeff_one, coeff_one]
  have hiff : Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single 1 (e 0) = 0 ↔ e = 0 := by
    constructor <;> intro h <;> ext i
    · have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
      have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) h
      fin_cases i
      · simpa using h1
      · simpa using h0
    · rw [h]; simp
  by_cases he : e = 0
  · rw [if_pos (hiff.mpr he), if_pos he]
  · rw [if_neg (fun h ↦ he (hiff.mp h)), if_neg he]

lemma swapXY_mul (f g : MvPowerSeries (Fin 2) ℂ) : swapXY (f * g) = swapXY f * swapXY g := by
  ext e
  rw [coeff_swapXY, coeff_mul, coeff_mul]
  let sw : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun m ↦ Finsupp.single 0 (m 1) + Finsupp.single 1 (m 0)
  have hsw_inv : ∀ m, sw (sw m) = m := fun m ↦ by ext i; fin_cases i <;> simp [sw]
  refine Finset.sum_bij (fun x _ ↦ (sw x.1, sw x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    ext i
    have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx
    have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hx
    fin_cases i <;> simp [sw] at h0 h1 ⊢ <;> omega
  · intro x _ y _ hEq
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    exact Prod.ext (by rw [← hsw_inv x.1, ← hsw_inv y.1, h1])
      (by rw [← hsw_inv x.2, ← hsw_inv y.2, h2])
  · intro y hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    refine ⟨(sw y.1, sw y.2), ?_, by simp [hsw_inv]⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hy
    have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hy
    fin_cases i <;> simp [sw] at h0 h1 ⊢ <;> omega
  · intro x _
    dsimp only
    rw [coeff_swapXY, coeff_swapXY]
    change coeff x.1 f * coeff x.2 g = coeff (sw (sw x.1)) f * coeff (sw (sw x.2)) g
    rw [hsw_inv, hsw_inv]

/-- `swapXY` as a ring equivalence on `MvPowerSeries (Fin 2) ℂ`. -/
noncomputable def swapXYRingEquiv : MvPowerSeries (Fin 2) ℂ ≃+* MvPowerSeries (Fin 2) ℂ where
  toFun := swapXY
  invFun := swapXY
  left_inv := swapXY_swapXY
  right_inv := swapXY_swapXY
  map_mul' := swapXY_mul
  map_add' := swapXY_add

lemma constantCoeff_swapXY (f : MvPowerSeries (Fin 2) ℂ) :
    constantCoeff (swapXY f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_swapXY]
  simp [coeff_zero_eq_constantCoeff]

lemma psDeriv0_swapXY (f : MvPowerSeries (Fin 2) ℂ) :
    psDeriv 0 (swapXY f) = swapXY (psDeriv 1 f) := by
  ext e
  rw [coeff_psDeriv, coeff_swapXY, coeff_swapXY, coeff_psDeriv]
  have hidx : Finsupp.single (0 : Fin 2) ((e + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) +
      Finsupp.single (1 : Fin 2) ((e + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) =
      (Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single (1 : Fin 2) (e 0)) + Finsupp.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp
  have hsc : ((e 0 + 1 : ℕ) : ℂ) =
      (((Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single (1 : Fin 2) (e 0) : Fin 2 →₀ ℕ) 1 + 1 : ℕ) : ℂ) := by
    simp
  rw [hidx, hsc]

lemma psDeriv1_swapXY (f : MvPowerSeries (Fin 2) ℂ) :
    psDeriv 1 (swapXY f) = swapXY (psDeriv 0 f) := by
  ext e
  rw [coeff_psDeriv, coeff_swapXY, coeff_swapXY, coeff_psDeriv]
  have hidx : Finsupp.single (0 : Fin 2) ((e + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) +
      Finsupp.single (1 : Fin 2) ((e + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) =
      (Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single (1 : Fin 2) (e 0)) + Finsupp.single (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp
  have hsc : ((e 1 + 1 : ℕ) : ℂ) =
      (((Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single (1 : Fin 2) (e 0) : Fin 2 →₀ ℕ) 0 + 1 : ℕ) : ℂ) := by
    simp
  rw [hidx, hsc]

lemma swapXY_X0 : swapXY (X 0) = (X 1 : MvPowerSeries (Fin 2) ℂ) := by
  ext e; rw [coeff_swapXY, coeff_X_eq, coeff_X_eq]
  have hiff : Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single 1 (e 0) = Finsupp.single 0 1 ↔
      e = Finsupp.single 1 1 := by
    constructor <;> intro h <;> ext i
    · have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
      have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) h
      fin_cases i <;> simp at h0 h1 ⊢ <;> omega
    · rw [h]; simp
  by_cases he : e = Finsupp.single 1 1
  · rw [if_pos (hiff.mpr he), if_pos he]
  · rw [if_neg (fun h ↦ he (hiff.mp h)), if_neg he]

lemma swapXY_X1 : swapXY (X 1) = (X 0 : MvPowerSeries (Fin 2) ℂ) := by
  rw [← swapXY_X0, swapXY_swapXY]

/-- Swapping `x ↔ y` preserves `IsNonDicriticalGerm` (with `(A, B) ↦ (swapXY B, swapXY A)`). -/
theorem isNonDicriticalGerm_swapXY {A B : MvPowerSeries (Fin 2) ℂ}
    (hnd : IsNonDicriticalGerm A B) :
    IsNonDicriticalGerm (swapXY B) (swapXY A) := by
  let sep' : Set (Ideal (MvPowerSeries (Fin 2) ℂ)) :=
    { I | ∃ g : MvPowerSeries (Fin 2) ℂ,
      Irreducible g ∧ constantCoeff g = 0 ∧
      g ∣ (swapXY B * psDeriv 1 g - swapXY A * psDeriv 0 g) ∧
      I = Ideal.span {g} }
  let sep : Set (Ideal (MvPowerSeries (Fin 2) ℂ)) :=
    { I | ∃ g : MvPowerSeries (Fin 2) ℂ,
      Irreducible g ∧ constantCoeff g = 0 ∧
      g ∣ (A * psDeriv 1 g - B * psDeriv 0 g) ∧
      I = Ideal.span {g} }
  let Φ : Ideal (MvPowerSeries (Fin 2) ℂ) → Ideal (MvPowerSeries (Fin 2) ℂ) :=
    Ideal.map swapXYRingEquiv.toRingHom
  have hΦ_inj : Function.Injective Φ := fun I₁ I₂ h ↦ by
    have h1 := congr_arg (Ideal.map swapXYRingEquiv.symm.toRingHom) h
    simpa [Φ, Ideal.map_map] using h1
  have hΦ_maps : ∀ I ∈ sep', Φ I ∈ sep := by
    rintro I ⟨g, hg_irr, hg0, ⟨q, hq⟩, rfl⟩
    refine ⟨swapXY g, ?_, ?_, ?_, ?_⟩
    · have hunit : ∀ u : MvPowerSeries (Fin 2) ℂ, IsUnit (swapXY u) → IsUnit u := fun u hu ↦ by
        have h := hu.map swapXYRingEquiv.toRingHom
        change IsUnit (swapXY (swapXY u)) at h
        rwa [swapXY_swapXY] at h
      refine ⟨fun hu ↦ hg_irr.not_isUnit (hunit g hu), fun a b hab ↦ ?_⟩
      have h1 := congr_arg swapXY hab
      rw [swapXY_swapXY, swapXY_mul] at h1
      rcases hg_irr.isUnit_or_isUnit h1 with hu | hu
      · left; exact hunit a hu
      · right; exact hunit b hu
    · rwa [constantCoeff_swapXY]
    · refine ⟨-swapXY q, ?_⟩
      have h1 := congr_arg swapXY hq
      rw [swapXY_sub, swapXY_mul, swapXY_mul, swapXY_mul, swapXY_swapXY, swapXY_swapXY] at h1
      have hd0 : swapXY (psDeriv 0 g) = psDeriv 1 (swapXY g) := (psDeriv1_swapXY g).symm
      have hd1 : swapXY (psDeriv 1 g) = psDeriv 0 (swapXY g) := (psDeriv0_swapXY g).symm
      rw [hd0, hd1] at h1
      linear_combination -h1
    · simp [Φ, Ideal.map_span, swapXYRingEquiv]
  haveI : Finite sep := Set.finite_coe_iff.mpr hnd
  exact Set.finite_coe_iff.mp (Finite.of_injective (fun I : sep' ↦ (⟨Φ I.1, hΦ_maps I.1 I.2⟩ : sep))
    (fun I₁ I₂ h ↦ Subtype.ext (hΦ_inj (congr_arg Subtype.val h))))

end LogarithmicRigidity
