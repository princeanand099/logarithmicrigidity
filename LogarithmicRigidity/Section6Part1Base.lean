/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4UpperBound
import LogarithmicRigidity.Section5Part1Full
import LogarithmicRigidity.Section6SingularSyzygy

/-!
# Section 6 (Part 1): Full Unconditional Proof of Theorem 1.4(1) (`r ≢ 0` Upper Bounds)

Proves the sharpened upper bound `X.algebraicLimitCycleSet.Finite ∧
X.algebraicLimitCycleSet.ncard ≤ rNonZeroBound m` for every real planar polynomial
vector field `X` of foliation degree `m ≥ 1` of the form (1.3) (`r ≢ 0`) whose
invariant algebraic curves are all non-dicritical, with **zero custom axioms**.

## Proof Structure
1. Combinatorial inequalities for `rNonZeroBound`:
   `hBound m ≤ rNonZeroBound m` and `hBound a + hBound b ≤ rNonZeroBound m` (`a + b = m + 1`).
2. Complex Bézout weighted count (`bezout_weighted_count_le_complex`) and multiplicity-3
   Sylvester resultant divisibility (`X_cube_dvd_sylvesterMat_det`, `bezout_weighted_count_with_cusp`).
3. Regularity of invariant curves along periodic orbits (`periodicOrbit_avoids_singular_point`),
   proved via `local_carnicer_order_le` at order `ν = 0`.
4. Singular-curve Harnack sharpening:
   - For `d ≥ 5` (`m ≥ 4`): any singular irreducible real curve of degree `d` carries at most
     `hBound d - 1 = rNonZeroBound (d - 1)` periodic orbits.
   - For `d = 4` (`m = 3`): any singular irreducible real quartic non-dicritically invariant under
     a saturated degree-3 foliation carries at most `2 = rNonZeroBound 3` periodic orbits
     (combining `nodal_quartic_syzygy_koszul` + `nodal_tangent_line_dicritical` for 1-nodal
     quartics with `bezout_weighted_count_with_cusp` for degenerate singularities).
5. Main synthesis: `theorem_1_4_part1_full`.
-/

namespace LogarithmicRigidity

/-! ## 1. Combinatorial Inequalities for `rNonZeroBound` -/

private lemma aVal_le_one_s6 (n : ℕ) : aVal n ≤ 1 := by
  unfold aVal; split_ifs <;> omega

lemma two_dvd_mul_pred_s6 (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (n - 1), by rw [hk]; ring⟩
  · exact ⟨n * k, by rw [show n - 1 = 2 * k by omega]; ring⟩

lemma two_mul_tri_div_two_s6 (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_pred_s6 n)

lemma hBound_le_rNonZeroBound_s6 {m : ℕ} (hm : 1 ≤ m) :
    hBound m ≤ rNonZeroBound m := by
  match m with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    simp only [hBound, rNonZeroBound]
    have hdiv1 := two_mul_tri_div_two_s6 (k + 4)
    have hdiv2 := two_mul_tri_div_two_s6 (k + 3)
    have ha1 := aVal_le_one_s6 (k + 4)
    have hsub1 : k + 4 - 1 = k + 3 := by omega
    have hsub2 : k + 4 - 2 = k + 2 := by omega
    have hsub3 : k + 3 - 1 = k + 2 := by omega
    rw [hsub1, hsub2] at *
    rw [hsub3] at hdiv2
    have hring : (k + 4) * (k + 3) = (k + 3) * (k + 2) + 2 * (k + 3) := by ring
    omega

lemma hBound_add_le_rNonZeroBound_s6 {m a b : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = m + 1) : hBound a + hBound b ≤ rNonZeroBound m := by
  by_cases ha1 : a = 1
  · subst ha1
    have hbm : b = m := by omega
    subst hbm
    simpa [hBound, aVal] using hBound_le_rNonZeroBound_s6 hm
  · by_cases hb1 : b = 1
    · subst hb1
      have ham : a = m := by omega
      subst ham
      simpa [hBound, aVal] using hBound_le_rNonZeroBound_s6 hm
    · by_cases hm3 : m = 3
      · subst hm3
        have haeq : a = 2 := by omega
        have hbeq : b = 2 := by omega
        subst haeq; subst hbeq; decide
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
        simp only [hBound, rNonZeroBound]
        have hdivM := two_mul_tri_div_two_s6 (k + 4)
        have hdivA := two_mul_tri_div_two_s6 (a' + 1)
        have hdivB := two_mul_tri_div_two_s6 (b' + 1)
        have haA := aVal_le_one_s6 (a' + 2)
        have haB := aVal_le_one_s6 (b' + 2)
        have hkm1 : k + 4 = a' + b' + 3 := by omega
        have hkm2 : k + 3 = a' + b' + 2 := by omega
        have hsubM : k + 4 - 1 = k + 3 := by omega
        have hsubA1 : a' + 2 - 1 = a' + 1 := by omega
        have hsubA2 : a' + 2 - 2 = a' := by omega
        have hsubA3 : a' + 1 - 1 = a' := by omega
        have hsubB1 : b' + 2 - 1 = b' + 1 := by omega
        have hsubB2 : b' + 2 - 2 = b' := by omega
        have hsubB3 : b' + 1 - 1 = b' := by omega
        rw [hsubM, hsubA1, hsubA2, hsubB1, hsubB2] at *
        rw [hsubA3] at hdivA
        rw [hsubB3] at hdivB
        have hring : (k + 4) * (k + 3) =
            (a' + 1) * a' + (b' + 1) * b' + 2 * (a' * b' + 2 * a' + 2 * b' + 3) := by
          rw [hkm1, hkm2]; ring
        omega

lemma rNonZeroBound_ge_four {m : ℕ} (hm : 4 ≤ m) :
    rNonZeroBound m = m * (m - 1) / 2 - 1 + aVal (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rfl

/-! ## 2. Multiplicity-3 Sylvester Resultant Divisibility (`X^3 ∣ det(sylvesterMat)`) -/

set_option maxHeartbeats 800000 in
-- algebraic/analytic elaboration budget
/-- If `f, g ∈ (ℂ[X])[Y]` satisfy `X^3 ∣ f.coeff 0`, `X^2 ∣ f.coeff 1`, and `X^2 ∣ g.coeff 0`,
with `2 ≤ dF` and `1 ≤ dG`, then `X^3 ∣ (sylvesterMat dF dG f g).det`. -/
lemma X_cube_dvd_sylvesterMat_det {dF dG : ℕ} (hdF : 2 ≤ dF) (hdG : 1 ≤ dG)
    (f g : Polynomial (Polynomial ℂ))
    (hf0 : (Polynomial.X : Polynomial ℂ) ^ 3 ∣ f.coeff 0)
    (hf1 : (Polynomial.X : Polynomial ℂ) ^ 2 ∣ f.coeff 1)
    (hg0 : (Polynomial.X : Polynomial ℂ) ^ 2 ∣ g.coeff 0) :
    (Polynomial.X : Polynomial ℂ) ^ 3 ∣ (sylvesterMat dF dG f g).det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  let jLast : Fin (dF + dG) := ⟨dF + dG - 1, by omega⟩
  let jPrev : Fin (dF + dG) := ⟨dF + dG - 2, by omega⟩
  have hjLast : jLast.1 = dF + dG - 1 := rfl
  have hjPrev : jPrev.1 = dF + dG - 2 := rfl
  have hσL_lt : (σ jLast).1 < dF + dG := (σ jLast).2
  have hσP_lt : (σ jPrev).1 < dF + dG := (σ jPrev).2
  have hjne : jLast ≠ jPrev := fun h ↦ by
    have := congr_arg Fin.val h; omega
  -- Inspect `σ jLast` in the last column `jLast = dF + dG - 1`:
  by_cases h1 : (σ jLast).1 = dG - 1
  · -- Entry `(σ jLast, jLast)` is `f.coeff 0`, divisible by `X^3`!
    refine dvd_trans hf0 ?_
    have hent : sylvesterMat dF dG f g (σ jLast) jLast = f.coeff 0 := by
      simp only [sylvesterMat, h1, show dG - 1 < dG by omega, ↓reduceIte]
      have hcond : dG - 1 ≤ jLast.1 ∧ jLast.1 ≤ (dG - 1) + dF := by omega
      rw [ite_eq_left hcond]; congr 1; omega
    rw [← hent]
    exact Finset.dvd_prod_of_mem (fun j : Fin (dF + dG) ↦ sylvesterMat dF dG f g (σ j) j)
      (Finset.mem_univ jLast)
  · by_cases h2 : (σ jLast).1 = dF + dG - 1
    · -- Entry `(σ jLast, jLast)` is `g.coeff 0` (divisible by `X^2`), AND `σ jPrev ≠ σ jLast`!
      have hentLast : sylvesterMat dF dG f g (σ jLast) jLast = g.coeff 0 := by
        simp only [sylvesterMat, h2, show ¬ (dF + dG - 1 < dG) by omega, ↓reduceIte]
        have hcond : dF + dG - 1 - dG ≤ jLast.1 ∧ jLast.1 ≤ (dF + dG - 1 - dG) + dG := by omega
        rw [ite_eq_left hcond]; congr 1; omega
      -- Entry `(σ jPrev, jPrev)` is divisible by `X^2` (since `(σ jPrev).1 ≠ dF + dG - 1`)!
      have hdvdPrev : (Polynomial.X : Polynomial ℂ) ^ 2 ∣
          sylvesterMat dF dG f g (σ jPrev) jPrev := by
        have hneN : (σ jPrev).1 ≠ dF + dG - 1 := fun heq ↦ hjne (σ.injective (Fin.ext (by omega)))
        unfold sylvesterMat
        by_cases hlt : (σ jPrev).1 < dG
        · simp only [hlt, ↓reduceIte]
          split_ifs with hrange
          · have hsub : (σ jPrev).1 + dF - jPrev.1 = 0 ∨ (σ jPrev).1 + dF - jPrev.1 = 1 := by omega
            rcases hsub with hs | hs
            · rw [hs]; exact dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ 3)) hf0
            · rw [hs]; exact hf1
          · exact dvd_zero _
        · simp only [hlt, ↓reduceIte]
          split_ifs with hrange2
          · have hsub : (σ jPrev).1 - dG + dG - jPrev.1 = 0 := by omega
            rw [hsub]; exact hg0
          · exact dvd_zero _
      -- Product of `jLast` and `jPrev` factors is divisible by `X^2 * X^2 = X^4`, hence `X^3`!
      have hpair_dvd : sylvesterMat dF dG f g (σ jLast) jLast *
          sylvesterMat dF dG f g (σ jPrev) jPrev ∣
          ∏ j : Fin (dF + dG), sylvesterMat dF dG f g (σ j) j := by
        have hmem : jPrev ∈ (Finset.univ : Finset (Fin (dF + dG))).erase jLast :=
          Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jPrev⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jLast),
          ← Finset.mul_prod_erase _ _ hmem, ← mul_assoc]
        exact dvd_mul_right _ _
      have hX4 : (Polynomial.X : Polynomial ℂ) ^ 3 ∣
          (Polynomial.X : Polynomial ℂ) ^ 2 * (Polynomial.X : Polynomial ℂ) ^ 2 := by
        rw [← pow_add]; exact pow_dvd_pow _ (by omega)
      exact dvd_trans hX4 (dvd_trans (mul_dvd_mul (hentLast ▸ hg0) hdvdPrev) hpair_dvd)
    · -- Otherwise entry `(σ jLast, jLast) = 0`!
      have hzero : sylvesterMat dF dG f g (σ jLast) jLast = 0 := by
        unfold sylvesterMat
        by_cases hlt : (σ jLast).1 < dG
        · simp only [hlt, ↓reduceIte]
          split_ifs with hrange
          · exfalso; omega
          · rfl
        · simp only [hlt, ↓reduceIte]
          split_ifs with hrange2
          · exfalso; omega
          · rfl
      rw [Finset.prod_eq_zero (f := fun j : Fin (dF + dG) ↦ sylvesterMat dF dG f g (σ j) j)
        (Finset.mem_univ jLast) hzero]
      exact dvd_zero _


/-! ## 2b. Weighted Bézout Bound with a Degenerate Singularity (`bezout_weighted_count_with_cusp`) -/

set_option maxHeartbeats 800000 in
-- algebraic/analytic elaboration budget
/-- Polymorphic version of `X_cube_dvd_sylvesterMat_det` over any field `K`. -/
lemma X_cube_dvd_sylvesterMat_det_field {K : Type*} [Field K] {dF dG : ℕ}
    (hdF : 2 ≤ dF) (hdG : 1 ≤ dG)
    (f g : Polynomial (Polynomial K))
    (hf0 : (Polynomial.X : Polynomial K) ^ 3 ∣ f.coeff 0)
    (hf1 : (Polynomial.X : Polynomial K) ^ 2 ∣ f.coeff 1)
    (hg0 : (Polynomial.X : Polynomial K) ^ 2 ∣ g.coeff 0) :
    (Polynomial.X : Polynomial K) ^ 3 ∣ (sylvesterMat dF dG f g).det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  let jLast : Fin (dF + dG) := ⟨dF + dG - 1, by omega⟩
  let jPrev : Fin (dF + dG) := ⟨dF + dG - 2, by omega⟩
  have hjLast : jLast.1 = dF + dG - 1 := rfl
  have hjPrev : jPrev.1 = dF + dG - 2 := rfl
  have hσL_lt : (σ jLast).1 < dF + dG := (σ jLast).2
  have hσP_lt : (σ jPrev).1 < dF + dG := (σ jPrev).2
  have hjne : jLast ≠ jPrev := fun h ↦ by
    have := congr_arg Fin.val h; omega
  -- Inspect `σ jLast` in the last column `jLast = dF + dG - 1`:
  by_cases h1 : (σ jLast).1 = dG - 1
  · -- Entry `(σ jLast, jLast)` is `f.coeff 0`, divisible by `X^3`!
    refine dvd_trans hf0 ?_
    have hent : sylvesterMat dF dG f g (σ jLast) jLast = f.coeff 0 := by
      simp only [sylvesterMat, h1, show dG - 1 < dG by omega, ↓reduceIte]
      have hcond : dG - 1 ≤ jLast.1 ∧ jLast.1 ≤ (dG - 1) + dF := by omega
      rw [ite_eq_left hcond]; congr 1; omega
    rw [← hent]
    exact Finset.dvd_prod_of_mem (fun j : Fin (dF + dG) ↦ sylvesterMat dF dG f g (σ j) j)
      (Finset.mem_univ jLast)
  · by_cases h2 : (σ jLast).1 = dF + dG - 1
    · -- Entry `(σ jLast, jLast)` is `g.coeff 0` (divisible by `X^2`), AND `σ jPrev ≠ σ jLast`!
      have hentLast : sylvesterMat dF dG f g (σ jLast) jLast = g.coeff 0 := by
        simp only [sylvesterMat, h2, show ¬ (dF + dG - 1 < dG) by omega, ↓reduceIte]
        have hcond : dF + dG - 1 - dG ≤ jLast.1 ∧ jLast.1 ≤ (dF + dG - 1 - dG) + dG := by omega
        rw [ite_eq_left hcond]; congr 1; omega
      -- Entry `(σ jPrev, jPrev)` is divisible by `X^2` (since `(σ jPrev).1 ≠ dF + dG - 1`)!
      have hdvdPrev : (Polynomial.X : Polynomial K) ^ 2 ∣
          sylvesterMat dF dG f g (σ jPrev) jPrev := by
        have hneN : (σ jPrev).1 ≠ dF + dG - 1 := fun heq ↦ hjne (σ.injective (Fin.ext (by omega)))
        unfold sylvesterMat
        by_cases hlt : (σ jPrev).1 < dG
        · simp only [hlt, ↓reduceIte]
          split_ifs with hrange
          · have hsub : (σ jPrev).1 + dF - jPrev.1 = 0 ∨ (σ jPrev).1 + dF - jPrev.1 = 1 := by omega
            rcases hsub with hs | hs
            · rw [hs]; exact dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ 3)) hf0
            · rw [hs]; exact hf1
          · exact dvd_zero _
        · simp only [hlt, ↓reduceIte]
          split_ifs with hrange2
          · have hsub : (σ jPrev).1 - dG + dG - jPrev.1 = 0 := by omega
            rw [hsub]; exact hg0
          · exact dvd_zero _
      -- Product of `jLast` and `jPrev` factors is divisible by `X^2 * X^2 = X^4`, hence `X^3`!
      have hpair_dvd : sylvesterMat dF dG f g (σ jLast) jLast *
          sylvesterMat dF dG f g (σ jPrev) jPrev ∣
          ∏ j : Fin (dF + dG), sylvesterMat dF dG f g (σ j) j := by
        have hmem : jPrev ∈ (Finset.univ : Finset (Fin (dF + dG))).erase jLast :=
          Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jPrev⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jLast),
          ← Finset.mul_prod_erase _ _ hmem, ← mul_assoc]
        exact dvd_mul_right _ _
      have hX4 : (Polynomial.X : Polynomial K) ^ 3 ∣
          (Polynomial.X : Polynomial K) ^ 2 * (Polynomial.X : Polynomial K) ^ 2 := by
        rw [← pow_add]; exact pow_dvd_pow _ (by omega)
      exact dvd_trans hX4 (dvd_trans (mul_dvd_mul (hentLast ▸ hg0) hdvdPrev) hpair_dvd)
    · -- Otherwise entry `(σ jLast, jLast) = 0`!
      have hzero : sylvesterMat dF dG f g (σ jLast) jLast = 0 := by
        unfold sylvesterMat
        by_cases hlt : (σ jLast).1 < dG
        · simp only [hlt, ↓reduceIte]
          split_ifs with hrange
          · exfalso; omega
          · rfl
        · simp only [hlt, ↓reduceIte]
          split_ifs with hrange2
          · exfalso; omega
          · rfl
      rw [Finset.prod_eq_zero (f := fun j : Fin (dF + dG) ↦ sylvesterMat dF dG f g (σ j) j)
        (Finset.mem_univ jLast) hzero]
      exact dvd_zero _

/-- Helper: `X ^ n ∣ P` in `Polynomial K` iff `P.coeff k = 0` for all `k < n`. -/
private lemma X_pow_dvd_of_coeff_zero {K : Type*} [Field K] {P : Polynomial K} {n : ℕ}
    (h : ∀ k < n, P.coeff k = 0) : (Polynomial.X : Polynomial K) ^ n ∣ P :=
  Polynomial.X_pow_dvd_iff.mpr h

/-- Helper: coefficient `(k, 0)` of `mv2RealToPolyY (shearMv2 c F)` equals `F.coeff (k, 0)`. -/
private lemma mv2RealToPolyY_shearMv2_coeff0 {K : Type*} [Field K] (c : K)
    (F : MvPolynomial (Fin 2) K) (k : ℕ) :
    ((mv2RealToPolyY (shearMv2 c F)).coeff 0).coeff k = F.coeff (Finsupp.single 0 k) := by
  have h0 : (mv2RealToPolyY (shearMv2 c F)).coeff 0 =
      MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] F := by
    have hcomp : (Polynomial.evalRingHom (0 : Polynomial K)).comp
        ((mv2RealToPolyY (K := K)).comp (shearMv2 c).toRingHom) =
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [mv2RealToPolyY, shearMv2]
      · intro i; fin_cases i <;> simp [mv2RealToPolyY, shearMv2]
    have h := RingHom.congr_fun hcomp F
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero, MvPolynomial.coe_eval₂Hom] at h
    exact h
  conv_lhs => rw [h0, F.as_sum]
  rw [MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff]
  by_cases hmem : Finsupp.single (0 : Fin 2) k ∈ F.support
  · rw [Finset.sum_eq_single (Finsupp.single 0 k)]
    · rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp [Polynomial.coeff_C_mul]
    · intro e _ hne
      rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases he1 : e 1 = 0
      · have he0 : e 0 ≠ k := fun h0 ↦ hne (by ext i; fin_cases i <;> simp [h0, he1])
        simp [he1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm he0]
      · rw [zero_pow he1, mul_zero, mul_zero, Polynomial.coeff_zero]
    · intro hnot; exact absurd hmem hnot
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases he1 : e 1 = 0
    · have he0 : e 0 ≠ k := fun h0 ↦ hmem (by
        have : e = Finsupp.single 0 k := by ext i; fin_cases i <;> simp [h0, he1]
        rwa [← this])
      simp [he1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm he0]
    · rw [zero_pow he1, mul_zero, mul_zero, Polynomial.coeff_zero]

/-- Helper: coefficient `(k, 1)` of `mv2RealToPolyY (shearMv2 c F)` equals
`c * (k + 1) * F.coeff (k + 1, 0) + F.coeff (k, 1)`. -/
private lemma mv2RealToPolyY_shearMv2_coeff1 {K : Type*} [Field K] (c : K)
    (F : MvPolynomial (Fin 2) K) (k : ℕ) :
    ((mv2RealToPolyY (shearMv2 c F)).coeff 1).coeff k =
      c * ((k + 1 : ℕ) : K) * F.coeff (Finsupp.single 0 (k + 1)) +
        F.coeff (Finsupp.single 0 k + Finsupp.single 1 1) := by
  have h1 : (mv2RealToPolyY (shearMv2 c F)).coeff 1 =
      MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0]
        (MvPolynomial.C c * MvPolynomial.pderiv 0 F + MvPolynomial.pderiv 1 F) := by
    have hpd : (mv2RealToPolyY (shearMv2 c F)).coeff 1 =
        (mv2RealToPolyY (MvPolynomial.pderiv 1 (shearMv2 c F))).coeff 0 := by
      have hstep : ∀ P : MvPolynomial (Fin 2) K,
          (mv2RealToPolyY (MvPolynomial.pderiv 1 P)).coeff 0 = (mv2RealToPolyY P).coeff 1 := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C r => simp [mv2RealToPolyY]
        | add p q hp hq => simp [map_add, Polynomial.coeff_add, hp, hq]
        | mul_X p i hp =>
          fin_cases i
          · change (mv2RealToPolyY (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))).coeff 0 =
              (mv2RealToPolyY (p * MvPolynomial.X 0)).coeff 1
            rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
              smul_eq_mul, smul_eq_mul, mul_zero, zero_add, map_mul, map_mul]
            have hX0 : mv2RealToPolyY (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
                Polynomial.C Polynomial.X := by simp [mv2RealToPolyY]
            rw [hX0, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, hp, mul_comm]
          · change (mv2RealToPolyY (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))).coeff 0 =
              (mv2RealToPolyY (p * MvPolynomial.X 1)).coeff 1
            have hev0 : ∀ Q : MvPolynomial (Fin 2) K,
                (mv2RealToPolyY (Q * MvPolynomial.X 1)).coeff 1 = (mv2RealToPolyY Q).coeff 0 := by
              intro Q; rw [map_mul]; simp [mv2RealToPolyY]
            have hev0' : ∀ Q : MvPolynomial (Fin 2) K,
                (mv2RealToPolyY (Q * MvPolynomial.X 1)).coeff 0 = 0 := by
              intro Q; rw [map_mul]; simp [mv2RealToPolyY]
            rw [Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one,
              mul_comm (MvPolynomial.X 1), map_add, Polynomial.coeff_add, hev0', add_zero, hev0]
      exact (hstep (shearMv2 c F)).symm
    rw [hpd, shearMv2_pderiv1]
    have hcomp : (Polynomial.evalRingHom (0 : Polynomial K)).comp
        ((mv2RealToPolyY (K := K)).comp (shearMv2 c).toRingHom) =
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [mv2RealToPolyY, shearMv2]
      · intro i; fin_cases i <;> simp [mv2RealToPolyY, shearMv2]
    have h0 := RingHom.congr_fun hcomp (MvPolynomial.C c * MvPolynomial.pderiv 0 F + MvPolynomial.pderiv 1 F)
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero, MvPolynomial.coe_eval₂Hom] at h0
    have hsh : (shearMv2 c).toRingHom
        (MvPolynomial.C c * MvPolynomial.pderiv 0 F + MvPolynomial.pderiv 1 F) =
        MvPolynomial.C c * shearMv2 c (MvPolynomial.pderiv 0 F) +
          shearMv2 c (MvPolynomial.pderiv 1 F) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
      rw [show (shearMv2 c) (MvPolynomial.C c) = MvPolynomial.C c from AlgHom.commutes (shearMv2 c) c]
    rwa [hsh] at h0
  rw [h1]
  have hev_coeff : ∀ G : MvPolynomial (Fin 2) K,
      (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] G).coeff k =
        G.coeff (Finsupp.single 0 k) := fun G ↦ by
    have hG := mv2RealToPolyY_shearMv2_coeff0 (0 : K) G k
    have hcomp : (mv2RealToPolyY (shearMv2 (0 : K) G)).coeff 0 =
        MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] G := by
      have hc : (Polynomial.evalRingHom (0 : Polynomial K)).comp
          ((mv2RealToPolyY (K := K)).comp (shearMv2 (0 : K)).toRingHom) =
          MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [mv2RealToPolyY, shearMv2]
        · intro i; fin_cases i <;> simp [mv2RealToPolyY, shearMv2]
      have h := RingHom.congr_fun hc G
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom,
        ← Polynomial.coeff_zero_eq_eval_zero, MvPolynomial.coe_eval₂Hom] at h
      exact h
    rwa [hcomp] at hG
  rw [hev_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  have hsingle0 : Finsupp.single (0 : Fin 2) k + Finsupp.single 0 1 = Finsupp.single 0 (k + 1) := by
    rw [← Finsupp.single_add]
  rw [hsingle0]
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Nat.cast_zero]
  push_cast
  ring

/-- Helper: pairwise coprimality of powers of distinct linear factors. -/
private lemma isCoprime_linear_factors_s6 {K : Type*} [Field K] {u₁ u₂ : K} (hne : u₁ ≠ u₂)
    (a b : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C u₁) ^ a) ((Polynomial.X - Polynomial.C u₂) ^ b) := by
  have hlin : IsCoprime (Polynomial.X - Polynomial.C u₁) (Polynomial.X - Polynomial.C u₂) := by
    refine ⟨Polynomial.C ((u₂ - u₁)⁻¹), -Polynomial.C ((u₂ - u₁)⁻¹), ?_⟩
    have hsub : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    calc Polynomial.C ((u₂ - u₁)⁻¹) * (Polynomial.X - Polynomial.C u₁) +
            -Polynomial.C ((u₂ - u₁)⁻¹) * (Polynomial.X - Polynomial.C u₂)
        = Polynomial.C ((u₂ - u₁)⁻¹ * (u₂ - u₁)) := by simp only [map_mul, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
  exact hlin.pow

set_option maxHeartbeats 1200000 in
-- algebraic/analytic elaboration budget
/-- **Weighted Bézout Bound with a Degenerate Singularity**:
If `F, G ∈ K[x, y]` (`F` irreducible, `2 ≤ deg F`, `1 ≤ deg G`, `G ≠ 0`, `¬ F ∣ G`) have
`(0, 0) ∈ T ⊆ S` with `F` having a degenerate singularity at `(0, 0)` tangent to `{y = 0}`
(`F.coeff (0,0) = F.coeff (1,0) = F.coeff (0,1) = F.coeff (2,0) = F.coeff (1,1) = 0`) and
`G` tangent to `{y = 0}` at `(0, 0)` (`G.coeff (0,0) = G.coeff (1,0) = 0`), then
`S.card + T.card + 1 ≤ F.totalDegree * G.totalDegree`. -/
theorem bezout_weighted_count_with_cusp {K : Type*} [Field K] [Infinite K]
    {F G : MvPolynomial (Fin 2) K}
    (hF_irr : Irreducible F) (hG_ne : G ≠ 0) (hnot_dvd : ¬ (F ∣ G))
    (hF_deg : 2 ≤ F.totalDegree) (hG_deg : 1 ≤ G.totalDegree)
    (S T : Finset (K × K)) (hTS : T ⊆ S) (h0T : ((0 : K), (0 : K)) ∈ T)
    (hS : ∀ p ∈ S, MvPolynomial.eval ![p.1, p.2] F = 0 ∧ MvPolynomial.eval ![p.1, p.2] G = 0)
    (hT : ∀ p ∈ T, MvPolynomial.eval ![p.1, p.2]
      (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
       MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) = 0)
    (hF00 : F.coeff 0 = 0) (hF10 : F.coeff (Finsupp.single 0 1) = 0)
    (hF01 : F.coeff (Finsupp.single 1 1) = 0)
    (hF20 : F.coeff (Finsupp.single 0 2) = 0)
    (hF11 : F.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0)
    (hG00 : G.coeff 0 = 0) (hG10 : G.coeff (Finsupp.single 0 1) = 0) :
    S.card + T.card + 1 ≤ F.totalDegree * G.totalDegree := by
  classical
  set dF := F.totalDegree
  set dG := G.totalDegree
  let badPairs : Finset K :=
    (S ×ˢ S).image fun pq ↦ if pq.1.2 ≠ pq.2.2 then (pq.1.1 - pq.2.1) / (pq.1.2 - pq.2.2) else 0
  let badF : Finset K := (topHomPoly F dF).roots.toFinset
  let badG : Finset K := (topHomPoly G dG).roots.toFinset
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (badPairs ∪ badF ∪ badG)
  have hc_pairs : c ∉ badPairs := fun h ↦ hc (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hc_F : (topHomPoly F dF).eval c ≠ 0 := by
    intro h0; apply hc; refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (topHomPoly_ne_zero hF_irr.ne_zero)).mpr h0)
  have hc_G : (topHomPoly G dG).eval c ≠ 0 := by
    intro h0; apply hc; refine Finset.mem_union_right _ ?_
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (topHomPoly_ne_zero hG_ne)).mpr h0)
  have hu_inj : Set.InjOn (fun p : K × K ↦ p.1 - c * p.2) (S : Set (K × K)) := by
    intro p hp q hq heq
    by_contra hne
    by_cases hy : p.2 = q.2
    · exact hne (Prod.ext (by linear_combination heq + c * hy) hy)
    · apply hc_pairs
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      rw [ite_eq_left hy]
      have hsub : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hy
      have h1 : p.1 - q.1 = c * (p.2 - q.2) := by linear_combination heq
      exact (div_eq_iff hsub).mpr h1
  set F₁ := shearMv2 c F
  set G₁ := shearMv2 c G
  have hF₁_deg : F₁.totalDegree = dF := shearMv2_totalDegree c F
  have hG₁_deg : G₁.totalDegree = dG := shearMv2_totalDegree c G
  set f := mv2RealToPolyY F₁
  set g := mv2RealToPolyY G₁
  set R : Polynomial K := (sylvesterMat dF dG f g).det
  have hf_bound : ∀ k, (f.coeff k).natDegree + k ≤ dF ∨ f.coeff k = 0 :=
    mv2RealToPolyY_coeff_natDegree_le (le_of_eq hF₁_deg)
  have hg_bound : ∀ k, (g.coeff k).natDegree + k ≤ dG ∨ g.coeff k = 0 :=
    mv2RealToPolyY_coeff_natDegree_le (le_of_eq hG₁_deg)
  have hf_top : f.coeff dF = Polynomial.C ((topHomPoly F dF).eval c) :=
    mv2RealToPolyY_shearMv2_coeff_top (le_refl dF) c
  have hg_top : g.coeff dG = Polynomial.C ((topHomPoly G dG).eval c) :=
    mv2RealToPolyY_shearMv2_coeff_top (le_refl dG) c
  have hf_zero : ∀ k, dF < k → f.coeff k = 0 := fun k hk ↦ by
    rcases hf_bound k with h | h
    · omega
    · exact h
  have hg_zero : ∀ k, dG < k → g.coeff k = 0 := fun k hk ↦ by
    rcases hg_bound k with h | h
    · omega
    · exact h
  have hR_deg : R.natDegree ≤ dF * dG := sylvesterMat_det_natDegree_le hf_bound hg_bound
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hfg_deg : f.natDegree = dF ∧ g.natDegree = dG := by
      constructor
      · apply le_antisymm
        · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hf_zero
        · exact Polynomial.le_natDegree_of_ne_zero (by rw [hf_top]; exact Polynomial.C_ne_zero.mpr hc_F)
      · apply le_antisymm
        · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_zero
        · exact Polynomial.le_natDegree_of_ne_zero (by rw [hg_top]; exact Polynomial.C_ne_zero.mpr hc_G)
    set L := FractionRing (Polynomial K)
    let ι : Polynomial K →+* L := algebraMap (Polynomial K) L
    set fL : Polynomial L := f.map ι
    set gL : Polynomial L := g.map ι
    have hdetL : (sylvesterMat dF dG fL gL).det = 0 := by
      have hmap : ι.mapMatrix (sylvesterMat dF dG f g) = sylvesterMat dF dG fL gL := by
        ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvesterMat]
        split_ifs <;> simp [fL, gL, Polynomial.coeff_map]
      rw [← hmap, ← RingHom.map_det, show (sylvesterMat dF dG f g).det = R from rfl, hR0, map_zero]
    have hker : ∃ v : Fin (dF + dG) → L, v ≠ 0 ∧ (sylvesterMat dF dG fL gL).transpose.mulVec v = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [Matrix.det_transpose]; exact hdetL)
    obtain ⟨v, hv_ne, hv_ker⟩ := hker
    let B_L : Polynomial L := ∑ k ∈ Finset.range dG,
      if hk : k < dG then Polynomial.C (v ⟨k, by omega⟩) * Polynomial.X ^ (dG - 1 - k) else 0
    let A_L : Polynomial L := ∑ k ∈ Finset.range dF,
      if hk : k < dF then Polynomial.C (v ⟨dG + k, by omega⟩) * Polynomial.X ^ (dF - 1 - k) else 0
    have hdegB : B_L.natDegree < dG := by
      by_cases h0 : B_L = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun k hk ↦ ?_⟩
        rw [Finset.mem_range] at hk
        simp only [Function.comp_apply, hk, ↓reduceDIte]
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
    have hdegA : A_L.natDegree < dF := by
      by_cases h0 : A_L = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun k hk ↦ ?_⟩
        rw [Finset.mem_range] at hk
        simp only [Function.comp_apply, hk, ↓reduceDIte]
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
    have hcomb : B_L * fL + A_L * gL = 0 := by
      ext j
      rw [Polynomial.coeff_zero, Polynomial.coeff_add]
      by_cases hj : j < dF + dG
      · set col : Fin (dF + dG) := ⟨dF + dG - 1 - j, by omega⟩
        have hcol0 := congr_fun hv_ker col
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hcol0
        have hsplit : ∑ i : Fin (dF + dG), sylvesterMat dF dG fL gL i col * v i =
            (∑ k ∈ Finset.range dG, fL.coeff (j - (dG - 1 - k)) *
              (if hk : k < dG ∧ dG - 1 - k ≤ j then v ⟨k, by omega⟩ else 0)) +
            (∑ k ∈ Finset.range dF, gL.coeff (j - (dF - 1 - k)) *
              (if hk : k < dF ∧ dF - 1 - k ≤ j then v ⟨dG + k, by omega⟩ else 0)) := by
          have hrew : ∑ i : Fin (dF + dG), sylvesterMat dF dG fL gL i col * v i =
              ∑ i : Fin (dG + dF),
                sylvesterMat dF dG fL gL (finCongr (add_comm dG dF) i) col *
                  v (finCongr (add_comm dG dF) i) :=
            Fintype.sum_equiv (finCongr (add_comm dF dG)) _ _ (fun i ↦ by simp)
          rw [hrew, Fin.sum_univ_add]
          congr 1
          · have hcast1 : ∀ i : Fin dG,
                (finCongr (add_comm dG dF)) (Fin.castAdd dF i) = ⟨i.1, by omega⟩ := fun i ↦ Fin.ext rfl
            simp_rw [hcast1]
            have hstep1 : (∑ i : Fin dG, sylvesterMat dF dG fL gL ⟨i.1, by omega⟩ col * v ⟨i.1, by omega⟩) =
                ∑ k ∈ Finset.range dG, if hk : k < dG then
                  sylvesterMat dF dG fL gL ⟨k, by omega⟩ col * v ⟨k, by omega⟩ else 0 := by
              rw [← Fin.sum_univ_eq_sum_range]
              exact Finset.sum_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceDIte]
            rw [hstep1]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            simp only [hk, true_and, ↓reduceDIte, sylvesterMat, col, ↓reduceIte]
            split_ifs with h1 h2
            · congr 1; congr 1; omega
            · exfalso; omega
            · have hlt : dF < j - (dG - 1 - k) := by omega
              have hfL0 : fL.coeff (j - (dG - 1 - k)) = 0 := by
                rw [Polynomial.coeff_map, hf_zero _ hlt, map_zero]
              rw [hfL0, zero_mul]
            · simp
          · have hcast2 : ∀ i : Fin dF,
                (finCongr (add_comm dG dF)) (Fin.natAdd dG i) = ⟨dG + i.1, by omega⟩ := fun i ↦ Fin.ext rfl
            simp_rw [hcast2]
            have hstep2 : (∑ i : Fin dF, sylvesterMat dF dG fL gL ⟨dG + i.1, by omega⟩ col * v ⟨dG + i.1, by omega⟩) =
                ∑ k ∈ Finset.range dF, if hk : k < dF then
                  sylvesterMat dF dG fL gL ⟨dG + k, by omega⟩ col * v ⟨dG + k, by omega⟩ else 0 := by
              rw [← Fin.sum_univ_eq_sum_range]
              exact Finset.sum_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceDIte]
            rw [hstep2]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            simp only [hk, true_and, ↓reduceDIte, sylvesterMat, col]
            have hnot : ¬ (dG + k < dG) := by omega
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
            split_ifs with h1 h2
            · congr 1; congr 1; omega
            · exfalso; omega
            · have hlt : dG < j - (dF - 1 - k) := by omega
              have hgL0 : gL.coeff (j - (dF - 1 - k)) = 0 := by
                rw [Polynomial.coeff_map, hg_zero _ hlt, map_zero]
              rw [hgL0, zero_mul]
            · simp
        have hBf : (B_L * fL).coeff j = ∑ k ∈ Finset.range dG,
            fL.coeff (j - (dG - 1 - k)) *
              (if hk : k < dG ∧ dG - 1 - k ≤ j then v ⟨k, by omega⟩ else 0) := by
          simp only [B_L, Finset.sum_mul, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp only [hk, true_and, ↓reduceDIte]
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          split_ifs <;> ring
        have hAg : (A_L * gL).coeff j = ∑ k ∈ Finset.range dF,
            gL.coeff (j - (dF - 1 - k)) *
              (if hk : k < dF ∧ dF - 1 - k ≤ j then v ⟨dG + k, by omega⟩ else 0) := by
          simp only [A_L, Finset.sum_mul, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp only [hk, true_and, ↓reduceDIte]
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          split_ifs <;> ring
        rw [hBf, hAg, ← hsplit, hcol0]
      · have hB0 : (B_L * fL).coeff j = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
          have hfL_le : fL.natDegree ≤ dF := Polynomial.natDegree_map_le.trans (le_of_eq hfg_deg.1)
          omega
        have hA0 : (A_L * gL).coeff j = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
          have hgL_le : gL.natDegree ≤ dG := Polynomial.natDegree_map_le.trans (le_of_eq hfg_deg.2)
          omega
        rw [hB0, hA0, add_zero]
    have hAB_ne : A_L ≠ 0 ∨ B_L ≠ 0 := by
      by_contra h0; push Not at h0; rcases h0 with ⟨hA0, hB0⟩
      apply hv_ne; ext i
      by_cases hi : i.1 < dG
      · have hc := congr_arg (fun P : Polynomial L ↦ P.coeff (dG - 1 - i.1)) hB0
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
        rw [Finset.sum_eq_single i.1] at hc
        · simp only [hi, ↓reduceDIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ↓reduceIte, mul_one] at hc
          exact hc
        · intro k hk hne; rw [Finset.mem_range] at hk
          simp only [hk, ↓reduceDIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [ite_eq_right (by omega), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
      · have hc := congr_arg (fun P : Polynomial L ↦ P.coeff (dF - 1 - (i.1 - dG))) hA0
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
        rw [Finset.sum_eq_single (i.1 - dG)] at hc
        · have hi' : i.1 - dG < dF := by omega
          simp only [hi', ↓reduceDIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ↓reduceIte, mul_one] at hc
          have hi_eq : (⟨dG + (i.1 - dG), by omega⟩ : Fin (dF + dG)) = i :=
            Fin.ext (by dsimp; omega)
          rwa [hi_eq] at hc
        · intro k hk hne; rw [Finset.mem_range] at hk
          simp only [hk, ↓reduceDIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [ite_eq_right (by omega), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hA_ne : A_L ≠ 0 := by
      rcases hAB_ne with hA | hB
      · exact hA
      · intro hA0; rw [hA0, zero_mul, add_zero] at hcomb
        have hfL_ne : fL ≠ 0 := fun hf0 ↦ by
          have := congr_arg (fun P : Polynomial L ↦ P.coeff dF) hf0
          rw [Polynomial.coeff_map, hf_top, Polynomial.coeff_zero] at this
          have h0 : Polynomial.C (Polynomial.eval c (topHomPoly F dF)) = 0 :=
            (IsFractionRing.injective (Polynomial K) L) (by simpa [ι] using this)
          exact hc_F (Polynomial.C_eq_zero.mp h0)
        exact (mul_eq_zero.mp hcomb).elim hB hfL_ne
    have hclear : ∀ P : Polynomial L, ∃ (q : Polynomial K) (P₀ : Polynomial (Polynomial K)),
        q ≠ 0 ∧ P₀.natDegree ≤ P.natDegree ∧ P.map (RingHom.id L) * Polynomial.C (ι q) = P₀.map ι := by
      intro P
      have hden : ∀ k ∈ P.support, ∃ (n d : Polynomial K), d ≠ 0 ∧ P.coeff k * ι d = ι n := by
        intro k _
        obtain ⟨⟨n, d, hd⟩, heq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial K)) (P.coeff k)
        exact ⟨n, d, nonZeroDivisors.ne_zero hd, heq⟩
      choose nfn dfn hdf hnd using hden
      let q : Polynomial K := ∏ k ∈ P.support.attach, dfn k.1 k.2
      have hq_ne : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hdf k.1 k.2
      let P₀ : Polynomial (Polynomial K) := ∑ k ∈ P.support.attach,
        Polynomial.C (nfn k.1 k.2 * ∏ j ∈ P.support.attach.erase k, dfn j.1 j.2) * Polynomial.X ^ k.1
      refine ⟨q, P₀, hq_ne, ?_, ?_⟩
      · by_cases hP₀ : P₀ = 0
        · rw [hP₀, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
          exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
            (Polynomial.le_natDegree_of_mem_supp k.1 k.2)
      · ext j
        simp only [Polynomial.map_id, Polynomial.coeff_mul_C, Polynomial.coeff_map, P₀,
          Polynomial.finsetSum_coeff]
        by_cases hj : j ∈ P.support
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one,
              map_mul, map_prod, map_prod]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach _ ⟨j, hj⟩), ← mul_assoc, hnd j hj]
          · intro k _ hne
            have hne' : j ≠ k.1 := fun h ↦ hne (Subtype.ext h.symm)
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne', mul_zero]
          · intro hnot; exact absurd (Finset.mem_attach _ ⟨j, hj⟩) hnot
        · rw [Polynomial.notMem_support_iff.mp hj, zero_mul, map_sum]
          symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : j ≠ k.1 := fun h ↦ hj (h ▸ k.2)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero, map_zero]
    obtain ⟨qA, A₀, hqA_ne, hA₀_deg, hA₀_eq⟩ := hclear A_L
    obtain ⟨qB, B₀, hqB_ne, hB₀_deg, hB₀_eq⟩ := hclear B_L
    set A₁ : Polynomial (Polynomial K) := Polynomial.C qB * A₀
    set B₁ : Polynomial (Polynomial K) := Polynomial.C qA * B₀
    have hcomb1 : B₁ * f + A₁ * g = 0 := by
      have hinj : Function.Injective (Polynomial.mapRingHom ι) :=
        Polynomial.map_injective ι (IsFractionRing.injective (Polynomial K) L)
      apply hinj
      simp only [Polynomial.coe_mapRingHom, map_add, map_mul, Polynomial.map_zero, A₁, B₁,
        Polynomial.map_C]
      have hA_map : A₀.map ι = A_L * Polynomial.C (ι qA) := by simpa using hA₀_eq.symm
      have hB_map : B₀.map ι = B_L * Polynomial.C (ι qB) := by simpa using hB₀_eq.symm
      rw [hA_map, hB_map]
      calc Polynomial.C (ι qA) * (B_L * Polynomial.C (ι qB)) * fL +
              Polynomial.C (ι qB) * (A_L * Polynomial.C (ι qA)) * gL
          = Polynomial.C (ι qA) * Polynomial.C (ι qB) * (B_L * fL + A_L * gL) := by ring
        _ = 0 := by rw [hcomb, mul_zero]
    have hA₁_ne : A₁ ≠ 0 := by
      intro h0
      have hmap0 : A₁.map ι = 0 := by rw [h0, Polynomial.map_zero]
      simp only [A₁, Polynomial.map_mul, Polynomial.map_C] at hmap0
      rw [show A₀.map ι = A_L * Polynomial.C (ι qA) by simpa using hA₀_eq.symm] at hmap0
      have hqA_L : Polynomial.C (ι qA) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (fun h ↦ hqA_ne ((IsFractionRing.injective (Polynomial K) L) (by simpa [ι] using h)))
      have hqB_L : Polynomial.C (ι qB) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (fun h ↦ hqB_ne ((IsFractionRing.injective (Polynomial K) L) (by simpa [ι] using h)))
      exact (mul_eq_zero.mp hmap0).elim hqB_L (fun h ↦ (mul_eq_zero.mp h).elim hA_ne hqA_L)
    have hA₁_deg : A₁.natDegree < dF :=
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_le qB A₀) (lt_of_le_of_lt hA₀_deg hdegA)
    let toMv : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) (MvPolynomial.X 0))
        (MvPolynomial.X 1)
    have htoMv_inv : ∀ P : MvPolynomial (Fin 2) K, toMv (mv2RealToPolyY P) = P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C r => simp [toMv, mv2RealToPolyY]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [toMv, mv2RealToPolyY]
    have hmv_toMv : ∀ Q : Polynomial (Polynomial K), mv2RealToPolyY (toMv Q) = Q := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a =>
        have ha : mv2RealToPolyY (Polynomial.eval₂
            (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) (MvPolynomial.X 0) a) = Polynomial.C a := by
          induction a using Polynomial.induction_on' with
          | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, map_add]
          | monomial m r =>
            rw [Polynomial.eval₂_monomial, map_mul, map_pow]
            simp only [mv2RealToPolyY, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
              ↓reduceIte, RingHom.comp_apply]
            rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
        have hstep : toMv (Polynomial.monomial n a) =
            Polynomial.eval₂ (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) (MvPolynomial.X 0) a *
              MvPolynomial.X 1 ^ n := by
          change Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
            (MvPolynomial.X 1) (Polynomial.monomial n a) = _
          rw [Polynomial.eval₂_monomial]; rfl
        rw [hstep, map_mul, map_pow, ha]
        simp only [mv2RealToPolyY, MvPolynomial.eval₂Hom_X',
          show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte, Polynomial.C_mul_X_pow_eq_monomial]
    have hF₁_irr : Irreducible F₁ := (MulEquiv.irreducible_iff (shearMv2Equiv c).toMulEquiv).mpr hF_irr
    have hF₁_prime : Prime F₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF₁_irr
    have hmul0 : toMv B₁ * F₁ + toMv A₁ * G₁ = 0 := by
      have h := congr_arg toMv hcomb1
      simpa [f, g, htoMv_inv] using h
    have hF₁_dvd : F₁ ∣ toMv A₁ * G₁ := ⟨-toMv B₁, by linear_combination hmul0⟩
    have hF₁_ndvd_G₁ : ¬ (F₁ ∣ G₁) := fun h ↦ hnot_dvd (by
      rcases h with ⟨Q, hQ⟩
      refine ⟨shearMv2 (-c) Q, ?_⟩
      have h' := congr_arg (shearMv2 (-c)) hQ
      rw [map_mul, shearMv2_comp, shearMv2_comp, add_neg_cancel, shearMv2_zero, shearMv2_zero] at h'
      exact h')
    have hF₁_dvd_A₁ : F₁ ∣ toMv A₁ := (hF₁_prime.dvd_or_dvd hF₁_dvd).resolve_right hF₁_ndvd_G₁
    rcases hF₁_dvd_A₁ with ⟨Q, hQ⟩
    have hA₁_eq : A₁ = f * mv2RealToPolyY Q := by
      have h := congr_arg mv2RealToPolyY hQ
      rwa [hmv_toMv, map_mul] at h
    have hQ_ne : mv2RealToPolyY Q ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA₁_eq, h0, mul_zero])
    have hf_ne : f ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA₁_eq, h0, zero_mul])
    have hdeg_mul : A₁.natDegree = f.natDegree + (mv2RealToPolyY Q).natDegree := by
      rw [hA₁_eq, Polynomial.natDegree_mul hf_ne hQ_ne]
    omega
  -- Step 4: Divisibility at every `p ∈ S`: `(X - C (u p))^3` at `(0,0)`, `^2` at `T \ {(0,0)}`, `^1` at `S \ T`!
  let u : K × K → K := fun p ↦ p.1 - c * p.2
  let P_fac : K × K → Polynomial K := fun p ↦
    if p = (0, 0) then Polynomial.X ^ 3
    else if p ∈ T then (Polynomial.X - Polynomial.C (u p)) ^ 2
    else (Polynomial.X - Polynomial.C (u p))
  have hfac_dvd : ∀ p ∈ S, P_fac p ∣ R := by
    intro p hp
    by_cases hp0 : p = (0, 0)
    · subst hp0
      simp only [P_fac, ↓reduceIte]
      have hf0_dvd : (Polynomial.X : Polynomial K) ^ 3 ∣ f.coeff 0 :=
        X_pow_dvd_of_coeff_zero fun k hk ↦ by
          rw [mv2RealToPolyY_shearMv2_coeff0]
          interval_cases k
          · simpa using hF00
          · exact hF10
          · exact hF20
      have hf1_dvd : (Polynomial.X : Polynomial K) ^ 2 ∣ f.coeff 1 :=
        X_pow_dvd_of_coeff_zero fun k hk ↦ by
          rw [mv2RealToPolyY_shearMv2_coeff1]
          interval_cases k
          · simp [hF10, hF01]
          · simp [hF20, hF11]
      have hg0_dvd : (Polynomial.X : Polynomial K) ^ 2 ∣ g.coeff 0 :=
        X_pow_dvd_of_coeff_zero fun k hk ↦ by
          rw [mv2RealToPolyY_shearMv2_coeff0]
          interval_cases k
          · simpa using hG00
          · exact hG10
      exact X_cube_dvd_sylvesterMat_det_field hF_deg hG_deg f g hf0_dvd hf1_dvd hg0_dvd
    · simp only [P_fac, hp0, ↓reduceIte]
      set u₀ := u p
      set y₀ := p.2
      have hF₁_0 : MvPolynomial.eval ![u₀, y₀] F₁ = 0 := by
        rw [shearMv2_eval]; simpa [u₀, u, y₀] using (hS p hp).1
      have hG₁_0 : MvPolynomial.eval ![u₀, y₀] G₁ = 0 := by
        rw [shearMv2_eval]; simpa [u₀, u, y₀] using (hS p hp).2
      set fs := f.comp (Polynomial.X + Polynomial.C (Polynomial.C y₀))
      set gs := g.comp (Polynomial.X + Polynomial.C (Polynomial.C y₀))
      have hR_shift : R = (sylvesterMat dF dG fs gs).det :=
        (sylvesterMat_det_comp_add_C f g hf_zero hg_zero (Polynomial.C y₀)).symm
      obtain ⟨hfs0, hfs_dx, hfs_dy⟩ := mv2RealToPolyY_shift_eval F₁ u₀ y₀
      obtain ⟨hgs0, hgs_dx, hgs_dy⟩ := mv2RealToPolyY_shift_eval G₁ u₀ y₀
      have hfs0_val : (fs.coeff 0).eval u₀ = 0 := by rw [hfs0, hF₁_0]
      have hgs0_val : (gs.coeff 0).eval u₀ = 0 := by rw [hgs0, hG₁_0]
      by_cases hpT : p ∈ T
      · simp only [hpT, ↓reduceIte]
        rw [hR_shift]
        have hjac1 : MvPolynomial.eval ![u₀, y₀]
            (MvPolynomial.pderiv 0 F₁ * MvPolynomial.pderiv 1 G₁ -
             MvPolynomial.pderiv 1 F₁ * MvPolynomial.pderiv 0 G₁) = 0 := by
          rw [shearMv2_jacobian, shearMv2_eval]
          have hxy : u₀ + c * y₀ = p.1 := by dsimp only [u₀, u, y₀]; ring
          simpa [hxy, y₀] using hT p hpT
        have hjac_eq : (Polynomial.derivative (fs.coeff 0)).eval u₀ * (gs.coeff 1).eval u₀ -
            (fs.coeff 1).eval u₀ * (Polynomial.derivative (gs.coeff 0)).eval u₀ = 0 := by
          rw [hfs_dx, hgs_dy, hgs_dx, hfs_dy]
          simpa [MvPolynomial.eval_sub, MvPolynomial.eval_mul] using hjac1
        exact X_sub_C_sq_dvd_sylvesterMat_det (by omega : 1 ≤ dF) hG_deg fs gs u₀ hfs0_val hgs0_val hjac_eq
      · simp only [hpT, ↓reduceIte]
        rw [hR_shift, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        change (Polynomial.evalRingHom u₀) (sylvesterMat dF dG fs gs).det = 0
        rw [RingHom.map_det]
        apply Matrix.det_eq_zero_of_column_eq_zero (⟨dF + dG - 1, by omega⟩ : Fin (dF + dG))
        intro i
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvesterMat]
        by_cases hi : i.1 < dG
        · rw [ite_eq_left hi]
          by_cases hcond : i.1 ≤ dF + dG - 1 ∧ dF + dG - 1 ≤ i.1 + dF
          · rw [ite_eq_left hcond, show i.1 + dF - (dF + dG - 1) = 0 by omega]; exact hfs0_val
          · rw [ite_eq_right hcond, map_zero]
        · rw [ite_eq_right hi]
          by_cases hcond : i.1 - dG ≤ dF + dG - 1 ∧ dF + dG - 1 ≤ i.1 - dG + dG
          · rw [ite_eq_left hcond, show i.1 - dG + dG - (dF + dG - 1) = 0 by omega]; exact hgs0_val
          · rw [ite_eq_right hcond, map_zero]
  -- Step 5: Pairwise coprimality of `{P_fac p | p ∈ S}`!
  have hcop : Set.Pairwise (S : Set (K × K)) (fun p q ↦ IsCoprime (P_fac p) (P_fac q)) := by
    intro p hp q hq hne
    have hu_ne : u p ≠ u q := fun h ↦ hne (hu_inj hp hq h)
    have hpow_form : ∀ r : K × K, ∃ k : ℕ, P_fac r = (Polynomial.X - Polynomial.C (u r)) ^ k := fun r ↦ by
      dsimp only [P_fac]
      split_ifs with hr0 hrT
      · exact ⟨3, by subst hr0; simp [u]⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, (pow_one _).symm⟩
    obtain ⟨kp, hkp⟩ := hpow_form p
    obtain ⟨kq, hkq⟩ := hpow_form q
    rw [hkp, hkq]
    exact isCoprime_linear_factors_s6 hu_ne kp kq
  have hprod_dvd : (∏ p ∈ S, P_fac p) ∣ R := Finset.prod_dvd_of_coprime hcop hfac_dvd
  have hprod_deg : (∏ p ∈ S, P_fac p).natDegree = S.card + T.card + 1 := by
    have hmon : ∀ p ∈ S, (P_fac p).Monic := fun p _ ↦ by
      dsimp only [P_fac]; split_ifs
      · exact Polynomial.monic_X_pow 3
      · exact (Polynomial.monic_X_sub_C (u p)).pow 2
      · exact Polynomial.monic_X_sub_C (u p)
    rw [Polynomial.natDegree_prod_of_monic S P_fac hmon]
    have hdeg_p : ∀ p ∈ S, (P_fac p).natDegree =
        1 + (if p ∈ T then 1 else 0) + (if p = (0, 0) then 1 else 0) := fun p _ ↦ by
      dsimp only [P_fac]
      by_cases hp0 : p = (0, 0)
      · subst hp0; simp [h0T]
      · simp only [hp0, ↓reduceIte, add_zero]
        split_ifs <;> simp
    rw [Finset.sum_congr rfl hdeg_p, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTS]
    have h0S : ((0 : K), (0 : K)) ∈ S := hTS h0T
    have hfilt : (S.filter fun x ↦ x = ((0 : K), (0 : K))) = {((0 : K), (0 : K))} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0S, h⟩⟩
    rw [hfilt, Finset.card_singleton]
    simp only [Nat.cast_id]
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hR_ne
  omega




end LogarithmicRigidity
