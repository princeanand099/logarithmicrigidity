/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import ChallengeDefs
import LogarithmicRigidity.JacobianSyzygies

/-!
# Projective Bézout Existence, Conic Smoothness, and Smooth Jacobian Regular Sequences

Ground-up, unconditional Mathlib-only proofs on top of Mathlib `v4.35.0`:
- `exists_common_projective_root`: any two nonzero homogeneous polynomials `A, B ∈ ℂ[X, Y, Z]`
  of positive degrees share a nonzero projective root `p ∈ ℂ³ \ {0}` (via the weighted
  homogeneity of the Sylvester resultant determinant).
- `irreducible_conic_isSmooth`: every irreducible homogeneous quadratic `F ∈ ℂ[X, Y, Z]`
  defines a smooth projective curve (`IsSmoothProjectiveCurve F`).
- `isSmoothProjectiveCurve_isRegularSeq3`: for any smooth projective curve `F ∈ ℂ[X, Y, Z]`
  of degree `d ≥ 2`, the Jacobian coordinate derivatives `(F_X, F_Y, F_Z)` form a regular
  sequence of length 3 in `ℂ[X, Y, Z]` (via Sylvester resultant coprimality + Mathlib's
  Weak Nullstellensatz `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`).
-/

namespace LogarithmicRigidity

lemma mvEval_aeval_eq {ι κ : Type*} (g : ι → MvPolynomial κ ℂ)
    (P : MvPolynomial ι ℂ) (u : κ → ℂ) :
    MvPolynomial.eval u (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval u (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma polyEval_mvEval₂_eq {ι : Type*} (g : ι → Polynomial ℂ)
    (P : MvPolynomial ι ℂ) (x : ℂ) :
    (MvPolynomial.eval₂ Polynomial.C g P).eval x =
      MvPolynomial.eval (fun i ↦ (g i).eval x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
      MvPolynomial.eval_X, ha]


/-! ## 1. Homogeneous Evaluation Scaling, Linear Changes in `GL₃(ℂ)`, and Homogeneous Factors -/

/-- Scaling property of homogeneous polynomials in `ℂ[X₀, ..., X_{n-1}]`. -/
lemma eval_smul_of_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous d) (t : ℂ) (p : Fin n → ℂ) :
    MvPolynomial.eval (t • p) P = t ^ d * MvPolynomial.eval p P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ i : Fin n, e i = d := by
    have h := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  have hprod : ∏ i : Fin n, (t • p) i ^ e i = t ^ d * ∏ i : Fin n, p i ^ e i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

/-- Every homogeneous polynomial in `ℂ[X, Y]` of degree `d ≥ 1` has a nonzero root in `ℂ²`. -/
lemma exists_nonzero_root_homog2 {d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous d) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ MvPolynomial.eval ![x, y] P = 0 := by
  by_cases h01 : MvPolynomial.eval ![0, 1] P = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, h01⟩
  · let Q : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C ![Polynomial.C 1, Polynomial.X] P
    have hQ_eval : ∀ y : ℂ, Q.eval y = MvPolynomial.eval ![1, y] P := by
      intro y
      simp only [Q]
      rw [polyEval_mvEval₂_eq]; have harg : (fun i ↦ Polynomial.eval y (![Polynomial.C (1 : ℂ), Polynomial.X] i)) = ![1, y] := by funext i; fin_cases i <;> simp
      rw [harg]
    have hQ_coeff : Q.coeff d = MvPolynomial.eval ![0, 1] P := by
      have h1 : MvPolynomial.eval ![0, 1] P = P.coeff (Finsupp.single 1 d) := by
        rw [MvPolynomial.eval_eq']
        by_cases hmem : Finsupp.single (1 : Fin 2) d ∈ P.support
        · rw [Finset.sum_eq_single (Finsupp.single 1 d)]
          · simp [Fin.prod_univ_two]
          · intro e he hne
            have hdeg : e 0 + e 1 = d := by
              have h := hP (MvPolynomial.mem_support_iff.mp he)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
            have he0 : e 0 ≠ 0 := by
              intro h0; apply hne; ext i; fin_cases i <;> simp [h0] <;> omega
            rw [Fin.prod_univ_two]
            simp [zero_pow he0]
          · intro hnot; exact absurd hmem hnot
        · rw [MvPolynomial.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hdeg : e 0 + e 1 = d := by
            have h := hP (MvPolynomial.mem_support_iff.mp he)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
          have he0 : e 0 ≠ 0 := by
            intro h0; apply hmem
            have heq : e = Finsupp.single 1 d := by ext i; fin_cases i <;> simp [h0] <;> omega
            rwa [← heq]
          rw [Fin.prod_univ_two]; simp [zero_pow he0]
      rw [h1]
      simp only [Q, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      have hterm : ∀ e ∈ P.support,
          (∏ i : Fin 2, (![Polynomial.C (1 : ℂ), Polynomial.X] i) ^ e i).coeff d =
          if e = Finsupp.single 1 d then 1 else 0 := by
        intro e he
        have hdeg : e 0 + e 1 = d := by
          have h := hP (MvPolynomial.mem_support_iff.mp he)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
        have hprod : ∏ i : Fin 2, (![Polynomial.C (1 : ℂ), Polynomial.X] i) ^ e i =
            Polynomial.X ^ e 1 := by
          rw [Fin.prod_univ_two]; simp
        rw [hprod, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; ext i; fin_cases i <;> simp <;> omega
        · exfalso; apply h1; rw [h2]; simp
        · rfl
      by_cases hmem : Finsupp.single (1 : Fin 2) d ∈ P.support
      · rw [Finset.sum_eq_single (Finsupp.single 1 d)]
        · rw [hterm _ hmem]; simp
        · intro e he hne; rw [hterm e he]; simp [hne]
        · intro hnot; exact absurd hmem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hne : e ≠ Finsupp.single 1 d := fun h ↦ hmem (h ▸ he)
        rw [hterm e he]; simp [hne]
    have hQ_deg : Q.degree ≠ 0 := by
      intro h0
      have hnd : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      have hcd : Q.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hQ_coeff] at hcd
      exact h01 hcd
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root Q hQ_deg
    exact ⟨1, y₀, Or.inl one_ne_zero, by rw [← hQ_eval]; exact hy₀⟩

/-- Linear coordinate change `M : Matrix (Fin 3) (Fin 3) ℂ` as an `AlgHom` on `ℂ[X, Y, Z]`. -/
noncomputable def linSubst3 (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C (M i 0) * MvPolynomial.X 0 +
  MvPolynomial.C (M i 1) * MvPolynomial.X 1 +
  MvPolynomial.C (M i 2) * MvPolynomial.X 2

noncomputable def linAlgHom3 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (linSubst3 M)

lemma eval_linAlgHom3 (M : Matrix (Fin 3) (Fin 3) ℂ) (P : MvPolynomial (Fin 3) ℂ)
    (p : Fin 3 → ℂ) :
    MvPolynomial.eval p (linAlgHom3 M P) = MvPolynomial.eval (M.mulVec p) P := by
  rw [linAlgHom3, mvEval_aeval_eq]
  have harg : (fun i ↦ MvPolynomial.eval p (linSubst3 M i)) = M.mulVec p := by
    funext i; simp [linSubst3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [harg]

lemma linAlgHom3_comp (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    (linAlgHom3 N).comp (linAlgHom3 M) = linAlgHom3 (M * N) := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro p
  rw [AlgHom.comp_apply, eval_linAlgHom3, eval_linAlgHom3, eval_linAlgHom3, Matrix.mulVec_mulVec]

lemma linAlgHom3_one : linAlgHom3 (1 : Matrix (Fin 3) (Fin 3) ℂ) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro p
  rw [eval_linAlgHom3, Matrix.one_mulVec]; rfl

lemma isHomogeneous_linAlgHom3 (M : Matrix (Fin 3) (Fin 3) ℂ) {d : ℕ}
    {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) :
    (linAlgHom3 M P).IsHomogeneous d := by
  have hsub : ∀ i : Fin 3, (linSubst3 M i).IsHomogeneous 1 := by
    intro i
    have hterm1 : ∀ (c : ℂ) (j : Fin 3), (MvPolynomial.C c * MvPolynomial.X j).IsHomogeneous 1 :=
      fun c j ↦ by simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ c).mul (MvPolynomial.isHomogeneous_X _ j)
    exact ((hterm1 _ 0).add (hterm1 _ 1)).add (hterm1 _ 2)
  rw [P.as_sum]
  simp only [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hdeg : ∑ i : Fin 3, e i = d := by
    have h := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  simp only [linAlgHom3, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (e.prod fun i k ↦ linSubst3 M i ^ k).IsHomogeneous d := by
    rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rw [Fin.prod_univ_three]
    have h0 := (hsub 0).pow (e 0)
    have h1 := (hsub 1).pow (e 1)
    have h2 := (hsub 2).pow (e 2)
    have hm := (h0.mul h1).mul h2
    have hsum : 1 * e 0 + 1 * e 1 + 1 * e 2 = d := by
      rw [Fin.sum_univ_three] at hdeg; omega
    rwa [hsum] at hm
  simpa using (MvPolynomial.isHomogeneous_C _ (P.coeff e)).mul hprod

/-- Extend any nonzero `p : Fin 3 → ℂ` to an invertible `M ∈ GL₃(ℂ)` with `M e₂ = p`. -/
lemma exists_gl3_col2 (p : Fin 3 → ℂ) (hp : p ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, IsUnit M.det ∧ ∀ i : Fin 3, M i 2 = p i := by
  by_cases h2 : p 2 ≠ 0
  · refine ⟨Matrix.of ![![1, 0, p 0], ![0, 1, p 1], ![0, 0, p 2]], ?_, fun i ↦ by fin_cases i <;> rfl⟩
    rw [Matrix.det_fin_three]; simp [h2]
  · by_cases h1 : p 1 ≠ 0
    · refine ⟨Matrix.of ![![1, 0, p 0], ![0, 0, p 1], ![0, 1, p 2]], ?_, fun i ↦ by fin_cases i <;> rfl⟩
      rw [Matrix.det_fin_three]; simp [h1]
    · have h0 : p 0 ≠ 0 := by
        intro h0; apply hp; funext i; fin_cases i <;> simp_all
      refine ⟨Matrix.of ![![0, 0, p 0], ![1, 0, p 1], ![0, 1, p 2]], ?_, fun i ↦ by fin_cases i <;> rfl⟩
      rw [Matrix.det_fin_three]; simp [h0]

/-- Chain rule for `pderiv` composed with `linAlgHom3 M`. -/
lemma pderiv_linAlgHom3 (M : Matrix (Fin 3) (Fin 3) ℂ) (P : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    MvPolynomial.pderiv j (linAlgHom3 M P) =
      ∑ i : Fin 3, MvPolynomial.C (M i j) * linAlgHom3 M (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [linAlgHom3]
  | add a b ha hb =>
    simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
  | mul_X a k ha =>
    simp only [map_mul, MvPolynomial.pderiv_mul, ha, Finset.sum_mul]
    have hlin : MvPolynomial.pderiv j (linAlgHom3 M (MvPolynomial.X k)) =
        MvPolynomial.C (M k j) := by
      simp only [linAlgHom3, MvPolynomial.aeval_X, linSubst3, map_add, MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_X]
      fin_cases j <;> simp
    rw [hlin]
    have hsingle : ∑ i : Fin 3,
        MvPolynomial.C (M i j) * (linAlgHom3 M a * linAlgHom3 M (MvPolynomial.pderiv i (MvPolynomial.X k))) =
        linAlgHom3 M a * MvPolynomial.C (M k j) := by
      rw [Finset.sum_eq_single k]
      · simp [MvPolynomial.pderiv_X_self]; ring
      · intro i _ hik; rw [MvPolynomial.pderiv_X_of_ne hik.symm, map_zero, mul_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, map_mul, map_mul]; ring

/-- Every factor of a nonzero homogeneous polynomial in `ℂ[X₀, ..., X_{n-1}]` is homogeneous. -/
lemma isHomogeneous_of_dvd_homogeneous {n d : ℕ} {a g : MvPolynomial (Fin n) ℂ}
    (ha : a.IsHomogeneous d) (ha0 : a ≠ 0) (hdvd : g ∣ a) :
    ∃ k : ℕ, g.IsHomogeneous k := by
  classical
  rcases hdvd with ⟨h, rfl⟩
  have hg0 : g ≠ 0 := left_ne_zero_of_mul ha0
  have hh0 : h ≠ 0 := right_ne_zero_of_mul ha0
  have hg_sup : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0
  have hh_sup : h.support.Nonempty := MvPolynomial.support_nonempty.mpr hh0
  let deg : (Fin n →₀ ℕ) → ℕ := Finsupp.degree
  have hdeg_wt : ∀ e : Fin n →₀ ℕ, e.degree = Finsupp.weight (1 : Fin n → ℕ) e := fun e ↦ by
    rw [Finsupp.degree_apply, Finsupp.weight_apply]; simp [Finsupp.sum]
  let dgMax := (g.support.image deg).max' (hg_sup.image deg)
  let dgMin := (g.support.image deg).min' (hg_sup.image deg)
  let dhMax := (h.support.image deg).max' (hh_sup.image deg)
  let dhMin := (h.support.image deg).min' (hh_sup.image deg)
  have hcomp_ne : ∀ (p : MvPolynomial (Fin n) ℂ) (k : ℕ),
      (∃ e ∈ p.support, deg e = k) → MvPolynomial.homogeneousComponent k p ≠ 0 := by
    intro p k ⟨e, he, hde⟩ h0
    have hc := congr_arg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff e) h0
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_homogeneousComponent] at hc
    simp only [deg] at hde; simp only [hde, ↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp he) hc
  have hg_max_mem : ∃ e ∈ g.support, deg e = dgMax := by
    have := Finset.max'_mem (g.support.image deg) (hg_sup.image deg)
    rwa [Finset.mem_image] at this
  have hg_min_mem : ∃ e ∈ g.support, deg e = dgMin := by
    have := Finset.min'_mem (g.support.image deg) (hg_sup.image deg)
    rwa [Finset.mem_image] at this
  have hh_max_mem : ∃ e ∈ h.support, deg e = dhMax := by
    have := Finset.max'_mem (h.support.image deg) (hh_sup.image deg)
    rwa [Finset.mem_image] at this
  have hh_min_mem : ∃ e ∈ h.support, deg e = dhMin := by
    have := Finset.min'_mem (h.support.image deg) (hh_sup.image deg)
    rwa [Finset.mem_image] at this
  have hmax_mul : MvPolynomial.homogeneousComponent (dgMax + dhMax) (g * h) =
      MvPolynomial.homogeneousComponent dgMax g * MvPolynomial.homogeneousComponent dhMax h := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hwt
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hx1 : x.1 ∈ g.support
      · by_cases hx2 : x.2 ∈ h.support
        · have hle1 : deg x.1 ≤ dgMax := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x.1, hx1, rfl⟩)
          have hle2 : deg x.2 ≤ dhMax := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x.2, hx2, rfl⟩)
          have hsum : deg x.1 + deg x.2 = dgMax + dhMax := by
            dsimp only [deg]; rw [hdeg_wt, hdeg_wt, ← map_add, hx, ← hdeg_wt]; exact hwt
          have heq1 : x.1.degree = dgMax := by change deg x.1 = dgMax; omega
          have heq2 : x.2.degree = dhMax := by change deg x.2 = dhMax; omega
          simp only [heq1, heq2, ↓reduceIte]
        · rw [MvPolynomial.notMem_support_iff.mp hx2]; simp
      · rw [MvPolynomial.notMem_support_iff.mp hx1]; simp
    · symm; rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h1 h2
      · exfalso; apply hwt
        rw [hdeg_wt, ← hx, map_add, ← hdeg_wt, ← hdeg_wt]; exact congr_arg₂ (· + ·) h1 h2
      · ring
      · ring
      · ring
  have hmin_mul : MvPolynomial.homogeneousComponent (dgMin + dhMin) (g * h) =
      MvPolynomial.homogeneousComponent dgMin g * MvPolynomial.homogeneousComponent dhMin h := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hwt
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hx1 : x.1 ∈ g.support
      · by_cases hx2 : x.2 ∈ h.support
        · have hge1 : dgMin ≤ deg x.1 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x.1, hx1, rfl⟩)
          have hge2 : dhMin ≤ deg x.2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x.2, hx2, rfl⟩)
          have hsum : deg x.1 + deg x.2 = dgMin + dhMin := by
            dsimp only [deg]; rw [hdeg_wt, hdeg_wt, ← map_add, hx, ← hdeg_wt]; exact hwt
          have heq1 : x.1.degree = dgMin := by change deg x.1 = dgMin; omega
          have heq2 : x.2.degree = dhMin := by change deg x.2 = dhMin; omega
          simp only [heq1, heq2, ↓reduceIte]
        · rw [MvPolynomial.notMem_support_iff.mp hx2]; simp
      · rw [MvPolynomial.notMem_support_iff.mp hx1]; simp
    · symm; rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h1 h2
      · exfalso; apply hwt
        rw [hdeg_wt, ← hx, map_add, ← hdeg_wt, ← hdeg_wt]; exact congr_arg₂ (· + ·) h1 h2
      · ring
      · ring
      · ring
  have hmax_ne : MvPolynomial.homogeneousComponent (dgMax + dhMax) (g * h) ≠ 0 := by
    rw [hmax_mul]; exact mul_ne_zero (hcomp_ne g dgMax hg_max_mem) (hcomp_ne h dhMax hh_max_mem)
  have hmin_ne : MvPolynomial.homogeneousComponent (dgMin + dhMin) (g * h) ≠ 0 := by
    rw [hmin_mul]; exact mul_ne_zero (hcomp_ne g dgMin hg_min_mem) (hcomp_ne h dhMin hh_min_mem)
  have hzero_ne : ∀ k ≠ d, MvPolynomial.homogeneousComponent k (g * h) = 0 := by
    intro k hk; ext e
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hw
    · by_contra hne; have hd := ha hne; rw [← hdeg_wt] at hd; exact hk (hw.symm.trans hd)
    · rfl
  have hmax_eq : dgMax + dhMax = d := by by_contra hne; exact hmax_ne (hzero_ne _ hne)
  have hmin_eq : dgMin + dhMin = d := by by_contra hne; exact hmin_ne (hzero_ne _ hne)
  have hg_le : dgMin ≤ dgMax :=
    Finset.min'_le _ _ (Finset.max'_mem (g.support.image deg) (hg_sup.image deg))
  have hh_le : dhMin ≤ dhMax :=
    Finset.min'_le _ _ (Finset.max'_mem (h.support.image deg) (hh_sup.image deg))
  have hg_eq : dgMin = dgMax := by omega
  refine ⟨dgMax, fun e he ↦ ?_⟩
  have hmem : e ∈ g.support := MvPolynomial.mem_support_iff.mpr he
  have hle : deg e ≤ dgMax := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨e, hmem, rfl⟩)
  have hge : dgMin ≤ deg e := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, hmem, rfl⟩)
  have h1 : e.degree = dgMax := by change deg e = dgMax; omega
  rw [← hdeg_wt]; exact h1

/-! ## 2. Sylvester Resultant Matrix and Projective Bézout Existence -/

/-- The `(dA + dB) × (dA + dB)` Sylvester matrix of two polynomials `a, b : Polynomial R`
of formal degrees `dA, dB`. -/
def sylvesterMat {R : Type*} [CommRing R] (dA dB : ℕ) (a b : Polynomial R) :
    Matrix (Fin (dA + dB)) (Fin (dA + dB)) R :=
  fun i j ↦
    if i.1 < dB then
      if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + dA then a.coeff (i.1 + dA - j.1) else 0
    else
      let k := i.1 - dB
      if k ≤ j.1 ∧ j.1 ≤ k + dB then b.coeff (k + dB - j.1) else 0

lemma sylvesterMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (dA dB : ℕ) (a b : Polynomial R) :
    (sylvesterMat dA dB a b).map φ = sylvesterMat dA dB (a.map φ) (b.map φ) := by
  ext i j
  simp only [Matrix.map_apply, sylvesterMat]
  split_ifs <;> simp [Polynomial.coeff_map]

/-- If `det (sylvesterMat dA dB a b) = 0` over a field `K` (`deg a ≤ dA`, `deg b ≤ dB`),
then there exist polynomials `U, V : Polynomial K` not both zero with `deg U < dB`,
`deg V < dA`, and `U * a + V * b = 0`. -/
lemma sylvester_kernel_gives_relation {K : Type*} [Field K] {dA dB : ℕ}
    (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) {a b : Polynomial K}
    (ha_deg : a.natDegree ≤ dA) (hb_deg : b.natDegree ≤ dB)
    (hdet : (sylvesterMat dA dB a b).det = 0) :
    ∃ U V : Polynomial K,
      (U ≠ 0 ∨ V ≠ 0) ∧
      (∀ k, dB ≤ k → U.coeff k = 0) ∧
      (∀ k, dA ≤ k → V.coeff k = 0) ∧
      U * a + V * b = 0 := by
  have hdetT : (sylvesterMat dA dB a b).transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  let U : Polynomial K :=
    ∑ i : Fin dB, Polynomial.C (v ⟨i.1, by omega⟩) * Polynomial.X ^ (dB - 1 - i.1)
  let V : Polynomial K :=
    ∑ k : Fin dA, Polynomial.C (v ⟨dB + k.1, by omega⟩) * Polynomial.X ^ (dA - 1 - k.1)
  have hU_coeff : ∀ r : ℕ, U.coeff r =
      if hr : r < dB then v ⟨dB - 1 - r, by omega⟩ else 0 := by
    intro r
    simp only [U, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hr
    · rw [Finset.sum_eq_single (⟨dB - 1 - r, by omega⟩ : Fin dB)]
      · simp [show dB - 1 - (dB - 1 - r) = r by omega]
      · intro i _ hi
        have hi' := i.2; have hne : r ≠ dB - 1 - i.1 := fun h ↦ hi (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : r ≠ dB - 1 - i.1 := by omega
      simp [hne]
  have hV_coeff : ∀ r : ℕ, V.coeff r =
      if hr : r < dA then v ⟨dB + (dA - 1 - r), by omega⟩ else 0 := by
    intro r
    simp only [V, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hr
    · rw [Finset.sum_eq_single (⟨dA - 1 - r, by omega⟩ : Fin dA)]
      · simp [show dA - 1 - (dA - 1 - r) = r by omega]
      · intro k _ hk
        have hk' := k.2; have hne : r ≠ dA - 1 - k.1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : r ≠ dA - 1 - k.1 := by omega
      simp [hne]
  refine ⟨U, V, ?_, fun k hk ↦ by rw [hU_coeff]; simp [show ¬ k < dB by omega],
    fun k hk ↦ by rw [hV_coeff]; simp [show ¬ k < dA by omega], ?_⟩
  · by_contra hboth
    push Not at hboth
    apply hv0; funext i
    by_cases hi : i.1 < dB
    · have hc := congr_arg (fun p : Polynomial K ↦ p.coeff (dB - 1 - i.1)) hboth.1
      rw [hU_coeff, Polynomial.coeff_zero] at hc
      simp only [show dB - 1 - i.1 < dB by omega, ↓reduceDIte] at hc
      have hi' := i.2; have heq : (⟨dB - 1 - (dB - 1 - i.1), by omega⟩ : Fin (dA + dB)) = i := Fin.ext (by dsimp; omega)
      rwa [heq] at hc
    · have hc := congr_arg (fun p : Polynomial K ↦ p.coeff (dA - 1 - (i.1 - dB))) hboth.2
      rw [hV_coeff, Polynomial.coeff_zero] at hc
      simp only [show dA - 1 - (i.1 - dB) < dA by omega, ↓reduceDIte] at hc
      have hi' := i.2; have heq : (⟨dB + (dA - 1 - (dA - 1 - (i.1 - dB))), by omega⟩ : Fin (dA + dB)) = i :=
        Fin.ext (by dsimp; omega)
      rwa [heq] at hc
  · ext n
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    by_cases hn : n < dA + dB
    · let j : Fin (dA + dB) := ⟨dA + dB - 1 - n, by omega⟩
      have hrow := congr_fun hmv j
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hrow
      have hrow_range :
          ∑ i : Fin dB,
            (if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + dA then a.coeff (i.1 + dA - j.1) else 0) *
              v ⟨i.1, by omega⟩ +
          ∑ k : Fin dA,
            (if k.1 ≤ j.1 ∧ j.1 ≤ k.1 + dB then b.coeff (k.1 + dB - j.1) else 0) *
              v ⟨dB + k.1, by omega⟩ = 0 := by
        have h1 : ∑ i : Fin (dA + dB), sylvesterMat dA dB a b i j * v i =
            ∑ i : Fin (dB + dA),
              sylvesterMat dA dB a b (finCongr (Nat.add_comm dB dA) i) j *
                v (finCongr (Nat.add_comm dB dA) i) :=
          (Equiv.sum_comp (finCongr (Nat.add_comm dB dA))
            (fun i : Fin (dA + dB) ↦ sylvesterMat dA dB a b i j * v i)).symm
        rw [h1, Fin.sum_univ_add] at hrow
        have hLHS :
            (∑ i : Fin dB,
              (if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + dA then a.coeff (i.1 + dA - j.1) else 0) *
                v ⟨i.1, by omega⟩ +
            ∑ k : Fin dA,
              (if k.1 ≤ j.1 ∧ j.1 ≤ k.1 + dB then b.coeff (k.1 + dB - j.1) else 0) *
                v ⟨dB + k.1, by omega⟩) =
            (∑ i : Fin dB,
              sylvesterMat dA dB a b ((finCongr (Nat.add_comm dB dA)) (Fin.castAdd dA i)) j *
                v ((finCongr (Nat.add_comm dB dA)) (Fin.castAdd dA i)) +
            ∑ k : Fin dA,
              sylvesterMat dA dB a b ((finCongr (Nat.add_comm dB dA)) (Fin.natAdd dB k)) j *
                v ((finCongr (Nat.add_comm dB dA)) (Fin.natAdd dB k))) := by
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi : i.1 < dB := i.2
            have hv : (⟨i.1, by omega⟩ : Fin (dA + dB)) = (finCongr (Nat.add_comm dB dA)) (Fin.castAdd dA i) :=
              Fin.ext rfl
            rw [← hv]; simp only [sylvesterMat, hi, ↓reduceIte]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk : ¬ (dB + k.1 < dB) := by omega
            have hv : (⟨dB + k.1, by omega⟩ : Fin (dA + dB)) = (finCongr (Nat.add_comm dB dA)) (Fin.natAdd dB k) :=
              Fin.ext rfl
            rw [← hv]; simp only [sylvesterMat, hk, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [hLHS, hrow]
      have hUa : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, U.coeff x.1 * a.coeff x.2 =
          ∑ i : Fin dB,
            (if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + dA then a.coeff (i.1 + dA - j.1) else 0) *
              v ⟨i.1, by omega⟩ := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦ U.coeff p * a.coeff q)]
        let v' : ℕ → K := fun m ↦ if hm : m < dA + dB then v ⟨m, hm⟩ else 0
        have hv'_eq : ∀ (m : ℕ) (hm : m < dA + dB), v' m = v ⟨m, hm⟩ := fun m hm ↦ by simp [v', hm]
        have h1 : ∑ p ∈ Finset.range (n + 1), U.coeff p * a.coeff (n - p) =
            ∑ i : Fin dB,
              if dB - 1 - i.1 ≤ n then v ⟨i.1, by omega⟩ * a.coeff (n - (dB - 1 - i.1)) else 0 := by
          have hsub : ∀ p ∈ Finset.range (n + 1),
              U.coeff p * a.coeff (n - p) =
              if p < dB then v' (dB - 1 - p) * a.coeff (n - p) else 0 := fun p _ ↦ by
            rw [hU_coeff]; split_ifs with hp
            · rw [hv'_eq _ (by omega)]
            · simp
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun p hp ↦ ⟨dB - 1 - p, by
            simp only [Finset.mem_filter, Finset.mem_range] at hp; omega⟩) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hp ⊢; omega
          · intro p₁ hp₁ p₂ hp₂ hEq
            simp only [Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
            have hval := congr_arg Fin.val hEq; dsimp at hval; omega
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hi' := i.2
            refine ⟨dB - 1 - i.1, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp
            rw [hv'_eq _ (by omega), show dB - 1 - (dB - 1 - p) = p by omega]
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := i.2
        by_cases hcond : i.1 ≤ j.1 ∧ j.1 ≤ i.1 + dA
        · simp only [hcond, and_self, ↓reduceIte, show dB - 1 - i.1 ≤ n by dsimp [j] at hcond; omega]
          have hidx : n - (dB - 1 - i.1) = i.1 + dA - j.1 := by dsimp [j] at hcond ⊢; omega
          rw [hidx, mul_comm]
        · simp only [hcond, ↓reduceIte, zero_mul]
          split_ifs with hle
          · have hgt : dA < n - (dB - 1 - i.1) := by dsimp [j] at hcond; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
          · rfl
      have hVb : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, V.coeff x.1 * b.coeff x.2 =
          ∑ k : Fin dA,
            (if k.1 ≤ j.1 ∧ j.1 ≤ k.1 + dB then b.coeff (k.1 + dB - j.1) else 0) *
              v ⟨dB + k.1, by omega⟩ := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦ V.coeff p * b.coeff q)]
        let v' : ℕ → K := fun m ↦ if hm : m < dA + dB then v ⟨m, hm⟩ else 0
        have hv'_eq : ∀ (m : ℕ) (hm : m < dA + dB), v' m = v ⟨m, hm⟩ := fun m hm ↦ by simp [v', hm]
        have h1 : ∑ p ∈ Finset.range (n + 1), V.coeff p * b.coeff (n - p) =
            ∑ k : Fin dA,
              if dA - 1 - k.1 ≤ n then v ⟨dB + k.1, by omega⟩ * b.coeff (n - (dA - 1 - k.1)) else 0 := by
          have hsub : ∀ p ∈ Finset.range (n + 1),
              V.coeff p * b.coeff (n - p) =
              if p < dA then v' (dB + (dA - 1 - p)) * b.coeff (n - p) else 0 :=
            fun p _ ↦ by
              rw [hV_coeff]; split_ifs with hp
              · rw [hv'_eq _ (by omega)]
              · simp
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun p hp ↦ ⟨dA - 1 - p, by
            simp only [Finset.mem_filter, Finset.mem_range] at hp; omega⟩) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hp ⊢; omega
          · intro p₁ hp₁ p₂ hp₂ hEq
            simp only [Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
            have hval := congr_arg Fin.val hEq; dsimp at hval; omega
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hk' := k.2
            refine ⟨dA - 1 - k.1, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp
            rw [hv'_eq _ (by omega), show dA - 1 - (dA - 1 - p) = p by omega]
        rw [h1]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := k.2
        by_cases hcond : k.1 ≤ j.1 ∧ j.1 ≤ k.1 + dB
        · simp only [hcond, and_self, ↓reduceIte, show dA - 1 - k.1 ≤ n by dsimp [j] at hcond; omega]
          have hidx : n - (dA - 1 - k.1) = k.1 + dB - j.1 := by dsimp [j] at hcond ⊢; omega
          rw [hidx, mul_comm]
        · simp only [hcond, ↓reduceIte, zero_mul]
          split_ifs with hle
          · have hgt : dB < n - (dA - 1 - k.1) := by dsimp [j] at hcond; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
          · rfl
      rw [hUa, hVb, hrow_range]
    · have h1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, U.coeff x.1 * a.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases hx1 : dB ≤ x.1
        · rw [hU_coeff]; simp [show ¬ x.1 < dB by omega]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show a.natDegree < x.2 by omega), mul_zero]
      have h2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, V.coeff x.1 * b.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases hx1 : dA ≤ x.1
        · rw [hV_coeff]; simp [show ¬ x.1 < dA by omega]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show b.natDegree < x.2 by omega), mul_zero]
      rw [h1, h2, add_zero]

/-- Converse direction: if `a, b : Polynomial K` (`deg a ≤ dA`, `deg b ≤ dB`) share a root `r ∈ K`,
then `det (sylvesterMat dA dB a b) = 0`. -/
lemma sylvester_det_eq_zero_of_common_root {K : Type*} [Field K] {dA dB : ℕ}
    (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) {a b : Polynomial K}
    (ha_deg : a.natDegree ≤ dA) (hb_deg : b.natDegree ≤ dB)
    (r : K) (har : a.eval r = 0) (hbr : b.eval r = 0) :
    (sylvesterMat dA dB a b).det = 0 := by
  have hcol : ∃ w : Fin (dA + dB) → K, w ≠ 0 ∧ (sylvesterMat dA dB a b).mulVec w = 0 := by
    let w : Fin (dA + dB) → K := fun j ↦ r ^ (dA + dB - 1 - j.1)
    refine ⟨w, fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by
      have := congr_fun h0 ⟨dA + dB - 1, by omega⟩
      simp [w] at this), ?_⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, sylvesterMat]
    by_cases hi : i.1 < dB
    · simp only [hi, ↓reduceIte]
      have hsum : ∑ j : Fin (dA + dB),
          (if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + dA then a.coeff (i.1 + dA - j.1) else 0) *
            r ^ (dA + dB - 1 - j.1) =
          r ^ (dB - 1 - i.1) * a.eval r := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt ha_deg (Nat.lt_succ_self dA)),
          Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦
            (if i.1 ≤ j ∧ j ≤ i.1 + dA then a.coeff (i.1 + dA - j) else 0) *
              r ^ (dA + dB - 1 - j))]
        simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ ↦ i.1 + dA - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ hEq
          simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨i.1 + dA - k, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          have hexp : dA + dB - 1 - j = (dB - 1 - i.1) + (i.1 + dA - j) := by omega
          rw [hexp, pow_add]; ring
      rw [hsum, har, mul_zero]
    · simp only [hi, ↓reduceIte]
      have hsum : ∑ j : Fin (dA + dB),
          (if i.1 - dB ≤ j.1 ∧ j.1 ≤ i.1 - dB + dB then
            b.coeff (i.1 - dB + dB - j.1) else 0) * r ^ (dA + dB - 1 - j.1) =
          r ^ (dA - 1 - (i.1 - dB)) * b.eval r := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hb_deg (Nat.lt_succ_self dB)),
          Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦
            (if i.1 - dB ≤ j ∧ j ≤ i.1 - dB + dB then
              b.coeff (i.1 - dB + dB - j) else 0) * r ^ (dA + dB - 1 - j))]
        simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ ↦ i.1 - dB + dB - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ hEq
          simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨i.1 - dB + dB - k, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          have hexp : dA + dB - 1 - j = (dA - 1 - (i.1 - dB)) + (i.1 - dB + dB - j) := by omega
          rw [hexp, pow_add]; ring
      rw [hsum, hbr, mul_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp hcol

/-- Convert `P ∈ ℂ[X, Y, Z]` to a univariate polynomial in `Z` over `ℂ[X, Y]`. -/
noncomputable def toPolyZ : MvPolynomial (Fin 3) ℂ →+* Polynomial (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X]

/-- Inverse conversion `Polynomial (MvPolynomial (Fin 2) ℂ) →+* MvPolynomial (Fin 3) ℂ`. -/
noncomputable def fromPolyZ : Polynomial (MvPolynomial (Fin 2) ℂ) →+* MvPolynomial (Fin 3) ℂ :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1])
    (MvPolynomial.X 2)

lemma fromPolyZ_toPolyZ (P : MvPolynomial (Fin 3) ℂ) : fromPolyZ (toPolyZ P) = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [fromPolyZ, toPolyZ]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp]; fin_cases j <;> simp [fromPolyZ, toPolyZ]

lemma toPolyZ_fromPolyZ (P : Polynomial (MvPolynomial (Fin 2) ℂ)) : toPolyZ (fromPolyZ P) = P := by
  have hemb : ∀ p : MvPolynomial (Fin 2) ℂ,
      toPolyZ (MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1] p) =
        Polynomial.C p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [toPolyZ]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | mul_X x j hx =>
      rw [map_mul, map_mul, map_mul, hx]; fin_cases j <;> simp [toPolyZ]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n p =>
    have hmon : fromPolyZ (Polynomial.monomial n p) =
        MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1] p *
          (MvPolynomial.X 2) ^ n := Polynomial.eval₂_monomial _ _
    rw [hmon, map_mul, map_pow]
    rw [hemb p]
    simp [toPolyZ, Polynomial.C_mul_X_pow_eq_monomial]

lemma toPolyZ_eval (P : MvPolynomial (Fin 3) ℂ) (x y z : ℂ) :
    ((toPolyZ P).map (MvPolynomial.eval ![x, y])).eval z = MvPolynomial.eval ![x, y, z] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [toPolyZ]
  | add a b ha hb => rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, ha]
    fin_cases j <;> simp [toPolyZ]

lemma toPolyZ_coeff_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (k : ℕ) :
    ((toPolyZ P).coeff k).IsHomogeneous (d - k) ∧ (d < k → (toPolyZ P).coeff k = 0) := by
  have hmono : ∀ (e : Fin 3 →₀ ℕ) (c : ℂ), e 0 + e 1 + e 2 = d →
      toPolyZ (MvPolynomial.monomial e c) =
        Polynomial.C (MvPolynomial.C c * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) *
          Polynomial.X ^ e 2 := by
    intro e c _
    simp only [toPolyZ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, RingHom.comp_apply]
    rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hsum : toPolyZ P = ∑ e ∈ P.support,
      Polynomial.C (MvPolynomial.C (P.coeff e) * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) *
        Polynomial.X ^ e 2 := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hdeg : e 0 + e 1 + e 2 = d := by
      have h := hP (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
    exact hmono e (P.coeff e) hdeg
  rw [hsum, Polynomial.finsetSum_coeff]
  refine ⟨?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
    have hdeg : e 0 + e 1 + e 2 = d := by
      have h := hP (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hk
    · rw [mul_one]
      have h1 := ((MvPolynomial.isHomogeneous_C _ (P.coeff e)).mul
        ((MvPolynomial.isHomogeneous_X _ (0 : Fin 2)).pow (e 0))).mul
        ((MvPolynomial.isHomogeneous_X _ (1 : Fin 2)).pow (e 1))
      have hsum' : 0 + 1 * e 0 + 1 * e 1 = d - k := by omega
      rwa [hsum'] at h1
    · rw [mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · intro hlt
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hdeg : e 0 + e 1 + e 2 = d := by
      have h := hP (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show k ≠ e 2 by omega]

lemma toPolyZ_coeff_top {d : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) :
    (toPolyZ P).coeff d = MvPolynomial.C (MvPolynomial.eval ![0, 0, 1] P) := by
  apply MvPolynomial.funext; intro u
  have h1 : ((toPolyZ P).coeff d).IsHomogeneous 0 := by
    simpa using (toPolyZ_coeff_isHomogeneous hP d).1
  have hconst : (toPolyZ P).coeff d = MvPolynomial.C (((toPolyZ P).coeff d).coeff 0) := by
    ext e
    rw [MvPolynomial.coeff_C]
    split_ifs with he
    · subst he; rfl
    · by_contra hne
      have hw := h1 hne
      have hsum : e 0 + e 1 = 0 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hw
      apply he; ext i; fin_cases i <;> simp <;> omega
  have hev0 : MvPolynomial.eval ![0, 0] ((toPolyZ P).coeff d) = MvPolynomial.eval ![0, 0, 1] P := by
    have h0 := toPolyZ_eval P 0 0 1
    rw [← h0, Polynomial.eval_eq_sum_range' (n := d + 1)]
    · rw [Finset.sum_eq_single d]
      · simp [Polynomial.coeff_map]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        have hhom := (toPolyZ_coeff_isHomogeneous hP k).1
        have hz : MvPolynomial.eval ![0, 0] ((toPolyZ P).coeff k) = 0 := by
          have hsc := eval_smul_of_isHomogeneous hhom 0 ![0, 0]
          have h00 : (0 : ℂ) • (![0, 0] : Fin 2 → ℂ) = ![0, 0] := by funext i; fin_cases i <;> simp
          rw [h00, zero_pow (by omega : d - k ≠ 0), zero_mul] at hsc; exact hsc
        simp [Polynomial.coeff_map, hz]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
    · refine lt_of_le_of_lt (Polynomial.natDegree_map_le) (lt_of_le_of_lt ?_ (Nat.lt_succ_self d))
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact fun k hk ↦ (toPolyZ_coeff_isHomogeneous hP k).2 hk
  rw [hconst, MvPolynomial.eval_C] at hev0; rw [hconst, MvPolynomial.eval_C, MvPolynomial.eval_C]; exact hev0

/-- The Sylvester resultant `det(sylvesterMat dA dB (toPolyZ A) (toPolyZ B))` in `ℂ[X, Y]`
is homogeneous of degree `dA * dB`. -/
lemma sylvester_det_isHomogeneous {dA dB : ℕ} {A B : MvPolynomial (Fin 3) ℂ}
    (hA : A.IsHomogeneous dA) (hB : B.IsHomogeneous dB) :
    (sylvesterMat dA dB (toPolyZ A) (toPolyZ B)).det.IsHomogeneous (dA * dB) := by
  let R := (sylvesterMat dA dB (toPolyZ A) (toPolyZ B)).det
  have hscale : ∀ (t : ℂ), t ≠ 0 → ∀ u : Fin 2 → ℂ,
      MvPolynomial.eval (t • u) R = t ^ (dA * dB) * MvPolynomial.eval u R := by
    intro t ht u
    let S := sylvesterMat dA dB (toPolyZ A) (toPolyZ B)
    let wt : Fin (dA + dB) → ℕ := fun i ↦ if i.1 < dB then i.1 else i.1 - dB
    let Dr : Matrix (Fin (dA + dB)) (Fin (dA + dB)) ℂ := Matrix.diagonal fun i ↦ (t ^ wt i)⁻¹
    let Dc : Matrix (Fin (dA + dB)) (Fin (dA + dB)) ℂ := Matrix.diagonal fun j ↦ t ^ j.1
    have hmat : S.map (MvPolynomial.eval (t • u)) = Dr * S.map (MvPolynomial.eval u) * Dc := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Dr, Dc, Matrix.diagonal_apply,
        ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      simp only [S, sylvesterMat]
      split_ifs with hi hcond hcond
      · have hhom := (toPolyZ_coeff_isHomogeneous hA (i.1 + dA - j.1)).1
        rw [eval_smul_of_isHomogeneous hhom t u]
        have hdeg : dA - (i.1 + dA - j.1) = j.1 - i.1 := by omega
        have hwt : wt i = i.1 := by simp [wt, hi]
        rw [hdeg, hwt]
        have hpow : t ^ (j.1 - i.1) = (t ^ i.1)⁻¹ * t ^ j.1 := by
          field_simp [pow_ne_zero _ ht]
          rw [← pow_add, show j.1 - i.1 + i.1 = j.1 by omega]
        rw [hpow]; ring
      · simp
      · have hhom := (toPolyZ_coeff_isHomogeneous hB (i.1 - dB + dB - j.1)).1
        rw [eval_smul_of_isHomogeneous hhom t u]
        have hdeg : dB - (i.1 - dB + dB - j.1) = j.1 - (i.1 - dB) := by omega
        have hwt : wt i = i.1 - dB := by simp [wt, hi]
        rw [hdeg, hwt]
        have hpow : t ^ (j.1 - (i.1 - dB)) = (t ^ (i.1 - dB))⁻¹ * t ^ j.1 := by
          field_simp [pow_ne_zero _ ht]
          rw [← pow_add, show j.1 - (i.1 - dB) + (i.1 - dB) = j.1 by omega]
        rw [hpow]; ring
      · simp
    have hdet_eq : MvPolynomial.eval (t • u) R = (S.map (MvPolynomial.eval (t • u))).det := by
      simp only [R, S]; exact RingHom.map_det (MvPolynomial.eval (t • u)) S
    have hdet_u : MvPolynomial.eval u R = (S.map (MvPolynomial.eval u)).det := by
      simp only [R, S]; exact RingHom.map_det (MvPolynomial.eval u) S
    rw [hdet_eq, hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      hdet_u]
    have hprod_inv : ∏ i : Fin (dA + dB), (t ^ wt i)⁻¹ = (t ^ ∑ i : Fin (dA + dB), wt i)⁻¹ := by
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    have hprod_col : ∏ j : Fin (dA + dB), t ^ j.1 = t ^ ∑ j : Fin (dA + dB), j.1 :=
      Finset.prod_pow_eq_pow_sum _ _ _
    have hsum_diff : ∑ i : Fin (dA + dB), wt i + dA * dB = ∑ j : Fin (dA + dB), j.1 := by
      have htri : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          cases m with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel]; ring
      have hcol : ∑ j : Fin (dA + dB), j.1 = ∑ j ∈ Finset.range (dA + dB), j :=
        Fin.sum_univ_eq_sum_range id (dA + dB)
      have hrow : ∑ i : Fin (dA + dB), wt i =
          ∑ i ∈ Finset.range dB, i + ∑ k ∈ Finset.range dA, k := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m < dB then m else m - dB) (dA + dB),
          show dA + dB = dB + dA by omega, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; simp [hi]
        · refine Finset.sum_congr rfl fun k _ ↦ by simp [show ¬ (dB + k < dB) by omega]
      rw [hcol, hrow]
      have h1 := htri (dA + dB)
      have h2 := htri dB
      have h3 := htri dA
      have h2eq : 2 * (∑ i ∈ Finset.range dB, i + ∑ k ∈ Finset.range dA, k + dA * dB) =
          2 * ∑ j ∈ Finset.range (dA + dB), j := by
        rw [mul_add, mul_add, h1, h2, h3]
        cases dA with
        | zero => simp
        | succ a =>
          cases dB with
          | zero => simp
          | succ b =>
            simp only [Nat.add_sub_cancel, show a + 1 + (b + 1) - 1 = a + b + 1 by omega]
            ring
      omega
    rw [hprod_inv, hprod_col, ← hsum_diff, pow_add]
    field_simp [pow_ne_zero _ ht]
  intro e he
  by_contra hne
  have hdeg : ∑ i : Fin 2, e i ≠ dA * dB := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hne
  have hcomp_ne : MvPolynomial.homogeneousComponent (∑ i : Fin 2, e i) R ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : MvPolynomial (Fin 2) ℂ ↦ q.coeff e) h0
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_homogeneousComponent] at hc
    have hw : e.degree = ∑ i : Fin 2, e i := by
      rw [Finsupp.degree_apply]
      exact Finsupp.sum_fintype e (fun _ n ↦ n) (fun _ ↦ rfl)
    simp only [hw, ↓reduceIte] at hc
    exact he hc
  have ⟨u, hu⟩ : ∃ u : Fin 2 → ℂ,
      MvPolynomial.eval u (MvPolynomial.homogeneousComponent (∑ i : Fin 2, e i) R) ≠ 0 := by
    by_contra h0; push Not at h0
    exact hcomp_ne (MvPolynomial.funext fun u ↦ by rw [h0 u, map_zero])
  let P : Polynomial ℂ :=
    ∑ k ∈ Finset.range (R.totalDegree + 1),
      Polynomial.C (MvPolynomial.eval u (MvPolynomial.homogeneousComponent k R)) * Polynomial.X ^ k
  let Q : Polynomial ℂ := Polynomial.C (MvPolynomial.eval u R) * Polynomial.X ^ (dA * dB)
  have hPQ : ∀ t : ℂ, t ≠ 0 → P.eval t = Q.eval t := by
    intro t ht
    have hP_eval : P.eval t = MvPolynomial.eval (t • u) R := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent R]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k R) t u]
      ring
    rw [hP_eval, hscale t ht u]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hPQ_eq : P = Q := by
    by_contra hne'
    have hfin : ((P - Q).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    obtain ⟨t, -, ht_not⟩ := Set.Infinite.exists_notMem_finite (Set.infinite_univ (α := ℂ))
      (hfin.union (Set.finite_singleton (0 : ℂ)))
    have ht0 : t ≠ 0 := fun h ↦ ht_not (Or.inr h)
    have hroot : (P - Q).IsRoot t := by simp [Polynomial.IsRoot, hPQ t ht0]
    exact ht_not (Or.inl (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (sub_ne_zero.mpr hne')).mpr hroot)))
  have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (∑ i : Fin 2, e i)) hPQ_eq
  have hle : ∑ i : Fin 2, e i ≤ R.totalDegree := by
    have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr he)
    simpa [Finsupp.sum_fintype] using h
  simp only [P, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
  rw [Finset.sum_eq_single (∑ i : Fin 2, e i) (fun k _ hk ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), mul_zero])
    (fun hnot ↦ by rw [Finset.mem_range] at hnot; omega)] at hc
  simp only [↓reduceIte, mul_one, hdeg, mul_zero] at hc
  exact hu hc

/-- **Projective Bézout Existence**: Any two nonzero homogeneous polynomials `A, B ∈ ℂ[X, Y, Z]`
of degrees `dA ≥ 1`, `dB ≥ 1` have a common nonzero projective root `p ∈ ℂ³ \ {0}`. -/
theorem exists_common_projective_root {dA dB : ℕ} (hdA : 1 ≤ dA) (hdB : 1 ≤ dB)
    {A B : MvPolynomial (Fin 3) ℂ}
    (hA : A.IsHomogeneous dA) (hB : B.IsHomogeneous dB)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) :
    ∃ p : Fin 3 → ℂ, p ≠ 0 ∧ MvPolynomial.eval p A = 0 ∧ MvPolynomial.eval p B = 0 := by
  have hAB : A * B ≠ 0 := mul_ne_zero hA0 hB0
  have ⟨q, hq⟩ : ∃ q : Fin 3 → ℂ, MvPolynomial.eval q (A * B) ≠ 0 := by
    by_contra h0; push Not at h0
    exact hAB (MvPolynomial.funext fun q ↦ by rw [h0 q, map_zero])
  rw [map_mul] at hq
  have hAq : MvPolynomial.eval q A ≠ 0 := left_ne_zero_of_mul hq
  have hBq : MvPolynomial.eval q B ≠ 0 := right_ne_zero_of_mul hq
  have hq0 : q ≠ 0 := by
    intro h0; subst h0
    have hsc := eval_smul_of_isHomogeneous hA 0 0
    rw [zero_smul, zero_pow (by omega : dA ≠ 0), zero_mul] at hsc
    exact hAq hsc
  obtain ⟨M, hMdet, hMcol⟩ := exists_gl3_col2 q hq0
  let A' := linAlgHom3 M A
  let B' := linAlgHom3 M B
  have hA' : A'.IsHomogeneous dA := isHomogeneous_linAlgHom3 M hA
  have hB' : B'.IsHomogeneous dB := isHomogeneous_linAlgHom3 M hB
  have hMe2 : M.mulVec ![0, 0, 1] = q := by
    funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hMcol i]
  have hA'001 : MvPolynomial.eval ![0, 0, 1] A' ≠ 0 := by
    rw [eval_linAlgHom3, hMe2]; exact hAq
  have hB'001 : MvPolynomial.eval ![0, 0, 1] B' ≠ 0 := by
    rw [eval_linAlgHom3, hMe2]; exact hBq
  let Res : MvPolynomial (Fin 2) ℂ := (sylvesterMat dA dB (toPolyZ A') (toPolyZ B')).det
  have hRes_hom : Res.IsHomogeneous (dA * dB) := sylvester_det_isHomogeneous hA' hB'
  obtain ⟨x₀, y₀, hxy, hRes0⟩ :=
    exists_nonzero_root_homog2 (Nat.mul_pos hdA hdB) Res hRes_hom
  let aZ : Polynomial ℂ := (toPolyZ A').map (MvPolynomial.eval ![x₀, y₀])
  let bZ : Polynomial ℂ := (toPolyZ B').map (MvPolynomial.eval ![x₀, y₀])
  have haZ_top : aZ.coeff dA = MvPolynomial.eval ![0, 0, 1] A' := by
    simp only [aZ, Polynomial.coeff_map, toPolyZ_coeff_top hA', MvPolynomial.eval_C]
  have hbZ_top : bZ.coeff dB = MvPolynomial.eval ![0, 0, 1] B' := by
    simp only [bZ, Polynomial.coeff_map, toPolyZ_coeff_top hB', MvPolynomial.eval_C]
  have haZ_deg_le : aZ.natDegree ≤ dA := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; simp [aZ, Polynomial.coeff_map, (toPolyZ_coeff_isHomogeneous hA' k).2 hk]
  have hbZ_deg_le : bZ.natDegree ≤ dB := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; simp [bZ, Polynomial.coeff_map, (toPolyZ_coeff_isHomogeneous hB' k).2 hk]
  have haZ_deg : aZ.natDegree = dA :=
    le_antisymm haZ_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [haZ_top]; exact hA'001))
  have hbZ_deg : bZ.natDegree = dB :=
    le_antisymm hbZ_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hbZ_top]; exact hB'001))
  have hdet0 : (sylvesterMat dA dB aZ bZ).det = 0 := by
    rw [← sylvesterMat_map]; erw [← RingHom.map_det]; exact hRes0
  obtain ⟨U, V, hUV, hU_deg, hV_deg, hrel⟩ :=
    sylvester_kernel_gives_relation hdA hdB haZ_deg_le hbZ_deg_le hdet0
  have haZ_ne : aZ ≠ 0 := fun h ↦ hA'001 (by rw [← haZ_top, h, Polynomial.coeff_zero])
  have hbZ_ne : bZ ≠ 0 := fun h ↦ hB'001 (by rw [← hbZ_top, h, Polynomial.coeff_zero])
  have hU_ne : U ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_add] at hrel
    exact hUV.elim (· h0) (fun hV ↦ (mul_ne_zero hV hbZ_ne) hrel)
  let g := EuclideanDomain.gcd aZ bZ
  have hg_deg : g.degree ≠ 0 := by
    intro h0
    have hgu : IsUnit g := by
      have hnd : g.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      have hg0 : g ≠ 0 := fun h ↦ haZ_ne (EuclideanDomain.gcd_eq_zero_iff.mp h).1
      rw [Polynomial.eq_C_of_natDegree_eq_zero hnd]
      exact (isUnit_iff_ne_zero.mpr (fun hc ↦ hg0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hnd, hc, map_zero]))).map Polynomial.C
    have hcop : IsCoprime aZ bZ := by
      let r := EuclideanDomain.gcdA aZ bZ
      let s := EuclideanDomain.gcdB aZ bZ
      have hrs : aZ * r + bZ * s = g := (EuclideanDomain.gcd_eq_gcd_ab aZ bZ).symm
      obtain ⟨u, hu⟩ := hgu
      refine ⟨u⁻¹.val * r, u⁻¹.val * s, ?_⟩
      calc u⁻¹.val * r * aZ + u⁻¹.val * s * bZ = u⁻¹.val * (aZ * r + bZ * s) := by ring
        _ = u⁻¹.val * u.val := by rw [hrs, hu]
        _ = 1 := by exact Units.inv_mul u
    have hdvd : bZ ∣ U * aZ := ⟨-V, by linear_combination hrel⟩
    have hbU : bZ ∣ U := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle := Polynomial.natDegree_le_of_dvd hbU hU_ne
    have hU_lt : U.natDegree < dB := by
      by_contra hge
      exact (Polynomial.leadingCoeff_ne_zero.mpr hU_ne) (hU_deg U.natDegree (by omega))
    omega
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root g hg_deg
  have ha0 : aZ.eval z₀ = 0 := by
    rcases EuclideanDomain.gcd_dvd_left aZ bZ with ⟨q, hq⟩
    rw [hq, Polynomial.eval_mul, hz₀, zero_mul]
  have hb0 : bZ.eval z₀ = 0 := by
    rcases EuclideanDomain.gcd_dvd_right aZ bZ with ⟨q, hq⟩
    rw [hq, Polynomial.eval_mul, hz₀, zero_mul]
  refine ⟨M.mulVec ![x₀, y₀, z₀], ?_, ?_, ?_⟩
  · intro h0
    have h1 : ![x₀, y₀, z₀] = (0 : Fin 3 → ℂ) := by
      have := congr_arg (M⁻¹.mulVec) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    rcases hxy with hx | hy
    · exact hx (by simpa using congr_fun h1 0)
    · exact hy (by simpa using congr_fun h1 1)
  · rw [← eval_linAlgHom3, ← toPolyZ_eval]; exact ha0
  · rw [← eval_linAlgHom3, ← toPolyZ_eval]; exact hb0


end LogarithmicRigidity
