/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.ProjectiveBezout
import LogarithmicRigidity.WeierstrassPrep

/-!
# Section 3 (Part 2): Component Lower Bound `3 ≤ k` for Non-Dicritical Logarithmic Curves

Proves **Theorem 1.1(2)** (`theorem_1_1_part2_ge_three`) unconditionally with zero custom axioms:
if a saturated degree-`m` (`m ≥ 1`) projective foliation `ω` is logarithmic with respect to a
reduced non-dicritical curve `F = ∏_{i : Fin k} F_i` of degree `m + 2`, then `3 ≤ k`.

The `k = 0` and `k = 1` cases follow immediately from degree/residue balance. For `k = 2`,
Bézout's theorem (`exists_common_projective_root`) produces a common projective root
`p ∈ {F₀ = F₁ = 0} ⊂ Sing(ω)`; in the non-dicritical affine chart `M` at `p`, the rational
first-integral pencil `H_α = f₀^{d₁} - α f₁^{d₀}` yields infinitely many distinct prime formal
separatrix ideals `(p_α)` via Weierstrass preparation (`exists_prime_dvd_of_nonunit`,
`invariant_of_prime_dvd`) and coprimality in `ℂ(x)[y]` and `ℂ(y)[x]`, contradicting
`IsNonDicriticalGerm`.
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-! ## 1. Chain Rule on Affine Charts and Dehomogenization Coprimality -/

private lemma pderiv_chartLinearSubst' (M : Matrix (Fin 3) (Fin 3) ℂ)
    (P : MvPolynomial (Fin 3) ℂ) (j : Fin 2) :
    MvPolynomial.pderiv j (MvPolynomial.aeval (chartLinearSubst M) P) =
      MvPolynomial.C (M 0 j.castSucc) *
        MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 0 P) +
      MvPolynomial.C (M 1 j.castSucc) *
        MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 1 P) +
      MvPolynomial.C (M 2 j.castSucc) *
        MvPolynomial.aeval (chartLinearSubst M) (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]; ring
  | mul_X a i ha =>
    simp only [map_mul, Derivation.leibniz, ha, MvPolynomial.aeval_X,
      MvPolynomial.pderiv_X, smul_eq_mul]
    have hpd_cs : MvPolynomial.pderiv j (chartLinearSubst M i) = MvPolynomial.C (M i j.castSucc) := by
      unfold chartLinearSubst
      simp only [map_add, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X,
        MvPolynomial.pderiv_C, add_zero]
      fin_cases j <;> simp
    rw [hpd_cs]
    fin_cases i <;> simp [Pi.single_apply] <;> ring

/-- Homogenize `f ∈ ℂ[x, y]` of total degree `≤ d` into `ℂ[X, Y, Z]` (variable `2` as `Z`). -/
private noncomputable def homogZ (d : ℕ) (f : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ e ∈ f.support,
    MvPolynomial.monomial
      (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) +
        Finsupp.single 2 (d - (e 0 + e 1)))
      (f.coeff e)

private lemma homogZ_isHomogeneous {d : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.totalDegree ≤ d) : (homogZ d f).IsHomogeneous d := by
  intro e he
  classical
  have hmem : e ∈ (homogZ d f).support := MvPolynomial.mem_support_iff.mpr he
  unfold homogZ at hmem
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hmem
  have hex : ∃ a ∈ f.support,
      (MvPolynomial.monomial (Finsupp.single (0 : Fin 3) (a 0) + Finsupp.single 1 (a 1) +
        Finsupp.single 2 (d - (a 0 + a 1))) (f.coeff a)).coeff e ≠ 0 := by
    by_contra hall; push Not at hall
    exact hmem (Finset.sum_eq_zero hall)
  rcases hex with ⟨a, ha, hne⟩
  rw [MvPolynomial.coeff_monomial] at hne
  have heq : Finsupp.single (0 : Fin 3) (a 0) + Finsupp.single 1 (a 1) +
      Finsupp.single 2 (d - (a 0 + a 1)) = e := by
    by_contra h; exact hne (ite_eq_right_iff.mpr (fun h' ↦ absurd h' h))
  have ha_le : a 0 + a 1 ≤ d := by
    have h1 : a.sum (fun _ k ↦ k) ≤ f.totalDegree := MvPolynomial.le_totalDegree ha
    have h2 : a.sum (fun _ k ↦ k) = a 0 + a 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  rw [← heq, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Fin.sum_univ_three]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.add_apply, Finsupp.single_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [h02, h12, h20, h21]; omega

private lemma evalZOne_homogZ {d : ℕ} {f : MvPolynomial (Fin 2) ℂ} :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)]
      (homogZ d f) = f := by
  unfold homogZ
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    h01, h02, h10, h12, h20, h21, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  ext a
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  have hX : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ e 0 * MvPolynomial.X 1 ^ e 1).coeff a =
      if e = a then 1 else 0 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, one_pow, one_pow, one_mul, MvPolynomial.coeff_monomial]
    have hadd : e 0 • Finsupp.single (0 : Fin 2) 1 + e 1 • Finsupp.single 1 1 = e := by
      ext s; fin_cases s <;> simp
    rw [hadd]
  rw [hX]; split_ifs <;> simp

private lemma eq_of_isHomogeneous_evalZOne_eq {d : ℕ} {P Q : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (heq : MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)] P =
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)] Q) :
    P = Q := by
  have hev : ∀ u : Fin 3 → ℂ, MvPolynomial.eval u P = MvPolynomial.eval u Q := by
    intro u
    by_cases hz : u 2 ≠ 0
    · have hu : u = u 2 • ![u 0 / u 2, u 1 / u 2, 1] := by
        funext i; fin_cases i <;> simp [hz] <;> field_simp [hz]
      rw [hu, eval_smul_of_isHomogeneous hP, eval_smul_of_isHomogeneous hQ]
      congr 1
      have h1 := congr_arg (MvPolynomial.eval ![u 0 / u 2, u 1 / u 2]) heq
      rw [mvEval_aeval_eq, mvEval_aeval_eq] at h1
      have harg : (fun i ↦ MvPolynomial.eval ![u 0 / u 2, u 1 / u 2]
          (![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)] i)) =
          ![u 0 / u 2, u 1 / u 2, 1] := by funext i; fin_cases i <;> simp
      simpa [harg] using h1
    · push Not at hz
      let R : Polynomial ℂ :=
        MvPolynomial.eval₂ Polynomial.C
          ![Polynomial.C (u 0), Polynomial.C (u 1), Polynomial.X] (P - Q)
      have hR_eval : ∀ t : ℂ, R.eval t = MvPolynomial.eval ![u 0, u 1, t] (P - Q) := by
        intro t; simp only [R]; rw [polyEval_mvEval₂_eq]
        have harg : (fun i ↦ Polynomial.eval t
            (![Polynomial.C (u 0), Polynomial.C (u 1), Polynomial.X] i)) = ![u 0, u 1, t] := by
          funext i; fin_cases i <;> simp
        rw [harg]
      have hR0 : R = 0 := by
        by_contra hne
        obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finite
          (Set.infinite_univ (α := ℂ))
          ((Finset.finite_toSet R.roots.toFinset).union (Set.finite_singleton (0 : ℂ)))
        have ht0 : t ≠ 0 := fun h ↦ ht (Or.inr h)
        have hroot : R.IsRoot t := by
          rw [Polynomial.IsRoot, hR_eval, map_sub]
          have hv : ![u 0, u 1, t] = t • ![u 0 / t, u 1 / t, 1] := by
            funext i; fin_cases i <;> simp [ht0] <;> field_simp [ht0]
          rw [hv, eval_smul_of_isHomogeneous hP, eval_smul_of_isHomogeneous hQ]
          have h1 := congr_arg (MvPolynomial.eval ![u 0 / t, u 1 / t]) heq
          rw [mvEval_aeval_eq, mvEval_aeval_eq] at h1
          have harg : (fun i ↦ MvPolynomial.eval ![u 0 / t, u 1 / t]
              (![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)] i)) =
              ![u 0 / t, u 1 / t, 1] := by funext i; fin_cases i <;> simp
          rw [harg] at h1
          change t ^ d * MvPolynomial.eval _ P - t ^ d * MvPolynomial.eval _ Q = 0
          rw [h1, sub_self]
        exact ht (Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)))
      have h0 := hR_eval 0
      rw [hR0, Polynomial.eval_zero, map_sub] at h0
      have hu : ![u 0, u 1, 0] = u := by funext i; fin_cases i <;> simp [hz]
      rw [hu] at h0
      exact (sub_eq_zero.mp h0.symm)
  exact MvPolynomial.funext hev

/-- If `G ∈ ℂ[X, Y, Z]` is irreducible homogeneous of degree `d ≥ 1` with `G(0, 0, 1) = 0`,
then its dehomogenization `g(x, y) = G(x, y, 1)` is irreducible in `ℂ[x, y]`. -/
private lemma irreducible_dehomogZ_of_eval_zero {d : ℕ} (hd : 1 ≤ d)
    {G : MvPolynomial (Fin 3) ℂ} (hG_hom : G.IsHomogeneous d) (hG_irr : Irreducible G)
    (hG_001 : MvPolynomial.eval ![0, 0, 1] G = 0) :
    let g := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)] G
    Irreducible g := by
  intro g
  have hX2_not_dvd : ¬ (MvPolynomial.X (2 : Fin 3) ∣ G) := by
    rintro ⟨Q, hQ⟩
    rcases hG_irr.isUnit_or_isUnit hQ with huX | huQ
    · have h0 := huX.map (MvPolynomial.eval (0 : Fin 3 → ℂ))
      simp at h0
    · have ⟨h0u, hnil⟩ := MvPolynomial.isUnit_iff.mp huQ
      have hcQ : MvPolynomial.C (Q.coeff 0) = Q := by
        ext e; by_cases he : e = 0
        · subst he; simp
        · simp [MvPolynomial.coeff_C, Ne.symm he, (hnil e he).eq_zero]
      have h1 := congr_arg (MvPolynomial.eval ![0, 0, 1]) hQ
      rw [hG_001, map_mul, ← hcQ, MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
      simp at h1
      exact h0u.ne_zero h1.symm
  have hg_ne : g ≠ 0 := by
    intro h0
    have hG0 : G = 0 := eq_of_isHomogeneous_evalZOne_eq hG_hom
      (MvPolynomial.isHomogeneous_zero _ _ d) (by simpa [g] using h0)
    exact hG_irr.ne_zero hG0
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := hu.map (MvPolynomial.eval ![0, 0])
    have hev : MvPolynomial.eval ![0, 0] g = 0 := by
      dsimp only [g]; rw [mvEval_aeval_eq]
      have harg : (fun i ↦ MvPolynomial.eval ![0, 0]
          (![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)] i)) =
          ![0, 0, 1] := by funext i; fin_cases i <;> simp
      simpa [harg] using hG_001
    rw [hev] at h0
    exact zero_ne_one (isUnit_zero_iff.mp h0)
  · intro a b hab
    have ha_ne : a ≠ 0 := fun h0 ↦ hg_ne (by rw [hab, h0, zero_mul])
    have hb_ne : b ≠ 0 := fun h0 ↦ hg_ne (by rw [hab, h0, mul_zero])
    let da := a.totalDegree
    let db := b.totalDegree
    let A := homogZ da a
    let B := homogZ db b
    have hA_hom : A.IsHomogeneous da := homogZ_isHomogeneous le_rfl
    have hB_hom : B.IsHomogeneous db := homogZ_isHomogeneous le_rfl
    have hdeg_le : da + db ≤ d := by
      have hle : g.totalDegree ≤ d := by
        rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro e he
        -- `g` is evaluated from degree-`d` homogeneous `G`.
        have h1 : g = ∑ m ∈ G.support,
            MvPolynomial.monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)) (G.coeff m) := by
          conv_lhs => rw [show g = MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 1] G from rfl,
            G.as_sum, map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
            Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
          ext s
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
          have hX : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ m 0 * MvPolynomial.X 1 ^ m 1).coeff s =
              if Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) = s then 1 else 0 := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
              MvPolynomial.monomial_mul_monomial, one_pow, one_pow, one_mul, MvPolynomial.coeff_monomial]
            have hadd : m 0 • Finsupp.single (0 : Fin 2) 1 + m 1 • Finsupp.single 1 1 =
                Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) := by
              ext i; fin_cases i <;> simp
            rw [hadd]
          rw [hX]; split_ifs <;> simp
        rw [h1, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
        have hex : ∃ m ∈ G.support,
            (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1))
              (G.coeff m)).coeff e ≠ 0 := by
          by_contra hall; push Not at hall; exact he (Finset.sum_eq_zero hall)
        rcases hex with ⟨m, hm, hne⟩
        rw [MvPolynomial.coeff_monomial] at hne
        have heq : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) = e := by
          by_contra h; exact hne (ite_eq_right_iff.mpr (fun h' ↦ absurd h' h))
        have hmd := hG_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hmd
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hmd
        rw [← heq, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        simp; omega
      have htot : (a * b).totalDegree = a.totalDegree + b.totalDegree :=
        MvPolynomial.totalDegree_mul_of_isDomain ha_ne hb_ne
      rw [← hab] at htot; omega
    have hG_eq : G = MvPolynomial.X 2 ^ (d - (da + db)) * (A * B) := by
      apply eq_of_isHomogeneous_evalZOne_eq hG_hom
      · have hX2 : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
          MvPolynomial.isHomogeneous_X _ _
        have hmul := (hX2.pow (d - (da + db))).mul (hA_hom.mul hB_hom)
        rwa [one_mul, show d - (da + db) + (da + db) = d by omega] at hmul
      · simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul,
          A, B, evalZOne_homogZ]
        exact hab
    have hr0 : d - (da + db) = 0 := by
      by_contra hr
      apply hX2_not_dvd
      have h1 : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) ∣ MvPolynomial.X 2 ^ (d - (da + db)) :=
        dvd_pow_self (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) hr
      exact dvd_trans h1 ⟨A * B, hG_eq⟩
    rw [hr0, pow_zero, one_mul] at hG_eq
    rcases hG_irr.isUnit_or_isUnit hG_eq with huA | huB
    · left
      have h := huA.map (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)])
      rwa [evalZOne_homogZ] at h
    · right
      have h := huB.map (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)])
      rwa [evalZOne_homogZ] at h

/-! ## 2. Coprime Polynomials in `ℂ[x, y]` Have Univariate Combinations in `ℂ[x]` and `ℂ[y]` -/

/-- If `f, g ∈ ℂ[x, y]` share no common non-unit factor in `ℂ[x, y]`, then there exist
`u, v ∈ ℂ[x, y]` and a nonzero `R ∈ ℂ[x]` with `u * f + v * g = R(x)`. -/
private lemma exists_univariate_X0_comb_of_coprime {f g : MvPolynomial (Fin 2) ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hcop : ∀ h : MvPolynomial (Fin 2) ℂ, h ∣ f → h ∣ g → IsUnit h) :
    ∃ (u v : MvPolynomial (Fin 2) ℂ) (R : Polynomial ℂ),
      R ≠ 0 ∧ u * f + v * g = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) R := by
  -- Identify `ℂ[x, y] ≃ₐ[ℂ] (ℂ[x])[y]` via `MvPolynomial.finSuccEquiv` + `pUnitAlgEquiv`.
  -- Actually, construct the explicit algebra equivalence `toPolyY : ℂ[x, y] ≃ₐ[ℂ] Polynomial (Polynomial ℂ)`.
  let toPolyY : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  let toX0 : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
  let fromPolyY : Polynomial (Polynomial ℂ) →+* MvPolynomial (Fin 2) ℂ :=
    Polynomial.eval₂RingHom toX0.toRingHom (MvPolynomial.X (1 : Fin 2))
  have hfrom_to : ∀ p : MvPolynomial (Fin 2) ℂ, fromPolyY (toPolyY p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp [toPolyY, fromPolyY, toX0, ← Polynomial.C_eq_algebraMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, ha]
      congr 1
      fin_cases i
      · simp [toPolyY, fromPolyY, toX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · simp [toPolyY, fromPolyY, toX0]
  have hto_from : ∀ P : Polynomial (Polynomial ℂ), toPolyY (fromPolyY P) = P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n q =>
      simp only [fromPolyY, toPolyY, toX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.head_cons]
      have hq : MvPolynomial.aeval ![Polynomial.C (Polynomial.X : Polynomial ℂ), (Polynomial.X : Polynomial (Polynomial ℂ))]
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) q) = Polynomial.C q := by
        induction q using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | monomial m c =>
          simp only [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, map_mul, map_pow,
            MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
            MvPolynomial.algebraMap_eq]
          rw [← Polynomial.C_eq_algebraMap, ← Polynomial.C_eq_algebraMap, ← Polynomial.C_pow,
            ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hq, Polynomial.C_mul_X_pow_eq_monomial]
  let K := FractionRing (Polynomial ℂ)
  let ι : Polynomial ℂ →+* K := algebraMap (Polynomial ℂ) K
  let liftK : Polynomial (Polynomial ℂ) →+* Polynomial K := Polynomial.mapRingHom ι
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) K
  let A : Polynomial (Polynomial ℂ) := toPolyY f
  let B : Polynomial (Polynomial ℂ) := toPolyY g
  have hA_ne : A ≠ 0 := fun h0 ↦ hf (by rw [← hfrom_to f, show toPolyY f = A from rfl, h0, map_zero])
  have hB_ne : B ≠ 0 := fun h0 ↦ hg (by rw [← hfrom_to g, show toPolyY g = B from rfl, h0, map_zero])
  let AK : Polynomial K := liftK A
  let BK : Polynomial K := liftK B
  -- Show `IsCoprime AK BK` in the Euclidean domain `Polynomial K`.
  have hcopK : IsCoprime AK BK := by
    set D := EuclideanDomain.gcd AK BK
    have hD_unit : IsUnit D := by
      by_contra hD_not_unit
      have hD_ne : D ≠ 0 := by
        intro h0
        have hAK0 : AK = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left AK BK)
        have hA0 : A = 0 := Polynomial.map_injective ι hι_inj (by simpa [liftK, AK] using hAK0)
        exact hA_ne hA0
      have hD_deg : 1 ≤ D.natDegree := by
        by_contra h0
        have hd0 : D.natDegree = 0 := by omega
        have hc0 : D.coeff 0 ≠ 0 := fun h ↦ hD_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
        exact hD_not_unit (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
          exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
      have hclear : ∃ (s : Polynomial ℂ) (P : Polynomial (Polynomial ℂ)),
          s ≠ 0 ∧ liftK P = Polynomial.C (ι s) * D := by
        have hex : ∀ j : ℕ, ∃ (a b : Polynomial ℂ), b ≠ 0 ∧ ι b * D.coeff j = ι a := by
          intro j
          obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) (D.coeff j)
          exact ⟨a, b.1, nonZeroDivisors.ne_zero b.2, by simpa [ι, mul_comm] using hab⟩
        choose num den hden hmul using hex
        let S : Polynomial ℂ := ∏ j ∈ D.support, den j
        have hS_ne : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden j
        let P : Polynomial (Polynomial ℂ) :=
          ∑ j ∈ D.support,
            Polynomial.C ((∏ k ∈ D.support.erase j, den k) * num j) * Polynomial.X ^ j
        refine ⟨S, P, hS_ne, ?_⟩
        ext j
        simp only [liftK, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul,
          P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
        by_cases hj : j ∈ D.support
        · rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (fun hnot ↦ absurd hj hnot)]
          simp only [↓reduceIte, mul_one, map_mul]
          have hS_split : S = (∏ k ∈ D.support.erase j, den k) * den j :=
            (Finset.prod_erase_mul D.support den hj).symm
          rw [hS_split, map_mul, mul_assoc, hmul j]
        · have hDj0 : D.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
          rw [hDj0, mul_zero]
          have hsum0 : (∑ x ∈ D.support,
              (∏ k ∈ D.support.erase x, den k) * num x * (if j = x then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by simp [show j ≠ x by intro h; subst h; exact hj hx]
          rw [hsum0, map_zero]
      obtain ⟨s, P, hs_ne, hP_eq⟩ := hclear
      -- Take an irreducible factor `Q` of `P` in the UFD `(ℂ[x])[y]` of positive `y`-degree.
      -- Better: `liftK P ∣ liftK A` and `liftK P ∣ liftK B` in `K[y]`!
      have hP_ne : P ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hP_eq
        exact (mul_ne_zero (Polynomial.C_ne_zero.mpr (by
          intro h; exact hs_ne (hι_inj (by rwa [map_zero])))) hD_ne) hP_eq.symm
      have hP_deg : 1 ≤ P.natDegree := by
        have h1 : (liftK P).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
        have hιs_ne : ι s ≠ 0 := fun h ↦ hs_ne (hι_inj (by rwa [map_zero]))
        rw [hP_eq, Polynomial.natDegree_C_mul hιs_ne] at h1
        omega
      -- Take an irreducible factor `Q` of `P` with `1 ≤ Q.natDegree` (by induction on `P.natDegree`).
      have hex_irr : ∃ Q : Polynomial (Polynomial ℂ), Irreducible Q ∧ 1 ≤ Q.natDegree ∧ Q ∣ P := by
        have hP_nu : ¬ IsUnit P := fun hu ↦ by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        -- Factor `P` into irreducibles in UFD `Polynomial (Polynomial ℂ)`.
        obtain ⟨factors, hfac_irr, hfac_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP_ne
        have hex_f : ∃ Q ∈ factors, 1 ≤ Q.natDegree := by
          by_contra hall; push Not at hall
          have hdeg0 : factors.prod.natDegree = 0 := by
            have hsub : ∀ l : Multiset (Polynomial (Polynomial ℂ)),
                (∀ Q ∈ l, Q.natDegree = 0) → l.prod.natDegree = 0 := by
              intro l hl
              induction l using Multiset.induction_on with
              | empty => simp
              | cons a s ih =>
                rw [Multiset.prod_cons]
                have ha0 : a.natDegree = 0 := hl a (Multiset.mem_cons_self a s)
                have hs0 : s.prod.natDegree = 0 := ih fun q hq ↦ hl q (Multiset.mem_cons_of_mem hq)
                exact le_antisymm (le_trans Polynomial.natDegree_mul_le (by omega)) (Nat.zero_le _)
            exact hsub factors fun Q hQ ↦ by have := hall Q hQ; omega
          rcases hfac_ass with ⟨u, hu⟩
          have hu0 : (u : Polynomial (Polynomial ℂ)).natDegree = 0 :=
            Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
          have hP0 : P.natDegree = 0 := by
            rw [← hu]
            exact le_antisymm (le_trans Polynomial.natDegree_mul_le (by omega)) (Nat.zero_le _)
          omega
        rcases hex_f with ⟨Q, hQ_mem, hQ_deg⟩
        have hQ_irr : Irreducible Q := (hfac_irr Q hQ_mem).irreducible
        have hQ_dvd : Q ∣ P := dvd_trans (Multiset.dvd_prod hQ_mem) hfac_ass.dvd
        exact ⟨Q, hQ_irr, hQ_deg, hQ_dvd⟩
      obtain ⟨Q, hQ_irr, hQ_deg, hQ_dvd⟩ := hex_irr
      -- `Q` is prime in `(ℂ[x])[y]`, and `liftK Q ∣ liftK A` and `liftK Q ∣ liftK B` in `K[y]`.
      -- Clearing denominators in `K[y]` gives `t₁ * A = Q * R₁` with `t₁ ∈ ℂ[x] \ {0}`,
      -- and since `Q` is irreducible of `y`-degree `≥ 1`, `Q ∤ C t₁`, so `Q ∣ A` and `Q ∣ B`!
      have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irr
      have hQ_not_dvd_C : ∀ t : Polynomial ℂ, t ≠ 0 → ¬ (Q ∣ Polynomial.C t) := by
        intro t ht ⟨R, hR⟩
        have hR_ne : R ≠ 0 := fun h0 ↦ (Polynomial.C_ne_zero.mpr ht) (by rw [hR, h0, mul_zero])
        have hdeg := congr_arg Polynomial.natDegree hR
        rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hQ_irr.ne_zero hR_ne] at hdeg
        omega
      have hlift_dvd_imp : ∀ M : Polynomial (Polynomial ℂ),
          D ∣ liftK M → Q ∣ M := by
        intro M ⟨E, hE⟩
        -- `liftK P = C (ι s) * D`, and `P = Q * P'`, so `liftK Q ∣ C (ι s) * liftK M` in `K[y]`.
        -- Better: `liftK M = D * E`, and `C (ι s) * D = liftK P = liftK Q * liftK P'`, wait:
        -- we want `liftK Q ∣ liftK M`! We know `D ∣ liftK M` and `liftK P = C (ι s) * D`,
        -- so `liftK Q ∣ liftK P ∣ C (ι s) * liftK M`? No, `liftK P ∣ C (ι s) * liftK M`!
        -- Wait: `C (ι s) * liftK M = C (ι s) * D * E = liftK P * E = liftK Q * (liftK P' * E)`!
        rcases hQ_dvd with ⟨P', hP'⟩
        let E' : Polynomial K := liftK P' * E
        have hmulE : Polynomial.C (ι s) * liftK M = liftK Q * E' := by
          calc Polynomial.C (ι s) * liftK M = (Polynomial.C (ι s) * D) * E := by rw [hE]; ring
            _ = liftK P * E := by rw [← hP_eq]
            _ = liftK Q * (liftK P' * E) := by rw [hP', map_mul]; ring
        -- Clear denominators of `E' ∈ K[y]`: `∃ t ≠ 0, liftK E₀ = C (ι t) * E'`.
        have hclearE : ∃ (t : Polynomial ℂ) (E₀ : Polynomial (Polynomial ℂ)),
            t ≠ 0 ∧ liftK E₀ = Polynomial.C (ι t) * E' := by
          have hex : ∀ j : ℕ, ∃ (a b : Polynomial ℂ), b ≠ 0 ∧ ι b * E'.coeff j = ι a := by
            intro j
            obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) (E'.coeff j)
            exact ⟨a, b.1, nonZeroDivisors.ne_zero b.2, by simpa [ι, mul_comm] using hab⟩
          choose num den hden hmul using hex
          let T : Polynomial ℂ := ∏ j ∈ E'.support, den j
          have hT_ne : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden j
          let E₀ : Polynomial (Polynomial ℂ) :=
            ∑ j ∈ E'.support,
              Polynomial.C ((∏ k ∈ E'.support.erase j, den k) * num j) * Polynomial.X ^ j
          refine ⟨T, E₀, hT_ne, ?_⟩
          ext j
          simp only [liftK, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul,
            E₀, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
          by_cases hj : j ∈ E'.support
          · rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (fun hnot ↦ absurd hj hnot)]
            simp only [↓reduceIte, mul_one, map_mul]
            have hT_split : T = (∏ k ∈ E'.support.erase j, den k) * den j :=
              (Finset.prod_erase_mul E'.support den hj).symm
            rw [hT_split, map_mul, mul_assoc, hmul j]
          · have hEj0 : E'.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
            rw [hEj0, mul_zero]
            have hsum0 : (∑ x ∈ E'.support,
                (∏ k ∈ E'.support.erase x, den k) * num x * (if j = x then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by simp [show j ≠ x by intro h; subst h; exact hj hx]
            rw [hsum0, map_zero]
        obtain ⟨t, E₀, ht_ne, hE₀_eq⟩ := hclearE
        have hlift_eq : liftK (Polynomial.C (t * s) * M) = liftK (Q * E₀) := by
          simp only [liftK, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C]
          calc Polynomial.C (ι t) * Polynomial.C (ι s) * Polynomial.map ι M
              = Polynomial.C (ι t) * (Polynomial.C (ι s) * liftK M) := by rw [mul_assoc]; rfl
            _ = Polynomial.C (ι t) * (liftK Q * E') := by rw [hmulE]
            _ = liftK Q * (Polynomial.C (ι t) * E') := by ring
            _ = liftK Q * liftK E₀ := by rw [← hE₀_eq]
        have hring_eq : Polynomial.C (t * s) * M = Q * E₀ :=
          Polynomial.map_injective ι hι_inj hlift_eq
        have hdvd_tsM : Q ∣ Polynomial.C (t * s) * M := ⟨E₀, hring_eq⟩
        exact (hQ_prime.dvd_or_dvd hdvd_tsM).resolve_left (hQ_not_dvd_C (t * s) (mul_ne_zero ht_ne hs_ne))
      have hQA : Q ∣ A := hlift_dvd_imp A (EuclideanDomain.gcd_dvd_left AK BK)
      have hQB : Q ∣ B := hlift_dvd_imp B (EuclideanDomain.gcd_dvd_right AK BK)
      -- Map `Q` back to `ℂ[x, y]` via `fromPolyY`, contradicting `hcop`!
      have hQf : fromPolyY Q ∣ f := by
        rcases hQA with ⟨R, hR⟩
        exact ⟨fromPolyY R, by rw [← hfrom_to f, show toPolyY f = A from rfl, hR, map_mul]⟩
      have hQg : fromPolyY Q ∣ g := by
        rcases hQB with ⟨R, hR⟩
        exact ⟨fromPolyY R, by rw [← hfrom_to g, show toPolyY g = B from rfl, hR, map_mul]⟩
      have huQ : IsUnit (fromPolyY Q) := hcop (fromPolyY Q) hQf hQg
      have huQ' : IsUnit Q := by
        have h := huQ.map toPolyY
        rwa [hto_from] at h
      exact hQ_irr.not_isUnit huQ'
    rcases hD_unit with ⟨uD, huD⟩
    refine ⟨(↑(uD⁻¹) : Polynomial K) * EuclideanDomain.gcdA AK BK,
      (↑(uD⁻¹) : Polynomial K) * EuclideanDomain.gcdB AK BK, ?_⟩
    have hgab : D = AK * EuclideanDomain.gcdA AK BK + BK * EuclideanDomain.gcdB AK BK :=
      EuclideanDomain.gcd_eq_gcd_ab AK BK
    calc (↑(uD⁻¹) : Polynomial K) * EuclideanDomain.gcdA AK BK * AK +
        (↑(uD⁻¹) : Polynomial K) * EuclideanDomain.gcdB AK BK * BK
        = (↑(uD⁻¹) : Polynomial K) * (AK * EuclideanDomain.gcdA AK BK + BK * EuclideanDomain.gcdB AK BK) := by ring
      _ = (↑(uD⁻¹) : Polynomial K) * D := by rw [← hgab]
      _ = (↑(uD⁻¹) : Polynomial K) * ↑uD := by rw [huD]
      _ = 1 := Units.inv_mul uD
  -- From `IsCoprime AK BK`, obtain `UK * AK + VK * BK = 1` in `K[y]` and clear denominators!
  rcases hcopK with ⟨UK, VK, hUV⟩
  have hclearUV : ∀ E : Polynomial K, ∃ (t : Polynomial ℂ) (E₀ : Polynomial (Polynomial ℂ)),
      t ≠ 0 ∧ liftK E₀ = Polynomial.C (ι t) * E := by
    intro E
    have hex : ∀ j : ℕ, ∃ (a b : Polynomial ℂ), b ≠ 0 ∧ ι b * E.coeff j = ι a := by
      intro j
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) (E.coeff j)
      exact ⟨a, b.1, nonZeroDivisors.ne_zero b.2, by simpa [ι, mul_comm] using hab⟩
    choose num den hden hmul using hex
    let T : Polynomial ℂ := ∏ j ∈ E.support, den j
    have hT_ne : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden j
    let E₀ : Polynomial (Polynomial ℂ) :=
      ∑ j ∈ E.support,
        Polynomial.C ((∏ k ∈ E.support.erase j, den k) * num j) * Polynomial.X ^ j
    refine ⟨T, E₀, hT_ne, ?_⟩
    ext j
    simp only [liftK, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      E₀, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    by_cases hj : j ∈ E.support
    · rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (fun hnot ↦ absurd hj hnot)]
      simp only [↓reduceIte, mul_one, map_mul]
      have hT_split : T = (∏ k ∈ E.support.erase j, den k) * den j :=
        (Finset.prod_erase_mul E.support den hj).symm
      rw [hT_split, map_mul, mul_assoc, hmul j]
    · have hEj0 : E.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [hEj0, mul_zero]
      have hsum0 : (∑ x ∈ E.support,
          (∏ k ∈ E.support.erase x, den k) * num x * (if j = x then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [show j ≠ x by intro h; subst h; exact hj hx]
      rw [hsum0, map_zero]
  obtain ⟨s₁, U₀, hs₁, hU₀⟩ := hclearUV UK
  obtain ⟨s₂, V₀, hs₂, hV₀⟩ := hclearUV VK
  have hlift_comb : liftK (Polynomial.C s₂ * U₀ * A + Polynomial.C s₁ * V₀ * B) =
      liftK (Polynomial.C (s₁ * s₂)) := by
    simp only [liftK, map_add, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C]
    calc Polynomial.C (ι s₂) * liftK U₀ * AK + Polynomial.C (ι s₁) * liftK V₀ * BK
        = Polynomial.C (ι s₂) * (Polynomial.C (ι s₁) * UK) * AK +
          Polynomial.C (ι s₁) * (Polynomial.C (ι s₂) * VK) * BK := by rw [hU₀, hV₀]
      _ = Polynomial.C (ι s₁) * Polynomial.C (ι s₂) * (UK * AK + VK * BK) := by ring
      _ = Polynomial.C (ι s₁) * Polynomial.C (ι s₂) := by rw [hUV, mul_one]
  have hring_comb : Polynomial.C s₂ * U₀ * A + Polynomial.C s₁ * V₀ * B =
      Polynomial.C (s₁ * s₂) :=
    Polynomial.map_injective ι hι_inj hlift_comb
  have hback := congr_arg fromPolyY hring_comb
  simp only [map_add, map_mul] at hback
  have hfA : fromPolyY A = f := hfrom_to f
  have hgB : fromPolyY B = g := hfrom_to g
  rw [hfA, hgB] at hback
  refine ⟨fromPolyY (Polynomial.C s₂ * U₀), fromPolyY (Polynomial.C s₁ * V₀), s₁ * s₂,
    mul_ne_zero hs₁ hs₂, ?_⟩
  rw [← map_mul, ← map_mul] at hback
  rw [hback]
  simp [fromPolyY, toX0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

/-- Swapping `X 0` and `X 1` in `exists_univariate_X0_comb_of_coprime` yields a nonzero
univariate combination in `X 1`. -/
private lemma exists_univariate_X1_comb_of_coprime {f g : MvPolynomial (Fin 2) ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hcop : ∀ h : MvPolynomial (Fin 2) ℂ, h ∣ f → h ∣ g → IsUnit h) :
    ∃ (u v : MvPolynomial (Fin 2) ℂ) (S : Polynomial ℂ),
      S ≠ 0 ∧ u * f + v * g = Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) S := by
  let swap : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
  have hsf : swap f ≠ 0 := fun h0 ↦ hf (swap.injective (by rwa [map_zero]))
  have hsg : swap g ≠ 0 := fun h0 ↦ hg (swap.injective (by rwa [map_zero]))
  have hcop' : ∀ h : MvPolynomial (Fin 2) ℂ, h ∣ swap f → h ∣ swap g → IsUnit h := by
    intro h ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    have h1 : swap.symm h ∣ f := ⟨swap.symm q₁, by
      have := congr_arg swap.symm hq₁; simpa using this⟩
    have h2 : swap.symm h ∣ g := ⟨swap.symm q₂, by
      have := congr_arg swap.symm hq₂; simpa using this⟩
    have hu := hcop (swap.symm h) h1 h2
    simpa using hu.map swap.toRingHom
  obtain ⟨u, v, S, hS, hcomb⟩ :=
    exists_univariate_X0_comb_of_coprime hsf hsg hcop'
  have hback := congr_arg swap.symm hcomb
  simp only [map_add, map_mul, AlgEquiv.symm_apply_apply] at hback
  refine ⟨swap.symm u, swap.symm v, S, hS, ?_⟩
  rw [hback]
  have hX : swap.symm (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 1 := by
    simp [swap]
  have hsw : ∀ P : Polynomial ℂ,
      swap.symm (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P) =
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, map_mul, map_pow,
        ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, hX]
  exact hsw S

/-! ## 3. No Common Non-Unit Formal Divisor of Coprime Polynomials -/

/-- If `p ∈ ℂ[[x, y]]` has `constantCoeff p = 0` and divides both `f` and `g` (where `f, g ∈ ℂ[x, y]`
are coprime), then `False`. -/
private lemma not_dvd_coprime_mvPoly {f g : MvPolynomial (Fin 2) ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hcop : ∀ h : MvPolynomial (Fin 2) ℂ, h ∣ f → h ∣ g → IsUnit h)
    {p : MvPowerSeries (Fin 2) ℂ} (hp0 : constantCoeff p = 0)
    (hpf : p ∣ mvPolyToPowerSeries f) (hpg : p ∣ mvPolyToPowerSeries g) : False := by
  obtain ⟨u, v, R, hR_ne, hR_eq⟩ := exists_univariate_X0_comb_of_coprime hf hg hcop
  obtain ⟨u', v', S, hS_ne, hS_eq⟩ := exists_univariate_X1_comb_of_coprime hf hg hcop
  -- Write `R(T) = T^r * R₀(T)` with `R₀(0) ≠ 0`, so `R₀(X₀)` is a unit in `ℂ[[x, y]]`, hence `p ∣ X₀^r`.
  have hpoly_fac : ∀ (P : Polynomial ℂ), P ≠ 0 →
      ∃ (r : ℕ) (P₀ : Polynomial ℂ), P₀.eval 0 ≠ 0 ∧ P = Polynomial.X ^ r * P₀ := by
    intro P hP
    set r := P.rootMultiplicity 0
    obtain ⟨P₀, hP₀⟩ := Polynomial.pow_rootMultiplicity_dvd P 0
    rw [map_zero, sub_zero] at hP₀
    refine ⟨r, P₀, ?_, hP₀⟩
    intro h0
    obtain ⟨P₁, hP₁⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    rw [map_zero, sub_zero] at hP₁
    have hdvd : (Polynomial.X - Polynomial.C (0 : ℂ)) ^ (r + 1) ∣ P := by
      rw [map_zero, sub_zero]
      exact ⟨P₁, by rw [hP₀, hP₁, pow_succ]; ring⟩
    have := (Polynomial.le_rootMultiplicity_iff hP).mpr hdvd
    omega
  obtain ⟨r, R₀, hR₀_ne, hR_fac⟩ := hpoly_fac R hR_ne
  obtain ⟨s, S₀, hS₀_ne, hS_fac⟩ := hpoly_fac S hS_ne
  have hX0_alg : mvPolyToPSAlgHom (MvPolynomial.X 0) = X 0 := by
    ext e; change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 0)
    rw [MvPolynomial.coeff_X, coeff_X_eq]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  have hX1_alg : mvPolyToPSAlgHom (MvPolynomial.X 1) = X 1 := by
    ext e; change (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 1)
    rw [MvPolynomial.coeff_X, coeff_X_eq]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  have haeval_cc : ∀ (j : Fin 2) (P : Polynomial ℂ),
      constantCoeff (mvPolyToPowerSeries (Polynomial.aeval (MvPolynomial.X j) P)) = P.eval 0 := by
    intro j P
    induction P using Polynomial.induction_on' with
    | add a b ha hb =>
      change constantCoeff (mvPolyToPSAlgHom (Polynomial.aeval (MvPolynomial.X j) (a + b))) = _
      simp only [map_add, Polynomial.eval_add]
      exact congr_arg₂ (· + ·) ha hb
    | monomial n c =>
      change constantCoeff (mvPolyToPSAlgHom (Polynomial.aeval (MvPolynomial.X j)
        (Polynomial.monomial n c))) = _
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        map_mul, map_pow, AlgHom.commutes]
      have hccC : constantCoeff (algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c) = c := constantCoeff_C c
      rw [hccC]
      have hj : constantCoeff (mvPolyToPSAlgHom (MvPolynomial.X j)) = 0 := by
        fin_cases j
        · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hX0_alg, constantCoeff_X]
        · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hX1_alg, constantCoeff_X]
      rw [hj]
  have hp_dvd_R : p ∣ mvPolyToPowerSeries (Polynomial.aeval (MvPolynomial.X 0) R) := by
    rw [← hR_eq]
    change p ∣ mvPolyToPSAlgHom (u * f + v * g)
    rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right hpf _) (dvd_mul_of_dvd_right hpg _)
  have hp_dvd_S : p ∣ mvPolyToPowerSeries (Polynomial.aeval (MvPolynomial.X 1) S) := by
    rw [← hS_eq]
    change p ∣ mvPolyToPSAlgHom (u' * f + v' * g)
    rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right hpf _) (dvd_mul_of_dvd_right hpg _)
  have hR₀_unit : IsUnit (mvPolyToPowerSeries (Polynomial.aeval (MvPolynomial.X 0) R₀)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, haeval_cc 0 R₀]
    exact isUnit_iff_ne_zero.mpr hR₀_ne
  have hS₀_unit : IsUnit (mvPolyToPowerSeries (Polynomial.aeval (MvPolynomial.X 1) S₀)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, haeval_cc 1 S₀]
    exact isUnit_iff_ne_zero.mpr hS₀_ne
  have hp_dvd_X0r : p ∣ (X 0 : MvPowerSeries (Fin 2) ℂ) ^ r := by
    rw [hR_fac, map_mul, map_pow, Polynomial.aeval_X] at hp_dvd_R
    change p ∣ mvPolyToPSAlgHom (MvPolynomial.X 0 ^ r * Polynomial.aeval (MvPolynomial.X 0) R₀) at hp_dvd_R
    rw [map_mul, map_pow, hX0_alg] at hp_dvd_R
    rcases hR₀_unit with ⟨uR, huR⟩
    rcases hp_dvd_R with ⟨q, hq⟩
    refine ⟨q * (↑(uR⁻¹) : MvPowerSeries (Fin 2) ℂ), ?_⟩
    have h1 := congr_arg (· * (↑(uR⁻¹) : MvPowerSeries (Fin 2) ℂ)) hq
    change (X 0 : MvPowerSeries (Fin 2) ℂ) ^ r *
      mvPolyToPowerSeries (Polynomial.aeval (MvPolynomial.X 0) R₀) *
      (↑(uR⁻¹) : MvPowerSeries (Fin 2) ℂ) = _ at h1
    rw [mul_assoc, ← huR, Units.mul_inv, mul_one] at h1
    linear_combination h1
  have hp_dvd_X1s : p ∣ (X 1 : MvPowerSeries (Fin 2) ℂ) ^ s := by
    rw [hS_fac, map_mul, map_pow, Polynomial.aeval_X] at hp_dvd_S
    change p ∣ mvPolyToPSAlgHom (MvPolynomial.X 1 ^ s * Polynomial.aeval (MvPolynomial.X 1) S₀) at hp_dvd_S
    rw [map_mul, map_pow, hX1_alg] at hp_dvd_S
    rcases hS₀_unit with ⟨uS, huS⟩
    rcases hp_dvd_S with ⟨q, hq⟩
    refine ⟨q * (↑(uS⁻¹) : MvPowerSeries (Fin 2) ℂ), ?_⟩
    have h1 := congr_arg (· * (↑(uS⁻¹) : MvPowerSeries (Fin 2) ℂ)) hq
    change (X 1 : MvPowerSeries (Fin 2) ℂ) ^ s *
      mvPolyToPowerSeries (Polynomial.aeval (MvPolynomial.X 1) S₀) *
      (↑(uS⁻¹) : MvPowerSeries (Fin 2) ℂ) = _ at h1
    rw [mul_assoc, ← huS, Units.mul_inv, mul_one] at h1
    linear_combination h1
  -- Since `constantCoeff p = 0` and `p ∣ X₀^r`, we must have `X₀ ∣ p`, hence `X₀ ∣ X₁^s`, impossible!
  have hX0_dvd_p : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ p := by
    by_contra hnot
    rcases hp_dvd_X0r with ⟨q, hq⟩
    have hX0r_dvd_q : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ r ∣ q :=
      X0_pow_dvd_mul_of_not_dvd hnot ⟨1, by rw [mul_one, hq]⟩
    rcases hX0r_dvd_q with ⟨w, hw⟩
    have h1 : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ r * 1 =
        (X 0 : MvPowerSeries (Fin 2) ℂ) ^ r * (p * w) := by
      conv_lhs => rw [mul_one, hq, hw]
      ring
    have hpw : 1 = p * w := X0_pow_mul_cancel h1
    have hcc := congr_arg constantCoeff hpw
    rw [map_one, map_mul, hp0, zero_mul] at hcc
    exact one_ne_zero hcc
  have hX0_dvd_X1s : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ (X 1 : MvPowerSeries (Fin 2) ℂ) ^ s :=
    dvd_trans hX0_dvd_p hp_dvd_X1s
  have h0 := (X0_dvd_iff _).mp hX0_dvd_X1s s
  change coeff (Finsupp.single 1 s) ((X 1 : MvPowerSeries (Fin 2) ℂ) ^ s) = 0 at h0
  rw [X_pow_eq, coeff_monomial] at h0; simp only [↓reduceIte] at h0
  exact one_ne_zero h0

/-! ## 4. Main Theorem: Theorem 1.1(2) (`3 ≤ k`) -/

/-- **Theorem 1.1(2) (Full)**: If `ω` is a saturated degree-`m` (`m ≥ 1`) foliation on `ℂℙ²`
which is logarithmic with respect to a reduced non-dicritical curve `F = ∏_{i : Fin k} F_i`
of degree `m + 2` (`F_i` irreducible homogeneous of degree `d_i > 0`), then `3 ≤ k`. -/
theorem theorem_1_1_part2_ge_three {m : ℕ} (hm : 1 ≤ m)
    (ω : HomogOneForm m) (_hsat : ω.IsSaturated)
    (F : MvPolynomial (Fin 3) ℂ) (hF_hom : F.IsHomogeneous (m + 2))
    (hnd : ω.IsNonDicriticalCurve F)
    (k : ℕ) (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_prod : F = ∏ i : Fin k, F_i i)
    (hlog : ω.IsLogarithmic k F_i d_i) :
    3 ≤ k := by
  by_contra hlt
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hlog with ⟨lam, hlam_ne, hlam_sum, hωA, hωB, hωC⟩
  rcases hk_cases with rfl | rfl | rfl
  · -- Case `k = 0`: `F = 1` has degree `0 ≠ m + 2`.
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h_prod
    have h0 := hF_hom (by rw [h_prod, MvPolynomial.coeff_one]; exact one_ne_zero : (F.coeff 0) ≠ 0)
    simp at h0
  · -- Case `k = 1`: `lam 0 * d_i 0 = 0`, contradicting `lam 0 ≠ 0` and `0 < d_i 0`.
    simp only [Fin.sum_univ_one] at hlam_sum
    rcases mul_eq_zero.mp hlam_sum with h0 | hd0
    · exact hlam_ne 0 h0
    · exact (Nat.cast_ne_zero.mpr (by have := h_deg_pos 0; omega)) hd0
  · -- Case `k = 2`: construct an infinite pencil of formal separatrices at `p ∈ {F₀ = F₁ = 0}`.
    set F₀ := F_i 0
    set F₁ := F_i 1
    set d₀ := d_i 0
    set d₁ := d_i 1
    have hd₀ : 1 ≤ d₀ := h_deg_pos 0
    have hd₁ : 1 ≤ d₁ := h_deg_pos 1
    have hF_eq : F = F₀ * F₁ := by simpa [Fin.prod_univ_two] using h_prod
    have hbal : lam 0 * (d₀ : ℂ) + lam 1 * (d₁ : ℂ) = 0 := by
      simpa [Fin.sum_univ_two] using hlam_sum
    have hA_eq : ω.A = MvPolynomial.C (lam 0) * F₁ * MvPolynomial.pderiv 0 F₀ +
        MvPolynomial.C (lam 1) * F₀ * MvPolynomial.pderiv 0 F₁ := by
      rw [hωA, Fin.sum_univ_two]
      have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      simp [he0, he1, F₀, F₁]
    have hB_eq : ω.B = MvPolynomial.C (lam 0) * F₁ * MvPolynomial.pderiv 1 F₀ +
        MvPolynomial.C (lam 1) * F₀ * MvPolynomial.pderiv 1 F₁ := by
      rw [hωB, Fin.sum_univ_two]
      have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      simp [he0, he1, F₀, F₁]
    have hC_eq : ω.C = MvPolynomial.C (lam 0) * F₁ * MvPolynomial.pderiv 2 F₀ +
        MvPolynomial.C (lam 1) * F₀ * MvPolynomial.pderiv 2 F₁ := by
      rw [hωC, Fin.sum_univ_two]
      have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      simp [he0, he1, F₀, F₁]
    -- By Projective Bézout, `F₀` and `F₁` share a common projective root `p ≠ 0`.
    obtain ⟨p, hp0, hF₀p, hF₁p⟩ :=
      exists_common_projective_root hd₀ hd₁ (h_hom 0) (h_hom 1) (h_irred 0).ne_zero (h_irred 1).ne_zero
    have hFp : MvPolynomial.eval p F = 0 := by rw [hF_eq, map_mul, hF₀p, zero_mul]
    have hsing : ω.IsSingularAt p := by
      refine ⟨hp0, ?_, ?_, ?_⟩
      · rw [hA_eq]; simp [F₀, F₁, hF₀p, hF₁p]
      · rw [hB_eq]; simp [F₀, F₁, hF₀p, hF₁p]
      · rw [hC_eq]; simp [F₀, F₁, hF₀p, hF₁p]
    obtain ⟨M, hMdet, hMcol, hMnd⟩ := hnd.2.2.2 p hFp hsing
    -- Pull `F₀, F₁` back to affine coordinates `(x, y)` via `M`.
    let f₀ : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) F₀
    let f₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (chartLinearSubst M) F₁
    have hchart_eq_lin : ∀ P : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.aeval (chartLinearSubst M) P =
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)]
            (linAlgHom3 M P) := by
      intro P
      apply MvPolynomial.funext; intro u
      rw [mvEval_aeval_eq, mvEval_aeval_eq]
      have harg1 : (fun i ↦ MvPolynomial.eval u
          (![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)] i)) =
          ![u 0, u 1, 1] := by funext i; fin_cases i <;> simp
      rw [harg1, eval_linAlgHom3]
      have harg2 : (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i)) =
          M.mulVec ![u 0, u 1, 1] := by
        funext i
        simp only [chartLinearSubst, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_one]
      rw [harg2]
    have hG₀_irr : Irreducible (linAlgHom3 M F₀) := by
      -- `linAlgHom3 M` is a ring automorphism with inverse `linAlgHom3 M⁻¹`.
      have hinv : ∀ Q, linAlgHom3 M⁻¹ (linAlgHom3 M Q) = Q := fun Q ↦ by
        rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M hMdet,
          linAlgHom3_one, AlgHom.id_apply]
      have hinv' : ∀ Q, linAlgHom3 M (linAlgHom3 M⁻¹ Q) = Q := fun Q ↦ by
        rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.nonsing_inv_mul M hMdet,
          linAlgHom3_one, AlgHom.id_apply]
      refine ⟨fun hu ↦ (h_irred 0).not_isUnit (by simpa [hinv] using hu.map (linAlgHom3 M⁻¹)),
        fun a b hab ↦ ?_⟩
      have h1 := congr_arg (linAlgHom3 M⁻¹) hab
      rw [hinv, map_mul] at h1
      rcases (h_irred 0).isUnit_or_isUnit h1 with hu | hu
      · left; simpa [hinv'] using hu.map (linAlgHom3 M)
      · right; simpa [hinv'] using hu.map (linAlgHom3 M)
    have hG₁_irr : Irreducible (linAlgHom3 M F₁) := by
      have hinv : ∀ Q, linAlgHom3 M⁻¹ (linAlgHom3 M Q) = Q := fun Q ↦ by
        rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M hMdet,
          linAlgHom3_one, AlgHom.id_apply]
      have hinv' : ∀ Q, linAlgHom3 M (linAlgHom3 M⁻¹ Q) = Q := fun Q ↦ by
        rw [← AlgHom.comp_apply, linAlgHom3_comp, Matrix.nonsing_inv_mul M hMdet,
          linAlgHom3_one, AlgHom.id_apply]
      refine ⟨fun hu ↦ (h_irred 1).not_isUnit (by simpa [hinv] using hu.map (linAlgHom3 M⁻¹)),
        fun a b hab ↦ ?_⟩
      have h1 := congr_arg (linAlgHom3 M⁻¹) hab
      rw [hinv, map_mul] at h1
      rcases (h_irred 1).isUnit_or_isUnit h1 with hu | hu
      · left; simpa [hinv'] using hu.map (linAlgHom3 M)
      · right; simpa [hinv'] using hu.map (linAlgHom3 M)
    have hM001 : M.mulVec ![0, 0, 1] = p := by
      funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hMcol i]
    have hf₀_irr : Irreducible f₀ := by
      rw [show f₀ = _ from hchart_eq_lin F₀]
      exact irreducible_dehomogZ_of_eval_zero hd₀ (isHomogeneous_linAlgHom3 M (h_hom 0))
        hG₀_irr (by rw [eval_linAlgHom3, hM001]; exact hF₀p)
    have hf₁_irr : Irreducible f₁ := by
      rw [show f₁ = _ from hchart_eq_lin F₁]
      exact irreducible_dehomogZ_of_eval_zero hd₁ (isHomogeneous_linAlgHom3 M (h_hom 1))
        hG₁_irr (by rw [eval_linAlgHom3, hM001]; exact hF₁p)
    -- `f₀` and `f₁` are not associated (since `F = F₀ * F₁` is squarefree!).
    have hnot_ass : ¬ Associated f₀ f₁ := by
      rintro ⟨u, hu⟩
      have ⟨hc0, hnil⟩ := MvPolynomial.isUnit_iff.mp u.isUnit
      set c : ℂ := (u : MvPolynomial (Fin 2) ℂ).coeff 0
      have hcu : MvPolynomial.C c = (u : MvPolynomial (Fin 2) ℂ) := by
        ext e; by_cases he : e = 0
        · subst he; simp [c]
        · simp [MvPolynomial.coeff_C, Ne.symm he, (hnil e he).eq_zero]
      -- `f₀ * C c = f₁`, so `linAlgHom3 M F₀` and `linAlgHom3 M F₁` are associated!
      have hG₀_eq_mul : MvPolynomial.X 2 ^ (d₁ - d₀) * (linAlgHom3 M F₀ * MvPolynomial.C c) =
          MvPolynomial.X 2 ^ (d₀ - d₁) * linAlgHom3 M F₁ := by
        apply eq_of_isHomogeneous_evalZOne_eq (d := max d₀ d₁)
        · have hX2 : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
            MvPolynomial.isHomogeneous_X _ _
          have h1 := (hX2.pow (d₁ - d₀)).mul ((isHomogeneous_linAlgHom3 M (h_hom 0)).mul
            (MvPolynomial.isHomogeneous_C _ c))
          rwa [one_mul, add_zero, show d₁ - d₀ + d₀ = max d₀ d₁ by omega] at h1
        · have hX2 : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
            MvPolynomial.isHomogeneous_X _ _
          have h1 := (hX2.pow (d₀ - d₁)).mul (isHomogeneous_linAlgHom3 M (h_hom 1))
          rwa [one_mul, show d₀ - d₁ + d₁ = max d₀ d₁ by omega] at h1
        · simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul,
            MvPolynomial.algebraMap_eq, ← hchart_eq_lin]
          rw [hcu]
          exact hu
      -- `X 2` divides neither `linAlgHom3 M F₀` nor `linAlgHom3 M F₁`, so `d₀ = d₁` and `F₀ * C c = F₁`.
      have hX2_nd0 : ¬ (MvPolynomial.X (2 : Fin 3) ∣ linAlgHom3 M F₀) := by
        rintro ⟨Q, hQ⟩
        rcases hG₀_irr.isUnit_or_isUnit hQ with huX | huQ
        · have h0 := huX.map (MvPolynomial.eval (0 : Fin 3 → ℂ)); simp at h0
        · have ⟨ha0, hnilQ⟩ := MvPolynomial.isUnit_iff.mp huQ
          have haQ : MvPolynomial.C (Q.coeff 0) = Q := by
            ext e; by_cases he : e = 0
            · subst he; simp
            · simp [MvPolynomial.coeff_C, Ne.symm he, (hnilQ e he).eq_zero]
          have h1 := congr_arg (MvPolynomial.eval ![0, 0, 1]) hQ
          rw [eval_linAlgHom3, hM001, hF₀p, map_mul, ← haQ, MvPolynomial.eval_X,
            MvPolynomial.eval_C] at h1
          simp at h1; exact ha0.ne_zero h1.symm
      have hX2_nd1 : ¬ (MvPolynomial.X (2 : Fin 3) ∣ linAlgHom3 M F₁) := by
        rintro ⟨Q, hQ⟩
        rcases hG₁_irr.isUnit_or_isUnit hQ with huX | huQ
        · have h0 := huX.map (MvPolynomial.eval (0 : Fin 3 → ℂ)); simp at h0
        · have ⟨ha0, hnilQ⟩ := MvPolynomial.isUnit_iff.mp huQ
          have haQ : MvPolynomial.C (Q.coeff 0) = Q := by
            ext e; by_cases he : e = 0
            · subst he; simp
            · simp [MvPolynomial.coeff_C, Ne.symm he, (hnilQ e he).eq_zero]
          have h1 := congr_arg (MvPolynomial.eval ![0, 0, 1]) hQ
          rw [eval_linAlgHom3, hM001, hF₁p, map_mul, ← haQ, MvPolynomial.eval_X,
            MvPolynomial.eval_C] at h1
          simp at h1; exact ha0.ne_zero h1.symm
      have hd_eq : d₀ = d₁ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hX2_dvd : MvPolynomial.X (2 : Fin 3) ∣ linAlgHom3 M F₁ := by
            have h0 : d₀ - d₁ = 0 := by omega
            rw [h0, pow_zero, one_mul] at hG₀_eq_mul
            exact dvd_trans (dvd_pow_self _ (by omega)) ⟨_, hG₀_eq_mul.symm⟩
          exact hX2_nd1 hX2_dvd
        · have hX2_dvd : MvPolynomial.X (2 : Fin 3) ∣ linAlgHom3 M F₀ * MvPolynomial.C c := by
            have h0 : d₁ - d₀ = 0 := by omega
            rw [h0, pow_zero, one_mul] at hG₀_eq_mul
            exact dvd_trans (dvd_pow_self _ (by omega)) ⟨_, hG₀_eq_mul⟩
          have hX2_dvd0 : MvPolynomial.X (2 : Fin 3) ∣ linAlgHom3 M F₀ := by
            rcases hX2_dvd with ⟨Q, hQ⟩
            refine ⟨Q * MvPolynomial.C c⁻¹, ?_⟩
            have h1 := congr_arg (· * MvPolynomial.C c⁻¹) hQ
            rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hc0.ne_zero, map_one, mul_one] at h1
            linear_combination h1
          exact hX2_nd0 hX2_dvd0
      rw [hd_eq, Nat.sub_self, pow_zero, one_mul, one_mul] at hG₀_eq_mul
      have hF₀_eq : F₀ * MvPolynomial.C c = F₁ := by
        have h1 := congr_arg (linAlgHom3 M⁻¹) hG₀_eq_mul
        simp only [map_mul, ← AlgHom.comp_apply, linAlgHom3_comp, Matrix.mul_nonsing_inv M hMdet,
          linAlgHom3_one, AlgHom.id_apply] at h1
        rw [show linAlgHom3 M⁻¹ (MvPolynomial.C c) = MvPolynomial.C c from
          AlgHom.commutes (linAlgHom3 M⁻¹) c] at h1
        exact h1
      have hsq : F₀ * F₀ ∣ F := ⟨MvPolynomial.C c, by rw [hF_eq, ← hF₀_eq]; ring⟩
      exact (h_irred 0).not_isUnit (hnd.2.1 F₀ hsq)
    -- Therefore `f₀ ^ d₁` and `f₁ ^ d₀` are coprime in the UFD `ℂ[x, y]`.
    have hcop_pow : ∀ h : MvPolynomial (Fin 2) ℂ, h ∣ f₀ ^ d₁ → h ∣ f₁ ^ d₀ → IsUnit h := by
      intro h h0 h1
      by_contra hnu
      have hh0 : h ≠ 0 := fun hz ↦ pow_ne_zero d₁ hf₀_irr.ne_zero (zero_dvd_iff.mp (hz ▸ h0))
      obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hh0
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hq0 : q ∣ f₀ := hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd h0)
      have hq1 : q ∣ f₁ := hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd h1)
      have hass0 : Associated q f₀ := by
        rcases hq0 with ⟨u, hu⟩
        have hu' : IsUnit u := (hf₀_irr.isUnit_or_isUnit hu).resolve_left hq_irr.not_isUnit
        exact ⟨hu'.unit, hu.symm⟩
      have hass1 : Associated q f₁ := by
        rcases hq1 with ⟨u, hu⟩
        have hu' : IsUnit u := (hf₁_irr.isUnit_or_isUnit hu).resolve_left hq_irr.not_isUnit
        exact ⟨hu'.unit, hu.symm⟩
      exact hnot_ass (hass0.symm.trans hass1)
    -- Express `ω.chartA M` and `ω.chartB M` in terms of `f₀, f₁`.
    let aPoly : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (lam 0) * f₁ * MvPolynomial.pderiv 0 f₀ +
      MvPolynomial.C (lam 1) * f₀ * MvPolynomial.pderiv 0 f₁
    let bPoly : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (lam 0) * f₁ * MvPolynomial.pderiv 1 f₀ +
      MvPolynomial.C (lam 1) * f₀ * MvPolynomial.pderiv 1 f₁
    have hchartA : ω.chartA M = mvPolyToPowerSeries aPoly := by
      unfold HomogOneForm.chartA
      congr 1
      rw [hA_eq, hB_eq, hC_eq]
      simp only [aPoly, f₀, f₁, pderiv_chartLinearSubst', map_add, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        show (0 : Fin 2).castSucc = 0 from rfl]
      ring
    have hchartB : ω.chartB M = mvPolyToPowerSeries bPoly := by
      unfold HomogOneForm.chartB
      congr 1
      rw [hA_eq, hB_eq, hC_eq]
      simp only [bPoly, f₀, f₁, pderiv_chartLinearSubst', map_add, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        show (1 : Fin 2).castSucc = 1 from rfl]
      ring
    -- For every `α ∈ ℂ`, `H_α = f₀^{d₁} - C α * f₁^{d₀}` is nonzero, vanishes at `(0, 0)`,
    -- and is invariant under `(aPoly, bPoly)`.
    let HPoly : ℂ → MvPolynomial (Fin 2) ℂ := fun α ↦ f₀ ^ d₁ - MvPolynomial.C α * f₁ ^ d₀
    have hH_ne : ∀ α : ℂ, HPoly α ≠ 0 := by
      intro α h0
      have heq : f₀ ^ d₁ = MvPolynomial.C α * f₁ ^ d₀ := sub_eq_zero.mp h0
      have hdvd : f₀ ∣ f₁ ^ d₀ := by
        have hα0 : α ≠ 0 := by
          intro hz; rw [hz, map_zero, zero_mul] at heq
          exact pow_ne_zero d₁ hf₀_irr.ne_zero heq
        refine ⟨MvPolynomial.C α⁻¹ * f₀ ^ (d₁ - 1), ?_⟩
        have h1 := congr_arg (MvPolynomial.C α⁻¹ * ·) heq
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hα0, map_one, one_mul] at h1
        have hpow : f₀ ^ d₁ = f₀ * f₀ ^ (d₁ - 1) := by
          rw [← pow_succ', show d₁ - 1 + 1 = d₁ by omega]
        rw [← h1, hpow]; ring
      have hf₀_prime : Prime f₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf₀_irr
      have hf₀_dvd_f₁ : f₀ ∣ f₁ := hf₀_prime.dvd_of_dvd_pow hdvd
      rcases hf₀_dvd_f₁ with ⟨u, hu⟩
      have hu' : IsUnit u := (hf₁_irr.isUnit_or_isUnit hu).resolve_left hf₀_irr.not_isUnit
      exact hnot_ass ⟨hu'.unit, hu.symm⟩
    have hf₀_00 : MvPolynomial.eval ![0, 0] f₀ = 0 := by
      dsimp only [f₀]; rw [mvEval_aeval_eq]
      have harg : (fun i ↦ MvPolynomial.eval ![0, 0] (chartLinearSubst M i)) = p := by
        funext i; simp [chartLinearSubst, hMcol i]
      simpa [harg] using hF₀p
    have hf₁_00 : MvPolynomial.eval ![0, 0] f₁ = 0 := by
      dsimp only [f₁]; rw [mvEval_aeval_eq]
      have harg : (fun i ↦ MvPolynomial.eval ![0, 0] (chartLinearSubst M i)) = p := by
        funext i; simp [chartLinearSubst, hMcol i]
      simpa [harg] using hF₁p
    have hH_cc : ∀ α : ℂ, constantCoeff (mvPolyToPowerSeries (HPoly α)) = 0 := by
      intro α
      rw [← coeff_zero_eq_constantCoeff]
      change (HPoly α).coeff 0 = 0
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      have h00 : (0 : Fin 2 → ℂ) = ![0, 0] := by funext i; fin_cases i <;> rfl
      rw [h00]
      simp [HPoly, hf₀_00, hf₁_00, zero_pow (by omega : d₁ ≠ 0), zero_pow (by omega : d₀ ≠ 0)]
    have hH_inv : ∀ α : ℂ,
        mvPolyToPowerSeries (HPoly α) ∣
          (ω.chartA M * psDeriv 1 (mvPolyToPowerSeries (HPoly α)) -
           ω.chartB M * psDeriv 0 (mvPolyToPowerSeries (HPoly α))) := by
      intro α
      rw [hchartA, hchartB, psDeriv_mvPolyToPowerSeries, psDeriv_mvPolyToPowerSeries]
      have hpoly_id : aPoly * MvPolynomial.pderiv 1 (HPoly α) -
          bPoly * MvPolynomial.pderiv 0 (HPoly α) =
          MvPolynomial.C (lam 0 * (d₀ : ℂ)) *
            (MvPolynomial.pderiv 1 f₀ * MvPolynomial.pderiv 0 f₁ -
             MvPolynomial.pderiv 0 f₀ * MvPolynomial.pderiv 1 f₁) * HPoly α := by
        have hd1H : MvPolynomial.pderiv 1 (HPoly α) =
            MvPolynomial.C (d₁ : ℂ) * f₀ ^ (d₁ - 1) * MvPolynomial.pderiv 1 f₀ -
            MvPolynomial.C (α * (d₀ : ℂ)) * f₁ ^ (d₀ - 1) * MvPolynomial.pderiv 1 f₁ := by
          unfold HPoly
          rw [map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, Derivation.leibniz_pow,
            Derivation.leibniz_pow]
          simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, MvPolynomial.C_mul,
            MvPolynomial.C_eq_coe_nat]
          ring
        have hd0H : MvPolynomial.pderiv 0 (HPoly α) =
            MvPolynomial.C (d₁ : ℂ) * f₀ ^ (d₁ - 1) * MvPolynomial.pderiv 0 f₀ -
            MvPolynomial.C (α * (d₀ : ℂ)) * f₁ ^ (d₀ - 1) * MvPolynomial.pderiv 0 f₁ := by
          unfold HPoly
          rw [map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, Derivation.leibniz_pow,
            Derivation.leibniz_pow]
          simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, MvPolynomial.C_mul,
            MvPolynomial.C_eq_coe_nat]
          ring
        rw [hd1H, hd0H]
        have hf0_pow : f₀ * f₀ ^ (d₁ - 1) = f₀ ^ d₁ := by
          rw [← pow_succ', show d₁ - 1 + 1 = d₁ by omega]
        have hf1_pow : f₁ * f₁ ^ (d₀ - 1) = f₁ ^ d₀ := by
          rw [← pow_succ', show d₀ - 1 + 1 = d₀ by omega]
        have hbalC : (MvPolynomial.C (lam 0) : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C (d₀ : ℂ) +
            MvPolynomial.C (lam 1) * MvPolynomial.C (d₁ : ℂ) = 0 := by
          rw [← map_mul, ← map_mul, ← map_add, hbal, map_zero]
        dsimp only [aPoly, bPoly, HPoly]
        rw [MvPolynomial.C_mul, MvPolynomial.C_mul]
        linear_combination
          MvPolynomial.C (lam 0) * MvPolynomial.C (d₀ : ℂ) * MvPolynomial.C α *
            (MvPolynomial.pderiv 0 f₀ * MvPolynomial.pderiv 1 f₁ -
             MvPolynomial.pderiv 1 f₀ * MvPolynomial.pderiv 0 f₁) * hf1_pow +
          MvPolynomial.C (lam 1) * MvPolynomial.C (d₁ : ℂ) *
            (MvPolynomial.pderiv 1 f₀ * MvPolynomial.pderiv 0 f₁ -
             MvPolynomial.pderiv 0 f₀ * MvPolynomial.pderiv 1 f₁) * hf0_pow -
          f₀ ^ d₁ * (MvPolynomial.pderiv 1 f₀ * MvPolynomial.pderiv 0 f₁ -
             MvPolynomial.pderiv 0 f₀ * MvPolynomial.pderiv 1 f₁) * hbalC
      refine ⟨mvPolyToPowerSeries (MvPolynomial.C (lam 0 * (d₀ : ℂ)) *
          (MvPolynomial.pderiv 1 f₀ * MvPolynomial.pderiv 0 f₁ -
           MvPolynomial.pderiv 0 f₀ * MvPolynomial.pderiv 1 f₁)), ?_⟩
      change mvPolyToPSAlgHom aPoly * mvPolyToPSAlgHom (MvPolynomial.pderiv 1 (HPoly α)) -
        mvPolyToPSAlgHom bPoly * mvPolyToPSAlgHom (MvPolynomial.pderiv 0 (HPoly α)) =
        mvPolyToPSAlgHom (HPoly α) * mvPolyToPSAlgHom _
      rw [← map_mul, ← map_mul, ← map_sub, hpoly_id, map_mul, mul_comm]
    -- Choose a prime factor `pOf α` of `mvPolyToPowerSeries (HPoly α)` for each `α ∈ ℂ`.
    have hex_p : ∀ α : ℂ, ∃ pα : MvPowerSeries (Fin 2) ℂ,
        Prime pα ∧ constantCoeff pα = 0 ∧ pα ∣ mvPolyToPowerSeries (HPoly α) := fun α ↦
      exists_prime_dvd_of_nonunit (mvPolyToPowerSeries (HPoly α))
        (fun h0 ↦ hH_ne α (by
          ext e; exact congr_arg (coeff e) h0))
        (hH_cc α)
    choose pOf hp_prime hp_cc hp_dvd using hex_p
    -- Each `Ideal.span {pOf α}` is a formal separatrix ideal of `(ω.chartA M, ω.chartB M)`.
    have hmem : ∀ α : ℂ, Ideal.span {pOf α} ∈
        { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
          ∃ g : MvPowerSeries (Fin 2) ℂ,
            Irreducible g ∧
            constantCoeff g = 0 ∧
            g ∣ (ω.chartA M * psDeriv 1 g - ω.chartB M * psDeriv 0 g) ∧
            I = Ideal.span {g} } := by
      intro α
      refine ⟨pOf α, (hp_prime α).irreducible, hp_cc α, ?_, rfl⟩
      exact invariant_of_prime_dvd
        (fun h0 ↦ hH_ne α (by ext e; exact congr_arg (coeff e) h0))
        (hp_prime α) (hp_dvd α) (hH_inv α)
    -- `α ↦ Ideal.span {pOf α}` is injective on `ℂ`!
    have hinj : Function.Injective (fun α : ℂ ↦ Ideal.span {pOf α}) := by
      intro α₁ α₂ hEq
      by_contra hne
      have hdvd₂ : pOf α₁ ∣ mvPolyToPowerSeries (HPoly α₂) := by
        exact dvd_trans (Ideal.span_singleton_le_span_singleton.mp hEq.symm.le) (hp_dvd α₂)
      have hdvd₁ : pOf α₁ ∣ mvPolyToPowerSeries (HPoly α₁) := hp_dvd α₁
      have hdiff : pOf α₁ ∣ C (α₂ - α₁) * mvPolyToPowerSeries (f₁ ^ d₀) := by
        have hsub := dvd_sub hdvd₁ hdvd₂
        have hpol : mvPolyToPowerSeries (HPoly α₁) - mvPolyToPowerSeries (HPoly α₂) =
            C (α₂ - α₁) * mvPolyToPowerSeries (f₁ ^ d₀) := by
          change mvPolyToPSAlgHom (HPoly α₁) - mvPolyToPSAlgHom (HPoly α₂) = _
          rw [← map_sub]
          have h1 : HPoly α₁ - HPoly α₂ = MvPolynomial.C (α₂ - α₁) * f₁ ^ d₀ := by
            simp only [HPoly, map_sub]; ring
          rw [h1, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
        rwa [hpol] at hsub
      have hne_sub : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hdvd_f₁ : pOf α₁ ∣ mvPolyToPowerSeries (f₁ ^ d₀) := by
        rcases hdiff with ⟨q, hq⟩
        refine ⟨C (α₂ - α₁)⁻¹ * q, ?_⟩
        have h1 := congr_arg (C (α₂ - α₁)⁻¹ * ·) hq
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne_sub, map_one, one_mul] at h1
        linear_combination h1
      have hdvd_f₀ : pOf α₁ ∣ mvPolyToPowerSeries (f₀ ^ d₁) := by
        have hadd := dvd_add hdvd₁ (dvd_mul_of_dvd_right hdvd_f₁ (C α₁))
        have hpol : mvPolyToPowerSeries (HPoly α₁) + C α₁ * mvPolyToPowerSeries (f₁ ^ d₀) =
            mvPolyToPowerSeries (f₀ ^ d₁) := by
          have hCα : (C α₁ : MvPowerSeries (Fin 2) ℂ) = mvPolyToPSAlgHom (MvPolynomial.C α₁) := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
          rw [hCα]
          change mvPolyToPSAlgHom (HPoly α₁) + mvPolyToPSAlgHom (MvPolynomial.C α₁) *
            mvPolyToPSAlgHom (f₁ ^ d₀) = _
          rw [← map_mul, ← map_add]
          have hsub : HPoly α₁ + MvPolynomial.C α₁ * f₁ ^ d₀ = f₀ ^ d₁ := by
            dsimp only [HPoly]; ring
          rw [hsub]; rfl
        rwa [hpol] at hadd
      exact not_dvd_coprime_mvPoly (pow_ne_zero d₁ hf₀_irr.ne_zero)
        (pow_ne_zero d₀ hf₁_irr.ne_zero) hcop_pow (hp_cc α₁) hdvd_f₀ hdvd_f₁
    have hinf : (Set.range (fun α : ℂ ↦ Ideal.span {pOf α})).Infinite :=
      Set.infinite_range_of_injective hinj
    exact hinf (hMnd.subset (Set.range_subset_iff.mpr hmem))

end LogarithmicRigidity
