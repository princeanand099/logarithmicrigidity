/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section6Part1Nodal

/-!
# Section 6 (Part 1, Quartic Bound): General Singular Real Quartic Orbit Bound

Proves that any irreducible singular real quartic invariant under a non-dicritical
degree-3 foliation has at most `2 = rNonZeroBound 3` algebraic limit cycles.
-/

namespace LogarithmicRigidity

open MvPolynomial

lemma totalDegree_map_complex {σ : Type*} (P : MvPolynomial σ ℝ) :
    (P.map (algebraMap ℝ ℂ)).totalDegree = P.totalDegree := by
  have hsupp : (P.map (algebraMap ℝ ℂ)).support = P.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq,
      map_eq_zero_iff (algebraMap ℝ ℂ) Complex.ofReal_injective]
  simp only [MvPolynomial.totalDegree, hsupp]

/-- Complex homogenization of a 2-variable polynomial `p ∈ ℂ[x, y]` to degree `d` in `ℂ[X, Y, Z]`. -/
noncomputable def homogPoly3 (d : ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ e ∈ p.support,
    MvPolynomial.monomial
      (Finsupp.single (0 : Fin 3) (e 0) + Finsupp.single 1 (e 1) +
        Finsupp.single 2 (d - (e 0 + e 1)))
      (p.coeff e)

lemma homogPoly3_isHomogeneous {d : ℕ} {a : MvPolynomial (Fin 2) ℂ} (h : a.totalDegree ≤ d) :
    (homogPoly3 d a).IsHomogeneous d := by
  unfold homogPoly3
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1; omega
  intro s hs
  rw [MvPolynomial.coeff_monomial] at hs
  split_ifs at hs with hEq
  · subst hEq
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Fin.reduceEq, ↓reduceIte]
    omega
  · exact absurd rfl hs

lemma evalZ1_monomial_public (d : Fin 3 →₀ ℕ) (a : ℂ) :
    evalZ1 (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1)) a := by
  change (MvPolynomial.aeval
    ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1, 1])
    (MvPolynomial.monomial d a) = _
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, mul_one, MvPolynomial.C_mul_monomial, mul_one]

lemma evalZ1_homogPoly3 {d : ℕ} {a : MvPolynomial (Fin 2) ℂ} (_h : a.totalDegree ≤ d) :
    evalZ1 (homogPoly3 d a) = a := by
  unfold homogPoly3
  rw [map_sum]
  conv_rhs => rw [a.as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [evalZ1_monomial_public]
  congr 2
  refine Finsupp.ext fun i ↦ ?_
  fin_cases i <;> simp

lemma eq_zero_of_isHomogeneous_of_evalZ1_eq_zero {D : ℕ} {Q : MvPolynomial (Fin 3) ℂ}
    (hQ : Q.IsHomogeneous D) (h0 : evalZ1 Q = 0) : Q = 0 := by
  ext e
  change Q.coeff e = 0
  by_cases hdeg : Finsupp.weight (1 : Fin 3 → ℕ) e = D
  · have hc : (evalZ1 Q).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = 0 := by
      rw [h0]; simp
    rw [← hc]
    have hcoeff_evalZ1 :
        (evalZ1 Q).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = Q.coeff e := by
      conv_lhs => rw [Q.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e]
      · rw [evalZ1_monomial_public, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro d hd hne
        rw [evalZ1_monomial_public, MvPolynomial.coeff_monomial]
        have hne' : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) ≠
            Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
          intro heq
          apply hne
          have hd0 : d 0 = e 0 := by
            have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) heq; simpa using this
          have hd1 : d 1 = e 1 := by
            have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) heq; simpa using this
          have hd_deg : Finsupp.weight (1 : Fin 3 → ℕ) d = D := hQ (MvPolynomial.mem_support_iff.mp hd)
          have hsum_d : d 0 + d 1 + d 2 = D := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at hd_deg
            simpa using hd_deg
          have hsum_e : e 0 + e 1 + e 2 = D := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_three] at hdeg
            simpa using hdeg
          have hd2 : d 2 = e 2 := by omega
          exact Finsupp.ext fun i ↦ by fin_cases i <;> simp [hd0, hd1, hd2]
        rw [if_neg hne']
      · intro hnot
        have hQ0 : Q.coeff e = 0 := MvPolynomial.notMem_support_iff.mp hnot
        simp [hQ0]
    exact hcoeff_evalZ1.symm
  · by_contra hne
    exact hdeg (hQ hne)

lemma periodicOrbit_bounded (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) :
    ∃ R : ℝ, ∀ t : ℝ, |(γ t).1| ≤ R ∧ |(γ t).2| ≤ R := by
  rcases hper with ⟨hT, hdx, hdy, hshift, _⟩
  have hcont : Continuous γ :=
    Continuous.prodMk
      (continuous_iff_continuousAt.mpr fun t ↦ (hdx t).continuousAt)
      (continuous_iff_continuousAt.mpr fun t ↦ (hdy t).continuousAt)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_refl 0, le_of_lt hT⟩
  obtain ⟨t₁, _, ht₁⟩ := hcomp.exists_isMaxOn hne (hcont.fst.abs.continuousOn)
  obtain ⟨t₂, _, ht₂⟩ := hcomp.exists_isMaxOn hne (hcont.snd.abs.continuousOn)
  refine ⟨max |(γ t₁).1| |(γ t₂).2|, fun t ↦ ?_⟩
  have hper_int : ∀ (k : ℤ) (s : ℝ), γ (s + k * T) = γ s := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have : s + ↑((n : ℤ) + 1) * T = (s + ↑(n : ℤ) * T) + T := by push_cast; ring
      rw [this, hshift, ih]
    | pred n ih =>
      intro s
      have : s + ↑(-(n : ℤ) - 1) * T + T = s + ↑(-(n : ℤ)) * T := by push_cast; ring
      rw [← hshift (s + ↑(-(n : ℤ) - 1) * T), this, ih]
  set k : ℤ := ⌊t / T⌋
  set s : ℝ := t - k * T
  have hs0 : 0 ≤ s := by
    dsimp only [s, k]
    have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have h2 : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp h1
    linarith
  have hsT : s ≤ T := by
    dsimp only [s, k]
    have h1 : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have h2 : t < ((⌊t / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h1
    linarith
  have hγt : γ t = γ s := by
    have : t = s + k * T := by dsimp only [s]; ring
    rw [this, hper_int]
  rw [hγt]
  exact ⟨le_trans (ht₁ ⟨hs0, hsT⟩) (le_max_left _ _),
    le_trans (ht₂ ⟨hs0, hsT⟩) (le_max_right _ _)⟩

/-! ### Part 4b.3: General Singular Real Quartic Bound (`≤ 2 = rNonZeroBound 3`) -/

/-- Real homogenization of a 2-variable real polynomial `F` to degree `d`. -/
noncomputable def homogReal3 (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  ∑ e ∈ F.support, MvPolynomial.monomial
    (Finsupp.single (0 : Fin 3) (e 0) +
     Finsupp.single (1 : Fin 3) (e 1) +
     Finsupp.single (2 : Fin 3) (d - (e 0 + e 1)))
    (F.coeff e)

/-- Real affine chart pullback `F'(u, v) = (1 - α u - β v)^d F(u / (1 - α u - β v), v / (1 - α u - β v))`
for `F` of total degree `≤ d`. -/
noncomputable def chartTransformReal (d : ℕ) (α β : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1,
      1 - MvPolynomial.C α * MvPolynomial.X 0 - MvPolynomial.C β * MvPolynomial.X 1]
    (homogReal3 d F)

lemma chartTransformReal_totalDegree_le (d : ℕ) (α β : ℝ) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F.totalDegree ≤ d) : (chartTransformReal d α β F).totalDegree ≤ d := by
  dsimp only [chartTransformReal, homogReal3]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he ↦ ?_)
  have hle : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1; omega
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val,
    Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false,
    add_zero, zero_add]
  have hL_deg : (1 - MvPolynomial.C α * MvPolynomial.X 0 - MvPolynomial.C β * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have h1 : (MvPolynomial.C (F.coeff e) *
      (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 *
        (1 - MvPolynomial.C α * MvPolynomial.X 0 - MvPolynomial.C β * MvPolynomial.X 1) ^
          (d - (e 0 + e 1))) : MvPolynomial (Fin 2) ℝ).totalDegree ≤
      0 + (e 0 + e 1 + (d - (e 0 + e 1)) * 1) := by
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hL_deg)
  omega

lemma eval_chartTransformReal (d : ℕ) (α β : ℝ) {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.totalDegree ≤ d) (x y : ℝ) (hD : 1 + α * x + β * y ≠ 0) :
    let D := 1 + α * x + β * y
    MvPolynomial.eval ![x / D, y / D] (chartTransformReal d α β F) =
      MvPolynomial.eval ![x, y] F / D ^ d := by
  intro D
  have h1m : 1 - α * (x / D) - β * (y / D) = 1 / D := by
    dsimp only [D]; field_simp [hD]; ring
  dsimp only [chartTransformReal, homogReal3]
  rw [map_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1; omega
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false,
    add_zero, zero_add, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_C,
    MvPolynomial.eval_X, h1m]
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_pow, div_pow, one_div, inv_pow]
  have hpow : D ^ e 0 * D ^ e 1 * D ^ (d - (e 0 + e 1)) = D ^ d := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
  rw [← hpow]
  field_simp [hD]

lemma chartTransformReal_inv (d : ℕ) (α β : ℝ) {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.totalDegree ≤ d) :
    chartTransformReal d (-α) (-β) (chartTransformReal d α β F) = F := by
  set P := chartTransformReal d (-α) (-β) (chartTransformReal d α β F) - F
  suffices hP : P = 0 from sub_eq_zero.mp hP
  have hdeg : (chartTransformReal d α β F).totalDegree ≤ d :=
    chartTransformReal_totalDegree_le d α β F hF
  set R : ℝ := |α| + |β| + 1
  have hR_pos : 0 < R := by positivity
  have hvan : ∀ x y : ℝ, |x| < 1 / (2 * R) → |y| < 1 / (2 * R) →
      MvPolynomial.eval ![x, y] P = 0 := by
    intro x y hx hy
    have hD₂_pos : 0 < 1 + α * x + β * y := by
      have h1 : |α * x| ≤ |α| * (1 / (2 * R)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg α)
      have h2 : |β * y| ≤ |β| * (1 / (2 * R)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy.le (abs_nonneg β)
      have h3 : (|α| + |β|) * (1 / (2 * R)) < 1 / 2 := by
        have hlt : |α| + |β| < R := by dsimp only [R]; linarith
        have : (|α| + |β|) / (2 * R) < R / (2 * R) :=
          div_lt_div_of_pos_right hlt (by positivity)
        have hR2 : R / (2 * R) = 1 / 2 := by field_simp [hR_pos.ne']
        rw [mul_one_div, ← hR2]; exact this
      have ha1 := (abs_le.mp h1).1
      have hb1 := (abs_le.mp h2).1
      linarith
    set D₂ := 1 + α * x + β * y
    have hD₂_ne : D₂ ≠ 0 := hD₂_pos.ne'
    have hD₁_eq : 1 + (-α) * (x / D₂) + (-β) * (y / D₂) = 1 / D₂ := by
      dsimp only [D₂]
      have hD₂_ne' : 1 + α * x + β * y ≠ 0 := hD₂_ne
      field_simp [hD₂_ne']; ring
    have hD₁_ne : 1 + (-α) * (x / D₂) + (-β) * (y / D₂) ≠ 0 := by
      rw [hD₁_eq]; exact one_div_ne_zero hD₂_ne
    have hev1 := eval_chartTransformReal d (-α) (-β) hdeg (x / D₂) (y / D₂) hD₁_ne
    have hev2 := eval_chartTransformReal d α β hF x y hD₂_ne
    dsimp only at hev1 hev2
    have hux : (x / D₂) / (1 + (-α) * (x / D₂) + (-β) * (y / D₂)) = x := by
      rw [hD₁_eq]; field_simp [hD₂_ne]
    have huy : (y / D₂) / (1 + (-α) * (x / D₂) + (-β) * (y / D₂)) = y := by
      rw [hD₁_eq]; field_simp [hD₂_ne]
    rw [hux, huy, hD₁_eq] at hev1
    dsimp only [P]
    rw [map_sub, hev1, hev2]
    have hpow : (1 / D₂) ^ d * D₂ ^ d = 1 := by
      rw [← mul_pow, one_div_mul_cancel hD₂_ne, one_pow]
    rw [div_div, mul_comm (D₂ ^ d), hpow, div_one, sub_self]
  have h1d : ∀ x : ℝ, |x| < 1 / (2 * R) →
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] P = 0 := by
    intro x hx
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.Ioo_infinite (show -(1 / (2 * R)) < 1 / (2 * R) by
      have : 0 < 1 / (2 * R) := by positivity
      linarith))
    intro y hy
    rw [Set.mem_setOf_eq, Polynomial.IsRoot.def]
    have hev : (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] P).eval y =
        MvPolynomial.eval ![x, y] P := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
      | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, map_mul, hp]; fin_cases i <;> simp
    rw [hev]
    exact hvan x y hx (abs_lt.mpr ⟨hy.1, hy.2⟩)
  ext e
  change P.coeff e = 0
  let qX : Polynomial ℝ :=
    ∑ e' ∈ P.support, if e' 1 = e 1 then Polynomial.C (P.coeff e') * Polynomial.X ^ (e' 0) else 0
  have hqX_eval : ∀ x : ℝ, qX.eval x =
      (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] P).coeff (e 1) := by
    intro x
    dsimp only [qX]
    rw [Polynomial.eval_finset_sum]
    conv_rhs => rw [P.as_sum, map_sum, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Polynomial.C (P.coeff e') * (Polynomial.C x ^ e' 0 * Polynomial.X ^ e' 1) =
        Polynomial.C (P.coeff e' * x ^ e' 0) * Polynomial.X ^ e' 1 by
          simp only [map_mul, map_pow]; ring]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : e' 1 = e 1
    · rw [if_pos h1, if_pos h1.symm]; simp
    · rw [if_neg h1, if_neg (Ne.symm h1), Polynomial.eval_zero]
  have hqX_zero : qX = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.Ioo_infinite (show -(1 / (2 * R)) < 1 / (2 * R) by
      have : 0 < 1 / (2 * R) := by positivity
      linarith))
    intro x hx
    rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, hqX_eval, h1d x (abs_lt.mpr ⟨hx.1, hx.2⟩),
      Polynomial.coeff_zero]
  have hce : qX.coeff (e 0) = P.coeff e := by
    dsimp only [qX]
    rw [Polynomial.finset_sum_coeff]
    by_cases hmem : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · rw [if_pos rfl, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro e' _ hne
        split_ifs with h1
        · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
          intro h0; exact hne (by ext i; fin_cases i <;> [exact h0.symm; exact h1])
        · rw [Polynomial.coeff_zero]
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun e' he' ↦ ?_
      split_ifs with h1
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro h0
        have heq : e' = e := by ext i; fin_cases i <;> [exact h0.symm; exact h1]
        exact hmem (heq ▸ he')
      · rw [Polynomial.coeff_zero]
  rw [← hce, hqX_zero, Polynomial.coeff_zero]

set_option maxHeartbeats 800000 in
/-- Chain rule for the projective chart Jacobian: at a common zero `(x, y)` of `F` and `G` with
`D = 1 + α x + β y ≠ 0`, `J(F, G)(x, y) = 0 ↔ J(F', G')(x / D, y / D) = 0`. -/
lemma jacobian_chartTransformReal_iff (d k : ℕ) (α β : ℝ)
    {F G : MvPolynomial (Fin 2) ℝ} (hF : F.totalDegree ≤ d) (hG : G.totalDegree ≤ k)
    (x y : ℝ) (hD : 1 + α * x + β * y ≠ 0)
    (hF0 : MvPolynomial.eval ![x, y] F = 0) (hG0 : MvPolynomial.eval ![x, y] G = 0) :
    let D := 1 + α * x + β * y
    let F' := chartTransformReal d α β F
    let G' := chartTransformReal k α β G
    MvPolynomial.eval ![x, y]
        (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
         MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) = 0 ↔
      MvPolynomial.eval ![x / D, y / D]
        (MvPolynomial.pderiv 0 F' * MvPolynomial.pderiv 1 G' -
         MvPolynomial.pderiv 1 F' * MvPolynomial.pderiv 0 G') = 0 := by
  intro D F' G'
  have hpd_rel : ∀ (m : ℕ) (H : MvPolynomial (Fin 2) ℝ), H.totalDegree ≤ m →
      MvPolynomial.eval ![x, y] H = 0 →
      let H' := chartTransformReal m α β H
      MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 H) =
        D ^ (m - 1) * ((1 + β * y) / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 H') +
          (-α * y / D) * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 H')) ∧
      MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 H) =
        D ^ (m - 1) * ((-β * x / D) * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 H') +
          (1 + α * x) / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 H')) := by
    intro m H hH hH0 H'
    have hH_rec : H = chartTransformReal m (-α) (-β) H' :=
      (chartTransformReal_inv m α β hH).symm
    have hH'_deg : H'.totalDegree ≤ m := chartTransformReal_totalDegree_le m α β H hH
    let φ : MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        ![MvPolynomial.X 0, MvPolynomial.X 1,
          1 + MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1]
    have hH_phi : H = φ (homogReal3 m H') := by
      rw [hH_rec]; dsimp only [chartTransformReal, φ]
      refine congr_arg (fun v ↦ MvPolynomial.eval₂Hom MvPolynomial.C v (homogReal3 m H')) ?_
      funext i; fin_cases i <;> simp [sub_eq_add_neg, add_assoc]
    have hpd_phi : ∀ (P : MvPolynomial (Fin 3) ℝ),
        MvPolynomial.pderiv 0 (φ P) = φ (MvPolynomial.pderiv 0 P) +
          MvPolynomial.C α * φ (MvPolynomial.pderiv 2 P) ∧
        MvPolynomial.pderiv 1 (φ P) = φ (MvPolynomial.pderiv 1 P) +
          MvPolynomial.C β * φ (MvPolynomial.pderiv 2 P) := by
      intro P
      have hφ0 : φ (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [φ]
      have hφ1 : φ (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [φ]
      have hφ2 : φ (MvPolynomial.X 2) = 1 + MvPolynomial.C α * MvPolynomial.X 0 +
          MvPolynomial.C β * MvPolynomial.X 1 := by simp [φ]
      have hpd20 : MvPolynomial.pderiv (0 : Fin 2) (φ (MvPolynomial.X 2)) = MvPolynomial.C α := by
        rw [hφ2]; simp [Derivation.leibniz, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      have hpd21 : MvPolynomial.pderiv (1 : Fin 2) (φ (MvPolynomial.X 2)) = MvPolynomial.C β := by
        rw [hφ2]; simp [Derivation.leibniz, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      induction P using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p q hp hq =>
        simp only [map_add, hp.1, hp.2, hq.1, hq.2]; constructor <;> ring
      | mul_X p i hp =>
        match i with
        | 0 =>
          simp only [map_mul, Derivation.leibniz, hφ0, MvPolynomial.pderiv_X_self,
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
            MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, map_add, map_zero, hp.1, hp.2]
          constructor <;> ring
        | 1 =>
          simp only [map_mul, Derivation.leibniz, hφ1, MvPolynomial.pderiv_X_self,
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
            MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, map_add, map_zero, hp.1, hp.2]
          constructor <;> ring
        | 2 =>
          simp only [map_mul, Derivation.leibniz, hpd20, hpd21, MvPolynomial.pderiv_X_self,
            MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
            MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, map_add, map_zero, hp.1, hp.2]
          constructor <;> ring
    have hev_phi : ∀ P : MvPolynomial (Fin 3) ℝ,
        MvPolynomial.eval ![x, y] (φ P) = MvPolynomial.eval ![x, y, D] P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => rw [map_mul, map_mul, hp]; fin_cases i <;> simp [φ, D]
    set P := homogReal3 m H'
    have hP_hom : P.IsHomogeneous m := by
      dsimp only [P, homogReal3]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
      have hle : e 0 + e 1 ≤ m := by
        have h1 := MvPolynomial.le_totalDegree he
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1; omega
      refine MvPolynomial.isHomogeneous_monomial _ ?_
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Fin.isValue, ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
      omega
    have hP_euler : MvPolynomial.X 0 * MvPolynomial.pderiv 0 P +
        MvPolynomial.X 1 * MvPolynomial.pderiv 1 P +
        MvPolynomial.X 2 * MvPolynomial.pderiv 2 P = (m : MvPolynomial (Fin 3) ℝ) * P := by
      conv_lhs => rw [P.as_sum]
      conv_rhs => rw [P.as_sum]
      simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hw := hP_hom (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      ext e'
      rw [show (m : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (m : ℝ) from (map_natCast MvPolynomial.C m).symm]
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_pderiv,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      by_cases heq : e' = e
      · subst e'
        have hterm : ∀ i : Fin 3,
            (if i ∈ e.support then (if e = e - Finsupp.single i 1 + Finsupp.single i 1 then
              P.coeff e else 0) * (((e - Finsupp.single i 1 : Fin 3 →₀ ℕ) i : ℝ) + 1) else 0) =
              P.coeff e * (e i : ℝ) := by
          intro i
          by_cases hi : i ∈ e.support
          · have hpos : 1 ≤ e i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
            have hadd : e = e - Finsupp.single i 1 + Finsupp.single i 1 := by
              ext j; by_cases hj : j = i <;> simp [hj]; omega
            have hval : ((e - Finsupp.single i 1 : Fin 3 →₀ ℕ) i : ℝ) + 1 = (e i : ℝ) := by
              exact_mod_cast (show (e - Finsupp.single i 1 : Fin 3 →₀ ℕ) i + 1 = e i by simp; omega)
            rw [if_pos hi, if_pos hadd, hval]
          · have h0 : e i = 0 := Finsupp.notMem_support_iff.mp hi
            rw [if_neg hi, h0, Nat.cast_zero, mul_zero]
        rw [hterm 0, hterm 1, hterm 2, if_pos rfl]
        have hcast : (e 0 : ℝ) + (e 1 : ℝ) + (e 2 : ℝ) = (m : ℝ) := by
          exact_mod_cast hw
        linear_combination P.coeff e * hcast
      · have hzero : ∀ i : Fin 3,
            (if i ∈ e'.support then (if e = e' - Finsupp.single i 1 + Finsupp.single i 1 then
              P.coeff e else 0) * (((e' - Finsupp.single i 1 : Fin 3 →₀ ℕ) i : ℝ) + 1) else 0) = 0 := by
          intro i
          split_ifs with hi hadd
          · exfalso
            have hpos : 1 ≤ e' i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
            have h1 : e' - Finsupp.single i 1 + Finsupp.single i 1 = e' := by
              ext j; by_cases hj : j = i <;> simp [hj]; omega
            exact heq (h1.symm.trans hadd.symm)
          · rw [zero_mul]
          · rfl
        rw [hzero 0, hzero 1, hzero 2, if_neg (Ne.symm heq)]; simp
    have heul_ev := congr_arg (MvPolynomial.eval ![x, y, D]) hP_euler
    simp only [map_add, map_mul, map_natCast, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at heul_ev
    have hP_ev0 : MvPolynomial.eval ![x, y, D] P = 0 := by
      rw [← hev_phi, ← hH_phi]; exact hH0
    rw [hP_ev0, mul_zero] at heul_ev
    have hPz : MvPolynomial.eval ![x, y, D] (MvPolynomial.pderiv 2 P) =
        -(x / D) * MvPolynomial.eval ![x, y, D] (MvPolynomial.pderiv 0 P) -
        (y / D) * MvPolynomial.eval ![x, y, D] (MvPolynomial.pderiv 1 P) := by
      have hD_ne : D ≠ 0 := hD
      field_simp [hD_ne]; linear_combination heul_ev
    have hP_pd : ∀ i : Fin 2,
        MvPolynomial.eval ![x, y, D] (MvPolynomial.pderiv i.castSucc P) =
          D ^ (m - 1) * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv i H') := by
      intro i
      by_cases hm0 : m = 0
      · subst hm0
        have hH'C : H' = MvPolynomial.C (H'.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hH'_deg)
        have hPC : P = MvPolynomial.C (H'.coeff 0) := by
          dsimp only [P, homogReal3]
          by_cases hc0 : H'.coeff 0 = 0
          · have : H' = 0 := by rw [hH'C, hc0, map_zero]
            simp [this]
          · have hsupp : H'.support = {0} := by
              rw [hH'C, MvPolynomial.support_C, if_neg hc0]
            rw [hsupp]; simp
        rw [hH'C, hPC, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero, map_zero, mul_zero]
      · have hpd_hom : (MvPolynomial.pderiv i.castSucc P).IsHomogeneous (m - 1) := fun e he ↦ by
          rw [MvPolynomial.coeff_pderiv] at he
          have hne : P.coeff (e + Finsupp.single i.castSucc 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
          have hw := hP_hom hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hw ⊢
          simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw ⊢
          fin_cases i <;> simp at hw ⊢ <;> omega
        have hvec : (![x, y, D] : Fin 3 → ℝ) = D • (![x / D, y / D, 1] : Fin 3 → ℝ) := by
          have hD_ne : D ≠ 0 := hD
          ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hD_ne]
        have hscale : MvPolynomial.eval ![x, y, D] (MvPolynomial.pderiv i.castSucc P) =
            D ^ (m - 1) * MvPolynomial.eval ![x / D, y / D, 1] (MvPolynomial.pderiv i.castSucc P) := by
          rw [hvec]
          conv_lhs => rw [(MvPolynomial.pderiv i.castSucc P).as_sum]
          conv_rhs => rw [(MvPolynomial.pderiv i.castSucc P).as_sum]
          rw [map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hw := hpd_hom (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, Fin.prod_univ_three]
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, mul_pow, mul_one]
          have hpow : D ^ e 0 * D ^ e 1 * D ^ e 2 = D ^ (m - 1) := by
            rw [← pow_add, ← pow_add, hw]
          calc _ = (MvPolynomial.pderiv i.castSucc P).coeff e *
                ((D ^ e 0 * D ^ e 1 * D ^ e 2) * ((x / D) ^ e 0 * (y / D) ^ e 1)) := by ring
            _ = _ := by rw [hpow]; ring
        rw [hscale]
        congr 1
        set eZ1 : MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 2) ℝ :=
          MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, 1]
        have heZ1_ev : ∀ R : MvPolynomial (Fin 3) ℝ,
            MvPolynomial.eval ![x / D, y / D, 1] R = MvPolynomial.eval ![x / D, y / D] (eZ1 R) := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C a => simp [eZ1]
          | add a b ha hb => simp [ha, hb]
          | mul_X a j ha => rw [map_mul, map_mul, ha]; fin_cases j <;> simp [eZ1]
        have heZ1_X0 : eZ1 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [eZ1]
        have heZ1_X1 : eZ1 (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [eZ1]
        have heZ1_X2 : eZ1 (MvPolynomial.X 2) = 1 := by simp [eZ1]
        have heZ1_pd : ∀ R : MvPolynomial (Fin 3) ℝ,
            eZ1 (MvPolynomial.pderiv i.castSucc R) = MvPolynomial.pderiv i (eZ1 R) := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C a => simp [eZ1]
          | add a b ha hb => simp [ha, hb]
          | mul_X a j ha =>
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
              map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha]
            suffices hX : eZ1 (MvPolynomial.pderiv i.castSucc (MvPolynomial.X j)) =
                MvPolynomial.pderiv i (eZ1 (MvPolynomial.X j)) by rw [hX]
            match i, j with
            | 0, 0 => simp [heZ1_X0]
            | 0, 1 => simp [heZ1_X1, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
                MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            | 0, 2 => simp [heZ1_X2, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
            | 1, 0 => simp [heZ1_X0, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
                MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            | 1, 1 => simp [heZ1_X1]
            | 1, 2 => simp [heZ1_X2, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        have heZ1_P : eZ1 P = H' := by
          dsimp only [P, homogReal3]; rw [map_sum]
          conv_rhs => rw [H'.as_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [MvPolynomial.monomial_eq, map_mul]
          dsimp only [eZ1]
          rw [MvPolynomial.eval₂Hom_C,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
            Matrix.cons_val_one,
            Matrix.cons_val, one_pow, mul_one, Finsupp.add_apply, Finsupp.single_apply,
            Fin.isValue, ite_true, show (0 : Fin 3) ≠ 1 by decide,
            show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
            show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 1 by decide, ite_false, add_zero, zero_add]
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
        rw [heZ1_ev, heZ1_pd, heZ1_P]
    obtain ⟨h0, h1⟩ := hpd_phi P
    rw [hH_phi, h0, h1]
    simp only [map_add, map_mul, MvPolynomial.eval_C, hev_phi, hPz,
      show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, hP_pd 0, hP_pd 1]
    constructor
    · dsimp only [D]; field_simp [hD]; ring
    · dsimp only [D]; field_simp [hD]; ring
  obtain ⟨hFx, hFy⟩ := hpd_rel d F hF hF0
  obtain ⟨hGx, hGy⟩ := hpd_rel k G hG hG0
  simp only [map_sub, map_mul, hFx, hFy, hGx, hGy]
  have hdet : ((1 + β * y) / D) * ((1 + α * x) / D) - (-α * y / D) * (-β * x / D) = 1 / D := by
    dsimp only [D]; field_simp [hD]; ring
  have hfac :
      D ^ (d - 1) * ((1 + β * y) / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 F') +
        -α * y / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 F')) *
      (D ^ (k - 1) * (-β * x / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 G') +
        (1 + α * x) / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 G'))) -
      D ^ (d - 1) * (-β * x / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 F') +
        (1 + α * x) / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 F')) *
      (D ^ (k - 1) * ((1 + β * y) / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 G') +
        -α * y / D * MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 G'))) =
      (D ^ (d - 1) * D ^ (k - 1) * (1 / D)) *
      (MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 F') *
        MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 G') -
       MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 F') *
        MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 G')) := by
    linear_combination
      (D ^ (d - 1) * D ^ (k - 1) *
        (MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 F') *
          MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 G') -
         MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 1 F') *
          MvPolynomial.eval ![x / D, y / D] (MvPolynomial.pderiv 0 G'))) * hdet
  rw [hfac]
  have hne : D ^ (d - 1) * D ^ (k - 1) * (1 / D) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hD) (pow_ne_zero _ hD)) (one_div_ne_zero hD)
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hne, fun h ↦ by rw [h, mul_zero]⟩

/-- Given `ε > 0` and two nonzero vectors `p₀ p₁ : Fin 3 → ℂ`, there exist `α, β ∈ (-ε, ε)`
such that `pᵢ 2 + α * pᵢ 0 + β * pᵢ 1 ≠ 0` for `i = 0, 1`. -/
lemma exists_small_real_chart_avoiding {ε : ℝ} (hε : 0 < ε)
    {p₀ p₁ : Fin 3 → ℂ} (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) :
    ∃ α β : ℝ, |α| < ε ∧ |β| < ε ∧
      p₀ 2 + (α : ℂ) * p₀ 0 + (β : ℂ) * p₀ 1 ≠ 0 ∧
      p₁ 2 + (α : ℂ) * p₁ 0 + (β : ℂ) * p₁ 1 ≠ 0 := by
  classical
  have hbadβ : ∀ p : Fin 3 → ℂ, p ≠ 0 →
      Set.Finite { β : ℝ | p 0 = 0 ∧ p 2 + (β : ℂ) * p 1 = 0 } := by
    intro p hp
    by_cases h1 : p 1 = 0
    · refine Set.finite_empty.subset fun β ⟨h0, h2⟩ ↦ ?_
      rw [h1, mul_zero, add_zero] at h2
      exact hp (by ext i; fin_cases i <;> assumption)
    · refine (Set.finite_singleton (-(p 2 / p 1)).re).subset fun β ⟨_, h2⟩ ↦ ?_
      simp only [Set.mem_singleton_iff]
      have hβ : (β : ℂ) = -(p 2 / p 1) := by
        field_simp [h1]; linear_combination h2
      simpa using congr_arg Complex.re hβ
  have hfinβ : ({ β : ℝ | p₀ 0 = 0 ∧ p₀ 2 + (β : ℂ) * p₀ 1 = 0 } ∪
      { β : ℝ | p₁ 0 = 0 ∧ p₁ 2 + (β : ℂ) * p₁ 1 = 0 }).Finite :=
    (hbadβ p₀ hp₀).union (hbadβ p₁ hp₁)
  obtain ⟨β, hβI, hβnot⟩ := Set.Infinite.nonempty
    ((Set.Ioo_infinite (show -ε < ε by linarith)).diff hfinβ)
  have hbadα : ∀ p : Fin 3 → ℂ, ¬ (p 0 = 0 ∧ p 2 + (β : ℂ) * p 1 = 0) →
      Set.Finite { α : ℝ | p 2 + (α : ℂ) * p 0 + (β : ℂ) * p 1 = 0 } := by
    intro p hnot
    by_cases h0 : p 0 = 0
    · refine Set.finite_empty.subset fun α hα ↦ ?_
      simp only [Set.mem_setOf_eq] at hα
      rw [h0, mul_zero, add_zero] at hα
      exact hnot ⟨h0, hα⟩
    · refine (Set.finite_singleton (-((p 2 + (β : ℂ) * p 1) / p 0)).re).subset fun α hα ↦ ?_
      simp only [Set.mem_setOf_eq] at hα
      simp only [Set.mem_singleton_iff]
      have hαc : (α : ℂ) = -((p 2 + (β : ℂ) * p 1) / p 0) := by
        field_simp [h0]; linear_combination hα
      simpa using congr_arg Complex.re hαc
  have hfinα : ({ α : ℝ | p₀ 2 + (α : ℂ) * p₀ 0 + (β : ℂ) * p₀ 1 = 0 } ∪
      { α : ℝ | p₁ 2 + (α : ℂ) * p₁ 0 + (β : ℂ) * p₁ 1 = 0 }).Finite :=
    (hbadα p₀ (fun h ↦ hβnot (Or.inl h))).union (hbadα p₁ (fun h ↦ hβnot (Or.inr h)))
  obtain ⟨α, hαI, hαnot⟩ := Set.Infinite.nonempty
    ((Set.Ioo_infinite (show -ε < ε by linarith)).diff hfinα)
  exact ⟨α, β, abs_lt.mpr hαI, abs_lt.mpr hβI,
    fun h ↦ hαnot (Or.inl h), fun h ↦ hαnot (Or.inr h)⟩

/-- Helper: `chartTransformReal` of a degree-`d` polynomial `F` has complexification equal to
`evalZ1 (linAlgHom3 M (homogPoly3 d F_ℂ))` where `M = ![![1, 0, 0], ![0, 1, 0], ![-α, -β, 1]]`. -/
lemma chartTransformReal_map_complex (d : ℕ) (α β : ℝ) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F.totalDegree ≤ d) :
    let M : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![-(α : ℂ), -(β : ℂ), 1]]
    (chartTransformReal d α β F).map (algebraMap ℝ ℂ) =
      evalZ1 (linAlgHom3 M (homogPoly3 d (F.map (algebraMap ℝ ℂ)))) := by
  intro M
  have hhom_map : (homogReal3 d F).map (algebraMap ℝ ℂ) =
      homogPoly3 d (F.map (algebraMap ℝ ℂ)) := by
    dsimp only [homogReal3, homogPoly3]
    rw [map_sum]
    have hsupp : (F.map (algebraMap ℝ ℂ)).support = F.support := by
      ext e
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq,
        map_eq_zero_iff (algebraMap ℝ ℂ) Complex.ofReal_injective]
    rw [hsupp]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.coeff_map]
  have hcomp : ∀ P : MvPolynomial (Fin 3) ℝ,
      (MvPolynomial.eval₂Hom MvPolynomial.C
        ![MvPolynomial.X 0, MvPolynomial.X 1,
          1 - MvPolynomial.C α * MvPolynomial.X 0 - MvPolynomial.C β * MvPolynomial.X 1] P).map
        (algebraMap ℝ ℂ) =
      evalZ1 (linAlgHom3 M (P.map (algebraMap ℝ ℂ))) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [evalZ1, linAlgHom3]
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]; congr 1
      fin_cases i
      · simp [evalZ1, linAlgHom3, linSubst3, M, Fin.sum_univ_three]
      · simp [evalZ1, linAlgHom3, linSubst3, M, Fin.sum_univ_three]
      · simp [evalZ1, linAlgHom3, linSubst3, M, Fin.sum_univ_three, sub_eq_add_neg]; ring
  dsimp only [chartTransformReal]
  rw [hcomp, hhom_map]

set_option maxHeartbeats 1600000 in
/-- Helper: If `F` has degree `d` and `F_ℂ` is irreducible, then `chartTransformReal d α β F`
has complexification irreducible and of total degree `d`. -/
lemma chartTransformReal_irreducible_complex {d : ℕ} (hd : 2 ≤ d) (α β : ℝ)
    {F : MvPolynomial (Fin 2) ℝ} (hF_deg : F.totalDegree = d)
    (hFC_irr : Irreducible (F.map (algebraMap ℝ ℂ))) :
    Irreducible ((chartTransformReal d α β F).map (algebraMap ℝ ℂ)) ∧
      ((chartTransformReal d α β F).map (algebraMap ℝ ℂ)).totalDegree = d := by
  set F_ℂ := F.map (algebraMap ℝ ℂ)
  set F_hom := homogPoly3 d F_ℂ
  set M : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![-(α : ℂ), -(β : ℂ), 1]]
  set F'_hom := linAlgHom3 M F_hom
  have hFC_deg : F_ℂ.totalDegree = d := by
    rw [totalDegree_map_complex, hF_deg]
  have hF'_eq : (chartTransformReal d α β F).map (algebraMap ℝ ℂ) = evalZ1 F'_hom :=
    chartTransformReal_map_complex d α β F (le_of_eq hF_deg)
  have hF_hom_hom : F_hom.IsHomogeneous d := homogPoly3_isHomogeneous (le_of_eq hFC_deg)
  have hF'_hom_hom : F'_hom.IsHomogeneous d := isHomogeneous_linAlgHom3 M hF_hom_hom
  have hF_hom_irr : Irreducible F_hom := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have := hu.map evalZ1
      rw [evalZ1_homogPoly3 (le_of_eq hFC_deg)] at this
      exact hFC_irr.not_isUnit this
    · have ha_ne : a ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hab
        have := congr_arg evalZ1 hab
        rw [evalZ1_homogPoly3 (le_of_eq hFC_deg), map_zero] at this
        exact hFC_irr.ne_zero this
      have hb_ne : b ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hab
        have := congr_arg evalZ1 hab
        rw [evalZ1_homogPoly3 (le_of_eq hFC_deg), map_zero] at this
        exact hFC_irr.ne_zero this
      have hF_hom_ne : F_hom ≠ 0 := fun h0 ↦ hFC_irr.ne_zero (by
        rw [← evalZ1_homogPoly3 (le_of_eq hFC_deg), show homogPoly3 d F_ℂ = F_hom from rfl, h0,
          map_zero])
      obtain ⟨ka, hka⟩ := isHomogeneous_of_dvd_homogeneous hF_hom_hom hF_hom_ne ⟨b, hab⟩
      obtain ⟨kb, hkb⟩ := isHomogeneous_of_dvd_homogeneous hF_hom_hom hF_hom_ne
        ⟨a, by rw [mul_comm]; exact hab⟩
      have hkab : ka + kb = d := by
        obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF_hom_ne
        have h1 := (hka.mul hkb) (by rw [← hab]; exact MvPolynomial.mem_support_iff.mp he)
        have h2 := hF_hom_hom (MvPolynomial.mem_support_iff.mp he)
        exact h1.symm.trans h2
      have hev := congr_arg evalZ1 hab
      rw [evalZ1_homogPoly3 (le_of_eq hFC_deg), map_mul] at hev
      rcases hFC_irr.isUnit_or_isUnit hev with hua | hub
      · left
        rcases mvPoly_isUnit_iff_C.mp hua with ⟨c, hc_u, hc⟩
        have hka0 : ka = 0 := by
          by_contra hkne
          have ha_eq : a = MvPolynomial.C c * MvPolynomial.X 2 ^ ka := by
            have hC_hom : (MvPolynomial.C c * (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ ka).IsHomogeneous ka := by
              simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul
                ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow ka)
            have hdiff : evalZ1 (a - MvPolynomial.C c * MvPolynomial.X 2 ^ ka) = 0 := by
              rw [map_sub, ← hc, map_mul, map_pow]; simp [evalZ1]
            exact sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_evalZ1_eq_zero (hka.sub hC_hom) hdiff)
          have hX2_dvd : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ F_hom := by
            rw [hab, ha_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hkne) _) _
          rcases hX2_dvd with ⟨Q, hQ⟩
          have hQ_hom : Q.IsHomogeneous (d - 1) := by
            have hQ_ne : Q ≠ 0 := fun h0 ↦ hF_hom_ne (by rw [hQ, h0, mul_zero])
            obtain ⟨kQ, hkQ⟩ := isHomogeneous_of_dvd_homogeneous hF_hom_hom hF_hom_ne
              ⟨MvPolynomial.X 2, by rw [mul_comm]; exact hQ⟩
            have h1k : 1 + kQ = d := by
              obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF_hom_ne
              have w1 := ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).mul hkQ)
                (by rw [← hQ]; exact MvPolynomial.mem_support_iff.mp he)
              have w2 := hF_hom_hom (MvPolynomial.mem_support_iff.mp he)
              exact w1.symm.trans w2
            rwa [show d - 1 = kQ by omega]
          have hFC_le : F_ℂ.totalDegree ≤ d - 1 := by
            rw [← evalZ1_homogPoly3 (le_of_eq hFC_deg), show homogPoly3 d F_ℂ = F_hom from rfl,
              hQ, map_mul]
            have hX2_1 : evalZ1 (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) = 1 := by simp [evalZ1]
            rw [hX2_1, one_mul, MvPolynomial.totalDegree]
            refine Finset.sup_le fun e he ↦ ?_
            rw [Q.as_sum, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
            obtain ⟨e', he', hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
            rw [evalZ1_monomial_public, MvPolynomial.coeff_monomial] at hcne
            split_ifs at hcne with hEq
            · subst hEq
              have hw := hQ_hom (MvPolynomial.mem_support_iff.mp he')
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
                Fin.sum_univ_three] at hw
              simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              simp [Finsupp.add_apply, Finsupp.single_apply]; omega
            · exact absurd rfl hcne
          omega
        subst hka0
        have ha_eq : a = MvPolynomial.C c := by
          have hdiff : evalZ1 (a - MvPolynomial.C c) = 0 := by
            rw [map_sub, ← hc]; simp [evalZ1]
          exact sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_evalZ1_eq_zero
            (hka.sub (MvPolynomial.isHomogeneous_C (Fin 3) c)) hdiff)
        rw [ha_eq]; exact hc_u.map MvPolynomial.C
      · right
        rcases mvPoly_isUnit_iff_C.mp hub with ⟨c, hc_u, hc⟩
        have hkb0 : kb = 0 := by
          by_contra hkne
          have hb_eq : b = MvPolynomial.C c * MvPolynomial.X 2 ^ kb := by
            have hC_hom : (MvPolynomial.C c * (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ kb).IsHomogeneous kb := by
              simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul
                ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow kb)
            have hdiff : evalZ1 (b - MvPolynomial.C c * MvPolynomial.X 2 ^ kb) = 0 := by
              rw [map_sub, ← hc, map_mul, map_pow]; simp [evalZ1]
            exact sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_evalZ1_eq_zero (hkb.sub hC_hom) hdiff)
          have hX2_dvd : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ F_hom := by
            rw [hab, hb_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ hkne) _) _
          rcases hX2_dvd with ⟨Q, hQ⟩
          have hQ_hom : Q.IsHomogeneous (d - 1) := by
            have hQ_ne : Q ≠ 0 := fun h0 ↦ hF_hom_ne (by rw [hQ, h0, mul_zero])
            obtain ⟨kQ, hkQ⟩ := isHomogeneous_of_dvd_homogeneous hF_hom_hom hF_hom_ne
              ⟨MvPolynomial.X 2, by rw [mul_comm]; exact hQ⟩
            have h1k : 1 + kQ = d := by
              obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF_hom_ne
              have w1 := ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).mul hkQ)
                (by rw [← hQ]; exact MvPolynomial.mem_support_iff.mp he)
              have w2 := hF_hom_hom (MvPolynomial.mem_support_iff.mp he)
              exact w1.symm.trans w2
            rwa [show d - 1 = kQ by omega]
          have hFC_le : F_ℂ.totalDegree ≤ d - 1 := by
            rw [← evalZ1_homogPoly3 (le_of_eq hFC_deg), show homogPoly3 d F_ℂ = F_hom from rfl,
              hQ, map_mul]
            have hX2_1 : evalZ1 (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) = 1 := by simp [evalZ1]
            rw [hX2_1, one_mul, MvPolynomial.totalDegree]
            refine Finset.sup_le fun e he ↦ ?_
            rw [Q.as_sum, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
            obtain ⟨e', he', hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
            rw [evalZ1_monomial_public, MvPolynomial.coeff_monomial] at hcne
            split_ifs at hcne with hEq
            · subst hEq
              have hw := hQ_hom (MvPolynomial.mem_support_iff.mp he')
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
                Fin.sum_univ_three] at hw
              simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              simp [Finsupp.add_apply, Finsupp.single_apply]; omega
            · exact absurd rfl hcne
          omega
        subst hkb0
        have hb_eq : b = MvPolynomial.C c := by
          have hdiff : evalZ1 (b - MvPolynomial.C c) = 0 := by
            rw [map_sub, ← hc]; simp [evalZ1]
          exact sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_evalZ1_eq_zero
            (hkb.sub (MvPolynomial.isHomogeneous_C (Fin 3) c)) hdiff)
        rw [hb_eq]; exact hc_u.map MvPolynomial.C
  let Minv : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![(α : ℂ), (β : ℂ), 1]]
  have hMM : M * Minv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.one_apply]
  have hMM' : Minv * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.one_apply]
  have hleft_inv : ∀ P : MvPolynomial (Fin 3) ℂ, linAlgHom3 Minv (linAlgHom3 M P) = P := by
    intro P
    have h : (linAlgHom3 Minv).comp (linAlgHom3 M) = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
      rw [linAlgHom3_comp, hMM, linAlgHom3_one]
    exact AlgHom.congr_fun h P
  have hright_inv : ∀ P : MvPolynomial (Fin 3) ℂ, linAlgHom3 M (linAlgHom3 Minv P) = P := by
    intro P
    have h : (linAlgHom3 M).comp (linAlgHom3 Minv) = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
      rw [linAlgHom3_comp, hMM', linAlgHom3_one]
    exact AlgHom.congr_fun h P
  let eM : MvPolynomial (Fin 3) ℂ ≃+* MvPolynomial (Fin 3) ℂ :=
    { toFun := linAlgHom3 M
      invFun := linAlgHom3 Minv
      left_inv := hleft_inv
      right_inv := hright_inv
      map_mul' := map_mul (linAlgHom3 M)
      map_add' := map_add (linAlgHom3 M) }
  have heM_F' : eM.symm F'_hom = F_hom := hleft_inv F_hom
  have hF'_hom_irr : Irreducible F'_hom :=
    ⟨fun hu ↦ hF_hom_irr.not_isUnit (by
       have h1 : IsUnit (eM.symm F'_hom) := hu.map eM.symm.toRingHom
       rwa [heM_F'] at h1),
     fun a b hab ↦ by
       have h1 : F_hom = eM.symm a * eM.symm b := by
         have h2 := congr_arg eM.symm hab
         rwa [heM_F', map_mul] at h2
       rcases hF_hom_irr.isUnit_or_isUnit h1 with ha | hb
       · left; have h2 : IsUnit (eM (eM.symm a)) := ha.map eM.toRingHom; rwa [eM.right_inv a] at h2
       · right; have h2 : IsUnit (eM (eM.symm b)) := hb.map eM.toRingHom; rwa [eM.right_inv b] at h2⟩
  have hX2_ndvd : ¬ (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ F'_hom := by
    rintro ⟨Q, hQ⟩
    have hX2_nu : ¬ IsUnit (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) := by
      intro hu; rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, -, hc⟩
      have h2 := congr_arg (fun q ↦ q.coeff (Finsupp.single (2 : Fin 3) 1)) hc
      rw [MvPolynomial.coeff_C, if_neg (by intro hz; have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) hz; simp at this),
        MvPolynomial.coeff_X] at h2
      simp only [↓reduceIte] at h2
      exact one_ne_zero h2.symm
    have hQ_u := (hF'_hom_irr.isUnit_or_isUnit hQ).resolve_left hX2_nu
    rcases mvPoly_isUnit_iff_C.mp hQ_u with ⟨c, -, hQc⟩
    have hF1 : F'_hom.IsHomogeneous 1 := by
      rw [hQ, ← hQc, mul_comm]
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF'_hom_irr.ne_zero
    have h1d : (1 : ℕ) = d := (hF1 (MvPolynomial.mem_support_iff.mp he)).symm.trans
      (hF'_hom_hom (MvPolynomial.mem_support_iff.mp he))
    omega
  have hdeg_eq : (evalZ1 F'_hom).totalDegree = d := by
    have hle : (evalZ1 F'_hom).totalDegree ≤ d := by
      rw [← hF'_eq, totalDegree_map_complex]
      exact chartTransformReal_totalDegree_le d α β F (le_of_eq hF_deg)
    by_contra hne
    have hlt : (evalZ1 F'_hom).totalDegree < d := lt_of_le_of_ne hle hne
    have he2_pos : ∀ e ∈ F'_hom.support, 1 ≤ e 2 := by
      intro e he
      have hw := hF'_hom_hom (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      have hev : (evalZ1 F'_hom).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = F'_hom.coeff e := by
        conv_lhs => rw [F'_hom.as_sum, map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single e]
        · rw [evalZ1_monomial_public, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro e' he' hne'
          rw [evalZ1_monomial_public, MvPolynomial.coeff_monomial, if_neg]
          intro hEq
          have h0' : e' 0 = e 0 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
            simpa [Finsupp.add_apply, Finsupp.single_apply] using this
          have h1' : e' 1 = e 1 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
            simpa [Finsupp.add_apply, Finsupp.single_apply] using this
          have hw' := hF'_hom_hom (MvPolynomial.mem_support_iff.mp he')
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hw'
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw'
          have h2' : e' 2 = e 2 := by omega
          exact hne' (by ext i; fin_cases i <;> assumption)
        · intro hnot; exact absurd he hnot
      have hmem : (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1)) ∈ (evalZ1 F'_hom).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hev]; exact MvPolynomial.mem_support_iff.mp he)
      have hle' := MvPolynomial.le_totalDegree hmem
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle'
      simp [Finsupp.add_apply, Finsupp.single_apply] at hle'
      omega
    apply hX2_ndvd
    refine ⟨∑ e ∈ F'_hom.support, MvPolynomial.monomial (e - Finsupp.single 2 1) (F'_hom.coeff e), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [F'_hom.as_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have h2 := he2_pos e he
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congr_arg (fun s ↦ MvPolynomial.monomial s (F'_hom.coeff e)) ?_
    ext i; fin_cases i <;> simp; omega
  rw [hF'_eq]
  refine ⟨⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩, hdeg_eq⟩
  · rcases mvPoly_isUnit_iff_C.mp hu with ⟨c, -, hc⟩
    have : (evalZ1 F'_hom).totalDegree = 0 := by rw [← hc, MvPolynomial.totalDegree_C]
    omega
  · have ha0 : a ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hab
      have : (evalZ1 F'_hom).totalDegree = 0 := by rw [hab, MvPolynomial.totalDegree_zero]
      omega
    have hb0 : b ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hab
      have : (evalZ1 F'_hom).totalDegree = 0 := by rw [hab, MvPolynomial.totalDegree_zero]
      omega
    have hdeg_sum : a.totalDegree + b.totalDegree = d := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, hdeg_eq]
    set A := homogPoly3 a.totalDegree a
    set B := homogPoly3 b.totalDegree b
    have hAB_hom : (A * B).IsHomogeneous d := by
      have h := (homogPoly3_isHomogeneous (a := a) le_rfl).mul
        (homogPoly3_isHomogeneous (a := b) le_rfl)
      rwa [hdeg_sum] at h
    have hF'_eq_AB : F'_hom = A * B := by
      apply sub_eq_zero.mp
      apply eq_zero_of_isHomogeneous_of_evalZ1_eq_zero (hF'_hom_hom.sub hAB_hom)
      rw [map_sub, map_mul, evalZ1_homogPoly3 le_rfl, evalZ1_homogPoly3 le_rfl, hab, sub_self]
    rcases hF'_hom_irr.isUnit_or_isUnit hF'_eq_AB with huA | huB
    · left; have h := huA.map evalZ1; rwa [evalZ1_homogPoly3 le_rfl] at h
    · right; have h := huB.map evalZ1; rwa [evalZ1_homogPoly3 le_rfl] at h

/-- Given 3 disjoint periodic orbits `γ : Fin 3 → ℝ → ℝ × ℝ` on an irreducible real quartic `F`
and a real projective chart `(α, β)` with `1 + α x + β y > 0` on all 3 orbits, any nonzero real
conic `G'` (`totalDegree ≤ 2`) vanishing at the 3 transformed basepoints `Φ(γ i 0)` has total
weighted intersection count `S.card + T.card ≥ 6` with `F' = chartTransformReal 4 α β F` on the
transformed orbits (all of which avoid any singular point of `F'`). -/
lemma orbit_weighted_zeros_in_chart (X : PlanarPolyVF) {F : MvPolynomial (Fin 2) ℝ}
    (hF_irr : Irreducible F) (hF_deg : F.totalDegree = 4)
    (hF_inv : F ∣ X.P * MvPolynomial.pderiv 0 F + X.Q * MvPolynomial.pderiv 1 F)
    (T : Fin 3 → ℝ) (γ : Fin 3 → ℝ → ℝ × ℝ)
    (hper : ∀ i, X.IsPeriodicOrbit (T i) (γ i))
    (hon : ∀ i t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] F = 0)
    (hdisj : ∀ i j, i ≠ j → Set.range (γ i) ≠ Set.range (γ j))
    (α β : ℝ) (hD_pos : ∀ i t, 0 < 1 + α * (γ i t).1 + β * (γ i t).2)
    (G' : MvPolynomial (Fin 2) ℝ) (hG'_ne : G' ≠ 0) (hG'_deg : G'.totalDegree ≤ 2)
    (hG'_base : ∀ i : Fin 3,
      let D := 1 + α * (γ i 0).1 + β * (γ i 0).2
      MvPolynomial.eval ![(γ i 0).1 / D, (γ i 0).2 / D] G' = 0) :
    let F' := chartTransformReal 4 α β F
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
      (p.1 / (1 + α * p.1 + β * p.2), p.2 / (1 + α * p.1 + β * p.2))
    ∃ (S T_tan : Finset (ℝ × ℝ)), T_tan ⊆ S ∧
      (∀ q ∈ S, ∃ (i : Fin 3) (t : ℝ), q = Φ (γ i t)) ∧
      (∀ q ∈ S, MvPolynomial.eval ![q.1, q.2] F' = 0 ∧ MvPolynomial.eval ![q.1, q.2] G' = 0) ∧
      (∀ q ∈ T_tan, MvPolynomial.eval ![q.1, q.2]
        (MvPolynomial.pderiv 0 F' * MvPolynomial.pderiv 1 G' -
         MvPolynomial.pderiv 1 F' * MvPolynomial.pderiv 0 G') = 0) ∧
      6 ≤ S.card + T_tan.card := by
  classical
  intro F' Φ
  set G := chartTransformReal 2 (-α) (-β) G'
  have hG_deg : G.totalDegree ≤ 2 := chartTransformReal_totalDegree_le 2 (-α) (-β) G' hG'_deg
  have hG_ne : G ≠ 0 := by
    intro h0
    have hinv := chartTransformReal_inv 2 (-α) (-β) hG'_deg
    rw [neg_neg, neg_neg, show chartTransformReal 2 (-α) (-β) G' = G from rfl, h0] at hinv
    dsimp only [chartTransformReal, homogReal3] at hinv
    simp at hinv
    exact hG'_ne hinv.symm
  have hG_back : chartTransformReal 2 α β G = G' := by
    have h := chartTransformReal_inv 2 (-α) (-β) hG'_deg
    simpa [G] using h
  have hG_not_dvd : ¬ (F ∣ G) := by
    rintro ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hG_ne (by rw [hQ, h0, mul_zero])
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hF_irr.ne_zero hQ_ne
    rw [← hQ, hF_deg] at hdeg; omega
  have hG_eval_orb : ∀ (i : Fin 3) (t : ℝ),
      let D := 1 + α * (γ i t).1 + β * (γ i t).2
      MvPolynomial.eval ![(γ i t).1, (γ i t).2] G =
        D ^ 2 * MvPolynomial.eval ![(γ i t).1 / D, (γ i t).2 / D] G' := by
    intro i t D
    have hD_ne : D ≠ 0 := (hD_pos i t).ne'
    have h1 := eval_chartTransformReal 2 α β hG_deg (γ i t).1 (γ i t).2 hD_ne
    dsimp only at h1
    rw [hG_back] at h1
    dsimp only [D]
    rw [h1, mul_div_cancel₀ _ (pow_ne_zero 2 hD_ne)]
  have hG_deg1 : 1 ≤ G.totalDegree := by
    by_contra h0
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show G.totalDegree = 0 by omega)
    have h0' := hG_eval_orb 0 0
    dsimp only at h0'
    rw [hc, hG'_base 0, mul_zero, MvPolynomial.eval_C] at h0'
    exact hG_ne (by rw [hc, h0', map_zero])
  have horb : ∀ i : Fin 3,
      ∃ (Si Ti : Finset (ℝ × ℝ)), Ti ⊆ Si ∧
        (∀ q ∈ Si, q ∈ Set.range (γ i)) ∧
        (∀ q ∈ Si, MvPolynomial.eval ![q.1, q.2] G = 0) ∧
        (∀ q ∈ Ti, MvPolynomial.eval ![q.1, q.2]
          (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
           MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) = 0) ∧
        2 ≤ Si.card + Ti.card := by
    intro i
    have hG0 : MvPolynomial.eval ![(γ i 0).1, (γ i 0).2] G = 0 := by
      rw [hG_eval_orb i 0, hG'_base i, mul_zero]
    have hGn : ∃ t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] G ≠ 0 := by
      by_contra hall; push Not at hall
      exact not_eval_eq_zero_on_periodicOrbit (hper i) hF_irr (by omega)
        hG_ne hG_deg1 hG_not_dvd (hon i) hall
    rcases periodicOrbit_weighted_zeros X (hper i) F G (hon i) ⟨0, hG0⟩ hGn with
      ⟨p₁, p₂, hp₁, hp₂, hne, hG₁, hG₂⟩ | ⟨p, hp, hGp, hJ⟩
    · refine ⟨{p₁, p₂}, ∅, Finset.empty_subset _, ?_, ?_, by simp, ?_⟩
      · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp₁
        · rw [Finset.mem_singleton.mp hq]; exact hp₂
      · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hG₁
        · rw [Finset.mem_singleton.mp hq]; exact hG₂
      · simp [Finset.card_pair hne]
    · refine ⟨{p}, {p}, subset_rfl, ?_, ?_, ?_, by simp⟩
      · intro q hq; rw [Finset.mem_singleton.mp hq]; exact hp
      · intro q hq; rw [Finset.mem_singleton.mp hq]; exact hGp
      · intro q hq; rw [Finset.mem_singleton.mp hq]; simp only [map_sub, map_mul]; exact hJ
  choose Si Ti hTSi hSi_rng hSi_G hTi_J hcard_i using horb
  have hΦ_inj : ∀ {p₁ p₂ : ℝ × ℝ}, 0 < 1 + α * p₁.1 + β * p₁.2 → 0 < 1 + α * p₂.1 + β * p₂.2 →
      Φ p₁ = Φ p₂ → p₁ = p₂ := by
    intro p₁ p₂ h1 h2 hEq
    set D₁ := 1 + α * p₁.1 + β * p₁.2
    set D₂ := 1 + α * p₂.1 + β * p₂.2
    have hx : p₁.1 / D₁ = p₂.1 / D₂ := congr_arg Prod.fst hEq
    have hy : p₁.2 / D₁ = p₂.2 / D₂ := congr_arg Prod.snd hEq
    have hD_inv : 1 / D₁ = 1 / D₂ := by
      have h1_ne : 1 + α * p₁.1 + β * p₁.2 ≠ 0 := h1.ne'
      have h2_ne : 1 + α * p₂.1 + β * p₂.2 ≠ 0 := h2.ne'
      have h1' : 1 - α * (p₁.1 / D₁) - β * (p₁.2 / D₁) = 1 / D₁ := by
        dsimp only [D₁]; field_simp [h1_ne]; ring
      have h2' : 1 - α * (p₂.1 / D₂) - β * (p₂.2 / D₂) = 1 / D₂ := by
        dsimp only [D₂]; field_simp [h2_ne]; ring
      rw [← h1', ← h2', hx, hy]
    have hD_eq : D₁ = D₂ := by
      field_simp [h1.ne', h2.ne'] at hD_inv; exact hD_inv.symm
    rw [hD_eq] at hx hy
    exact Prod.ext (by field_simp [h2.ne'] at hx; exact hx)
      (by field_simp [h2.ne'] at hy; exact hy)
  let S_raw : Finset (ℝ × ℝ) := (Finset.univ : Finset (Fin 3)).biUnion Si
  let T_raw : Finset (ℝ × ℝ) := (Finset.univ : Finset (Fin 3)).biUnion Ti
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) Si := by
    intro i _ j _ hij
    change Disjoint (Si i) (Si j)
    rw [Finset.disjoint_left]
    intro q hqi hqj
    have hdisj_ij := periodicOrbit_disjoint_of_range_ne X (hper i) (hper j) (hdisj i j hij)
    exact Set.disjoint_left.mp hdisj_ij (hSi_rng i q hqi) (hSi_rng j q hqj)
  have hT_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) Ti := fun i hi j hj hij ↦
    (hS_disj hi hj hij).mono (hTSi i) (hTSi j)
  have hS_pos : ∀ q ∈ S_raw, 0 < 1 + α * q.1 + β * q.2 := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨i, -, hqi⟩
    obtain ⟨t, rfl⟩ := hSi_rng i q hqi
    exact hD_pos i t
  have hT_sub_S : T_raw ⊆ S_raw := Finset.biUnion_subset.mpr fun i hi ↦ (hTSi i).trans (Finset.subset_biUnion_of_mem Si hi)
  refine ⟨S_raw.image Φ, T_raw.image Φ, Finset.image_subset_image hT_sub_S, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩
    obtain ⟨t, rfl⟩ := hSi_rng i p hpi
    exact ⟨i, t, rfl⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩
    obtain ⟨t, rfl⟩ := hSi_rng i p hpi
    have hDp : 1 + α * (γ i t).1 + β * (γ i t).2 ≠ 0 := (hD_pos i t).ne'
    constructor
    · dsimp only [Φ, F']
      rw [eval_chartTransformReal 4 α β (le_of_eq hF_deg) _ _ hDp, hon i t, zero_div]
    · dsimp only [Φ]
      rw [← hG_back, eval_chartTransformReal 2 α β hG_deg _ _ hDp, hSi_G i _ hpi, zero_div]
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_biUnion.mp hp with ⟨i, -, hpi⟩
    obtain ⟨t, rfl⟩ := hSi_rng i p (hTSi i hpi)
    have hDp : 1 + α * (γ i t).1 + β * (γ i t).2 ≠ 0 := (hD_pos i t).ne'
    have hiff := jacobian_chartTransformReal_iff 4 2 α β (le_of_eq hF_deg) hG_deg
      (γ i t).1 (γ i t).2 hDp (hon i t) (hSi_G i _ (hTSi i hpi))
    rw [hG_back] at hiff
    exact hiff.mp (hTi_J i _ hpi)
  · have hSc : (S_raw.image Φ).card = S_raw.card :=
      Finset.card_image_of_injOn fun a ha b hb hEq ↦ hΦ_inj (hS_pos a ha) (hS_pos b hb) hEq
    have hTc : (T_raw.image Φ).card = T_raw.card :=
      Finset.card_image_of_injOn fun a ha b hb hEq ↦
        hΦ_inj (hS_pos a (hT_sub_S ha)) (hS_pos b (hT_sub_S hb)) hEq
    rw [hSc, hTc, Finset.card_biUnion hS_disj, Finset.card_biUnion hT_disj,
      ← Finset.sum_add_distrib]
    have hsum : ∑ i : Fin 3, ((Si i).card + (Ti i).card) ≥ ∑ _i : Fin 3, 2 :=
      Finset.sum_le_sum fun i _ ↦ hcard_i i
    simpa using hsum

private lemma evalComplex_eq_zero_of_re_im {z : ℂ} (hre : z.re = 0) (him : z.im = 0) :
    z = 0 :=
  Complex.ext hre him

private lemma evalComplex_conj_eq_zero {P : MvPolynomial (Fin 2) ℝ} {a b : ℂ}
    (h : MvPolynomial.eval ![a, b] (P.map (algebraMap ℝ ℂ)) = 0) :
    MvPolynomial.eval ![star a, star b] (P.map (algebraMap ℝ ℂ)) = 0 := by
  have hconj : ∀ Q : MvPolynomial (Fin 2) ℝ,
      MvPolynomial.eval ![star a, star b] (Q.map (algebraMap ℝ ℂ)) =
        star (MvPolynomial.eval ![a, b] (Q.map (algebraMap ℝ ℂ))) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, map_add, map_add, star_add, hp, hq]
    | mul_X p j hp => rw [map_mul, map_mul, map_mul, star_mul', hp]; fin_cases j <;> simp [mul_comm]
  rw [hconj P, h, star_zero]

set_option maxHeartbeats 1600000 in
/-- Case 1 of `singular_quartic_orbit_bound`: if `F_hom` has two non-proportional projective
singular points `p₀, p₁ : Fin 3 → ℂ`, then `F` cannot carry 3 disjoint periodic orbits. -/
lemma singular_quartic_two_sing_contradiction (X : PlanarPolyVF)
    {F : MvPolynomial (Fin 2) ℝ} (hF_irr : Irreducible F) (hF_deg : F.totalDegree = 4)
    (hF_inv : F ∣ X.P * MvPolynomial.pderiv 0 F + X.Q * MvPolynomial.pderiv 1 F)
    (T : Fin 3 → ℝ) (γ : Fin 3 → ℝ → ℝ × ℝ)
    (hper : ∀ i, X.IsPeriodicOrbit (T i) (γ i))
    (hon : ∀ i t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] F = 0)
    (hdisj : ∀ i j, i ≠ j → Set.range (γ i) ≠ Set.range (γ j))
    (p₀ p₁ : Fin 3 → ℂ) (hp₀_ne : p₀ ≠ 0) (hp₁_ne : p₁ ≠ 0)
    (hnonprop : ∀ c : ℂ, p₁ ≠ c • p₀)
    (hp₀_sing : ∀ j : Fin 3, MvPolynomial.eval p₀
      (MvPolynomial.pderiv j (homogPoly3 4 (F.map (algebraMap ℝ ℂ)))) = 0)
    (hp₁_sing : ∀ j : Fin 3, MvPolynomial.eval p₁
      (MvPolynomial.pderiv j (homogPoly3 4 (F.map (algebraMap ℝ ℂ)))) = 0) : False := by
  classical
  have hFC_irr : Irreducible (F.map (algebraMap ℝ ℂ)) :=
    irreducible_map_complex_of_periodicOrbit X (hper 0) hF_irr (by omega) (hon 0)
  choose Rfn hRfn using fun i : Fin 3 ↦ periodicOrbit_bounded X (hper i)
  let Rmax : ℝ := (insert (0 : ℝ) ((Finset.univ : Finset (Fin 3)).image Rfn)).max' (Finset.insert_nonempty _ _)
  have hRmax_nn : 0 ≤ Rmax := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  let ε : ℝ := 1 / (4 * (Rmax + 1))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨α, β, hα, hβ, hD₀, hD₁⟩ := exists_small_real_chart_avoiding hε_pos hp₀_ne hp₁_ne
  have hD_pos : ∀ i t, 0 < 1 + α * (γ i t).1 + β * (γ i t).2 := by
    intro i t
    have hb := hRfn i t
    have hRle : Rfn i ≤ Rmax := Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Rfn (Finset.mem_univ i)))
    have h1 : |α * (γ i t).1| ≤ ε * Rmax := by
      rw [abs_mul]
      exact mul_le_mul hα.le (hb.1.trans hRle) (abs_nonneg _) hε_pos.le
    have h2 : |β * (γ i t).2| ≤ ε * Rmax := by
      rw [abs_mul]
      exact mul_le_mul hβ.le (hb.2.trans hRle) (abs_nonneg _) hε_pos.le
    have h3 : ε * Rmax < 1 / 4 := by
      dsimp only [ε]
      rw [one_div_mul_eq_div]
      have hpos : (0 : ℝ) < 4 * (Rmax + 1) := by positivity
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have ha1 := (abs_le.mp h1).1
    have hb1 := (abs_le.mp h2).1
    linarith
  set F' := chartTransformReal 4 α β F
  set F'_ℂ := F'.map (algebraMap ℝ ℂ)
  obtain ⟨hF'_irr, hF'_deg⟩ := chartTransformReal_irreducible_complex (by omega : 2 ≤ 4) α β
    hF_deg hFC_irr
  set D₀ : ℂ := p₀ 2 + (α : ℂ) * p₀ 0 + (β : ℂ) * p₀ 1
  set D₁ : ℂ := p₁ 2 + (α : ℂ) * p₁ 0 + (β : ℂ) * p₁ 1
  set a₀ : ℂ × ℂ := (p₀ 0 / D₀, p₀ 1 / D₀)
  set a₁ : ℂ × ℂ := (p₁ 0 / D₁, p₁ 1 / D₁)
  have ha_ne : a₀ ≠ a₁ := by
    intro hEq
    have h0 : p₀ 0 / D₀ = p₁ 0 / D₁ := congr_arg Prod.fst hEq
    have h1 : p₀ 1 / D₀ = p₁ 1 / D₁ := congr_arg Prod.snd hEq
    apply hnonprop (D₁ / D₀)
    ext j; fin_cases j
    · change p₁ 0 = (D₁ / D₀) * p₀ 0
      field_simp [hD₀, hD₁] at h0 ⊢; linear_combination -h0
    · change p₁ 1 = (D₁ / D₀) * p₀ 1
      field_simp [hD₀, hD₁] at h1 ⊢; linear_combination -h1
    · change p₁ 2 = (D₁ / D₀) * p₀ 2
      have hp10 : p₁ 0 = (D₁ / D₀) * p₀ 0 := by field_simp [hD₀, hD₁] at h0 ⊢; linear_combination -h0
      have hp11 : p₁ 1 = (D₁ / D₀) * p₀ 1 := by field_simp [hD₀, hD₁] at h1 ⊢; linear_combination -h1
      have hD_rel : p₁ 2 = D₁ - (α : ℂ) * p₁ 0 - (β : ℂ) * p₁ 1 := by dsimp only [D₁]; ring
      have hD0_rel : p₀ 2 = D₀ - (α : ℂ) * p₀ 0 - (β : ℂ) * p₀ 1 := by dsimp only [D₀]; ring
      rw [hD_rel, hD0_rel, hp10, hp11]; field_simp [hD₀]
  have hsing_aff : ∀ (p : Fin 3 → ℂ) (hD : p 2 + (α : ℂ) * p 0 + (β : ℂ) * p 1 ≠ 0),
      (∀ j : Fin 3, MvPolynomial.eval p
        (MvPolynomial.pderiv j (homogPoly3 4 (F.map (algebraMap ℝ ℂ)))) = 0) →
      let D := p 2 + (α : ℂ) * p 0 + (β : ℂ) * p 1
      MvPolynomial.eval ![p 0 / D, p 1 / D] F'_ℂ = 0 ∧
      MvPolynomial.eval ![p 0 / D, p 1 / D] (MvPolynomial.pderiv 0 F'_ℂ) = 0 ∧
      MvPolynomial.eval ![p 0 / D, p 1 / D] (MvPolynomial.pderiv 1 F'_ℂ) = 0 := by
    intro p hD hps D
    set M : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, 0], ![0, 1, 0], ![-(α : ℂ), -(β : ℂ), 1]]
    set F_hom := homogPoly3 4 (F.map (algebraMap ℝ ℂ))
    set F'_hom := linAlgHom3 M F_hom
    have hF'_eq : F'_ℂ = evalZ1 F'_hom :=
      chartTransformReal_map_complex 4 α β F (le_of_eq hF_deg)
    have hMq : M.mulVec ![p 0 / D, p 1 / D, 1] = D⁻¹ • p := by
      ext i; fin_cases i
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_inv_mul]
      · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_inv_mul]
      · change (M.mulVec ![p 0 / D, p 1 / D, 1]) 2 = (D⁻¹ • p) 2
        simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, one_mul]
        dsimp only [D]; field_simp [hD]; ring
    have hF_hom_hom : F_hom.IsHomogeneous 4 :=
      homogPoly3_isHomogeneous (by rw [totalDegree_map_complex, hF_deg])
    have hF_p0 : MvPolynomial.eval p F_hom = 0 := by
      have heul := congr_arg (MvPolynomial.eval p) (prop_5_1_euler_homogeneous F_hom 4 hF_hom_hom)
      simp only [map_sum, Fin.sum_univ_three, map_add, map_mul, map_natCast,
        hps 0, hps 1, hps 2, mul_zero, add_zero] at heul
      exact (mul_eq_zero.mp heul.symm).resolve_left (by norm_num)
    have hevZ1 : ∀ P : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.eval ![p 0 / D, p 1 / D] (evalZ1 P) = MvPolynomial.eval ![p 0 / D, p 1 / D, 1] P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [evalZ1]
      | add a b ha hb => simp [ha, hb]
      | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha]; fin_cases j <;> simp [evalZ1]
    have heZ1_X0 : evalZ1 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [evalZ1]
    have heZ1_X1 : evalZ1 (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evalZ1]
    have heZ1_X2 : evalZ1 (MvPolynomial.X 2) = 1 := by simp [evalZ1]
    have hpderiv_Z1 : ∀ (i : Fin 2) (P : MvPolynomial (Fin 3) ℂ),
        evalZ1 (MvPolynomial.pderiv i.castSucc P) = MvPolynomial.pderiv i (evalZ1 P) := by
      intro i P
      induction P using MvPolynomial.induction_on with
      | C a => simp [evalZ1]
      | add a b ha hb => simp [ha, hb]
      | mul_X a j ha =>
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha]
        suffices hX : evalZ1 (MvPolynomial.pderiv i.castSucc (MvPolynomial.X j)) =
            MvPolynomial.pderiv i (evalZ1 (MvPolynomial.X j)) by rw [hX]
        match i, j with
        | 0, 0 => simp [heZ1_X0]
        | 0, 1 => simp [heZ1_X1, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        | 0, 2 => simp [heZ1_X2, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
        | 1, 0 => simp [heZ1_X0, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        | 1, 1 => simp [heZ1_X1]
        | 1, 2 => simp [heZ1_X2, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have hpd_hom : ∀ j : Fin 3, (MvPolynomial.pderiv j F_hom).IsHomogeneous 3 := fun j e he ↦ by
      rw [MvPolynomial.coeff_pderiv] at he
      have hne : F_hom.coeff (e + Finsupp.single j 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
      have hw := hF_hom_hom hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hw ⊢
      simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw ⊢
      fin_cases j <;> simp at hw ⊢ <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hF'_eq, hevZ1, eval_linAlgHom3, hMq, eval_smul_of_isHomogeneous hF_hom_hom, hF_p0, mul_zero]
    · rw [hF'_eq, ← hpderiv_Z1 0, hevZ1, pderiv_linAlgHom3, map_sum, Fin.sum_univ_three]
      simp only [map_mul, MvPolynomial.eval_C, eval_linAlgHom3, hMq]
      rw [eval_smul_of_isHomogeneous (hpd_hom 0), eval_smul_of_isHomogeneous (hpd_hom 1),
        eval_smul_of_isHomogeneous (hpd_hom 2), hps 0, hps 1, hps 2]
      simp
    · rw [hF'_eq, ← hpderiv_Z1 1, hevZ1, pderiv_linAlgHom3, map_sum, Fin.sum_univ_three]
      simp only [map_mul, MvPolynomial.eval_C, eval_linAlgHom3, hMq]
      rw [eval_smul_of_isHomogeneous (hpd_hom 0), eval_smul_of_isHomogeneous (hpd_hom 1),
        eval_smul_of_isHomogeneous (hpd_hom 2), hps 0, hps 1, hps 2]
      simp
  obtain ⟨ha0_0, ha0_x, ha0_y⟩ := hsing_aff p₀ hD₀ hp₀_sing
  obtain ⟨ha1_0, ha1_x, ha1_y⟩ := hsing_aff p₁ hD₁ hp₁_sing
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (p.1 / (1 + α * p.1 + β * p.2), p.2 / (1 + α * p.1 + β * p.2))
  have hex_conic : ∃ (G' : MvPolynomial (Fin 2) ℝ) (b₀ b₁ : ℂ × ℂ),
      G' ≠ 0 ∧ G'.totalDegree ≤ 2 ∧ b₀ ≠ b₁ ∧
      (∀ i : Fin 3, MvPolynomial.eval ![(Φ (γ i 0)).1, (Φ (γ i 0)).2] G' = 0) ∧
      (MvPolynomial.eval ![b₀.1, b₀.2] F'_ℂ = 0 ∧
       MvPolynomial.eval ![b₀.1, b₀.2] (MvPolynomial.pderiv 0 F'_ℂ) = 0 ∧
       MvPolynomial.eval ![b₀.1, b₀.2] (MvPolynomial.pderiv 1 F'_ℂ) = 0 ∧
       MvPolynomial.eval ![b₀.1, b₀.2] (G'.map (algebraMap ℝ ℂ)) = 0) ∧
      (MvPolynomial.eval ![b₁.1, b₁.2] F'_ℂ = 0 ∧
       MvPolynomial.eval ![b₁.1, b₁.2] (MvPolynomial.pderiv 0 F'_ℂ) = 0 ∧
       MvPolynomial.eval ![b₁.1, b₁.2] (MvPolynomial.pderiv 1 F'_ℂ) = 0 ∧
       MvPolynomial.eval ![b₁.1, b₁.2] (G'.map (algebraMap ℝ ℂ)) = 0) := by
    by_cases ha0_im : a₀.1.im ≠ 0 ∨ a₀.2.im ≠ 0
    · let a₀c : ℂ × ℂ := (star a₀.1, star a₀.2)
      have ha0_ne_c : a₀ ≠ a₀c := by
        intro hEq
        rcases ha0_im with h1 | h2
        · have := congr_arg (fun z : ℂ × ℂ ↦ z.1.im) hEq
          simp [a₀c] at this; exact h1 (by linarith)
        · have := congr_arg (fun z : ℂ × ℂ ↦ z.2.im) hEq
          simp [a₀c] at this; exact h2 (by linarith)
      let L : Fin 5 → MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := fun j ↦
        match j with
        | ⟨0, _⟩ => (MvPolynomial.aeval ![(Φ (γ 0 0)).1, (Φ (γ 0 0)).2]).toLinearMap
        | ⟨1, _⟩ => (MvPolynomial.aeval ![(Φ (γ 1 0)).1, (Φ (γ 1 0)).2]).toLinearMap
        | ⟨2, _⟩ => (MvPolynomial.aeval ![(Φ (γ 2 0)).1, (Φ (γ 2 0)).2]).toLinearMap
        | ⟨3, _⟩ => Complex.reCLM.toLinearMap.comp
            ((MvPolynomial.aeval (R := ℝ) ![a₀.1, a₀.2]).toLinearMap)
        | ⟨4, _⟩ => Complex.imCLM.toLinearMap.comp
            ((MvPolynomial.aeval (R := ℝ) ![a₀.1, a₀.2]).toLinearMap)
      obtain ⟨G', hG'_ne, hG'_deg, hG'_L⟩ :=
        exists_nonzero_real_poly_of_constraints (k := 2) (n := 5) (by decide) L
      have hGa0_eq : MvPolynomial.aeval (R := ℝ) ![a₀.1, a₀.2] G' =
          MvPolynomial.eval ![a₀.1, a₀.2] (G'.map (algebraMap ℝ ℂ)) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
      have hGa0 : MvPolynomial.eval ![a₀.1, a₀.2] (G'.map (algebraMap ℝ ℂ)) = 0 :=
        evalComplex_eq_zero_of_re_im
          (by simpa [L, hGa0_eq] using hG'_L ⟨3, by omega⟩)
          (by simpa [L, hGa0_eq] using hG'_L ⟨4, by omega⟩)
      have hGa0c : MvPolynomial.eval ![a₀c.1, a₀c.2] (G'.map (algebraMap ℝ ℂ)) = 0 :=
        evalComplex_conj_eq_zero hGa0
      have hF'c : MvPolynomial.eval ![a₀c.1, a₀c.2] F'_ℂ = 0 := evalComplex_conj_eq_zero ha0_0
      have hF'xc : MvPolynomial.eval ![a₀c.1, a₀c.2] (MvPolynomial.pderiv 0 F'_ℂ) = 0 := by
        have hpd : MvPolynomial.pderiv 0 F'_ℂ = (MvPolynomial.pderiv 0 F').map (algebraMap ℝ ℂ) := by
          simp [F'_ℂ, MvPolynomial.pderiv_map]
        rw [hpd]; exact evalComplex_conj_eq_zero (by rwa [← hpd])
      have hF'yc : MvPolynomial.eval ![a₀c.1, a₀c.2] (MvPolynomial.pderiv 1 F'_ℂ) = 0 := by
        have hpd : MvPolynomial.pderiv 1 F'_ℂ = (MvPolynomial.pderiv 1 F').map (algebraMap ℝ ℂ) := by
          simp [F'_ℂ, MvPolynomial.pderiv_map]
        rw [hpd]; exact evalComplex_conj_eq_zero (by rwa [← hpd])
      refine ⟨G', a₀, a₀c, hG'_ne, hG'_deg, ha0_ne_c, ?_, ⟨ha0_0, ha0_x, ha0_y, hGa0⟩,
        ⟨hF'c, hF'xc, hF'yc, hGa0c⟩⟩
      intro i; fin_cases i
      · simpa [L] using hG'_L ⟨0, by omega⟩
      · simpa [L] using hG'_L ⟨1, by omega⟩
      · simpa [L] using hG'_L ⟨2, by omega⟩
    · by_cases ha1_im : a₁.1.im ≠ 0 ∨ a₁.2.im ≠ 0
      · let a₁c : ℂ × ℂ := (star a₁.1, star a₁.2)
        have ha1_ne_c : a₁ ≠ a₁c := by
          intro hEq
          rcases ha1_im with h1 | h2
          · have := congr_arg (fun z : ℂ × ℂ ↦ z.1.im) hEq
            simp [a₁c] at this; exact h1 (by linarith)
          · have := congr_arg (fun z : ℂ × ℂ ↦ z.2.im) hEq
            simp [a₁c] at this; exact h2 (by linarith)
        let L : Fin 5 → MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := fun j ↦
          match j with
          | ⟨0, _⟩ => (MvPolynomial.aeval ![(Φ (γ 0 0)).1, (Φ (γ 0 0)).2]).toLinearMap
          | ⟨1, _⟩ => (MvPolynomial.aeval ![(Φ (γ 1 0)).1, (Φ (γ 1 0)).2]).toLinearMap
          | ⟨2, _⟩ => (MvPolynomial.aeval ![(Φ (γ 2 0)).1, (Φ (γ 2 0)).2]).toLinearMap
          | ⟨3, _⟩ => Complex.reCLM.toLinearMap.comp
              ((MvPolynomial.aeval (R := ℝ) ![a₁.1, a₁.2]).toLinearMap)
          | ⟨4, _⟩ => Complex.imCLM.toLinearMap.comp
              ((MvPolynomial.aeval (R := ℝ) ![a₁.1, a₁.2]).toLinearMap)
        obtain ⟨G', hG'_ne, hG'_deg, hG'_L⟩ :=
          exists_nonzero_real_poly_of_constraints (k := 2) (n := 5) (by decide) L
        have hGa1_eq : MvPolynomial.aeval (R := ℝ) ![a₁.1, a₁.2] G' =
            MvPolynomial.eval ![a₁.1, a₁.2] (G'.map (algebraMap ℝ ℂ)) := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
        have hGa1 : MvPolynomial.eval ![a₁.1, a₁.2] (G'.map (algebraMap ℝ ℂ)) = 0 :=
          evalComplex_eq_zero_of_re_im
            (by simpa [L, hGa1_eq] using hG'_L ⟨3, by omega⟩)
            (by simpa [L, hGa1_eq] using hG'_L ⟨4, by omega⟩)
        have hGa1c : MvPolynomial.eval ![a₁c.1, a₁c.2] (G'.map (algebraMap ℝ ℂ)) = 0 :=
          evalComplex_conj_eq_zero hGa1
        have hF'c : MvPolynomial.eval ![a₁c.1, a₁c.2] F'_ℂ = 0 := evalComplex_conj_eq_zero ha1_0
        have hF'xc : MvPolynomial.eval ![a₁c.1, a₁c.2] (MvPolynomial.pderiv 0 F'_ℂ) = 0 := by
          have hpd : MvPolynomial.pderiv 0 F'_ℂ = (MvPolynomial.pderiv 0 F').map (algebraMap ℝ ℂ) := by
            simp [F'_ℂ, MvPolynomial.pderiv_map]
          rw [hpd]; exact evalComplex_conj_eq_zero (by rwa [← hpd])
        have hF'yc : MvPolynomial.eval ![a₁c.1, a₁c.2] (MvPolynomial.pderiv 1 F'_ℂ) = 0 := by
          have hpd : MvPolynomial.pderiv 1 F'_ℂ = (MvPolynomial.pderiv 1 F').map (algebraMap ℝ ℂ) := by
            simp [F'_ℂ, MvPolynomial.pderiv_map]
          rw [hpd]; exact evalComplex_conj_eq_zero (by rwa [← hpd])
        refine ⟨G', a₁, a₁c, hG'_ne, hG'_deg, ha1_ne_c, ?_, ⟨ha1_0, ha1_x, ha1_y, hGa1⟩,
          ⟨hF'c, hF'xc, hF'yc, hGa1c⟩⟩
        intro i; fin_cases i
        · simpa [L] using hG'_L ⟨0, by omega⟩
        · simpa [L] using hG'_L ⟨1, by omega⟩
        · simpa [L] using hG'_L ⟨2, by omega⟩
      · push Not at ha0_im ha1_im
        let L : Fin 5 → MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := fun j ↦
          match j with
          | ⟨0, _⟩ => (MvPolynomial.aeval ![(Φ (γ 0 0)).1, (Φ (γ 0 0)).2]).toLinearMap
          | ⟨1, _⟩ => (MvPolynomial.aeval ![(Φ (γ 1 0)).1, (Φ (γ 1 0)).2]).toLinearMap
          | ⟨2, _⟩ => (MvPolynomial.aeval ![(Φ (γ 2 0)).1, (Φ (γ 2 0)).2]).toLinearMap
          | ⟨3, _⟩ => (MvPolynomial.aeval ![a₀.1.re, a₀.2.re]).toLinearMap
          | ⟨4, _⟩ => (MvPolynomial.aeval ![a₁.1.re, a₁.2.re]).toLinearMap
        obtain ⟨G', hG'_ne, hG'_deg, hG'_L⟩ :=
          exists_nonzero_real_poly_of_constraints (k := 2) (n := 5) (by decide) L
        have ha0_eq : a₀ = ((a₀.1.re : ℂ), (a₀.2.re : ℂ)) :=
          Prod.ext (Complex.ext rfl (by simp [ha0_im.1])) (Complex.ext rfl (by simp [ha0_im.2]))
        have ha1_eq : a₁ = ((a₁.1.re : ℂ), (a₁.2.re : ℂ)) :=
          Prod.ext (Complex.ext rfl (by simp [ha1_im.1])) (Complex.ext rfl (by simp [ha1_im.2]))
        have hGa0 : MvPolynomial.eval ![a₀.1, a₀.2] (G'.map (algebraMap ℝ ℂ)) = 0 := by
          have h0 : MvPolynomial.eval ![a₀.1.re, a₀.2.re] G' = 0 := by simpa [L] using hG'_L ⟨3, by omega⟩
          rw [ha0_eq]
          have h1 := MvPolynomial.eval_map (algebraMap ℝ ℂ) ![(a₀.1.re : ℂ), (a₀.2.re : ℂ)] G'
          simpa [MvPolynomial.eval₂_eq', h0] using (show ∀ P : MvPolynomial (Fin 2) ℝ,
            MvPolynomial.eval ![(a₀.1.re : ℂ), (a₀.2.re : ℂ)] (P.map (algebraMap ℝ ℂ)) =
              (MvPolynomial.eval ![a₀.1.re, a₀.2.re] P : ℂ) by
              intro P; induction P using MvPolynomial.induction_on with
              | C r => simp
              | add p q hp hq => simp [hp, hq]
              | mul_X p i hp => rw [map_mul, map_mul, hp]; fin_cases i <;> simp) G'
        have hGa1 : MvPolynomial.eval ![a₁.1, a₁.2] (G'.map (algebraMap ℝ ℂ)) = 0 := by
          have h0 : MvPolynomial.eval ![a₁.1.re, a₁.2.re] G' = 0 := by simpa [L] using hG'_L ⟨4, by omega⟩
          rw [ha1_eq]
          simpa [h0] using (show ∀ P : MvPolynomial (Fin 2) ℝ,
            MvPolynomial.eval ![(a₁.1.re : ℂ), (a₁.2.re : ℂ)] (P.map (algebraMap ℝ ℂ)) =
              (MvPolynomial.eval ![a₁.1.re, a₁.2.re] P : ℂ) by
              intro P; induction P using MvPolynomial.induction_on with
              | C r => simp
              | add p q hp hq => simp [hp, hq]
              | mul_X p i hp => rw [map_mul, map_mul, hp]; fin_cases i <;> simp) G'
        refine ⟨G', a₀, a₁, hG'_ne, hG'_deg, ha_ne, ?_, ⟨ha0_0, ha0_x, ha0_y, hGa0⟩,
          ⟨ha1_0, ha1_x, ha1_y, hGa1⟩⟩
        intro i; fin_cases i
        · simpa [L] using hG'_L ⟨0, by omega⟩
        · simpa [L] using hG'_L ⟨1, by omega⟩
        · simpa [L] using hG'_L ⟨2, by omega⟩
  obtain ⟨G', b₀, b₁, hG'_ne, hG'_deg, hb_ne, hG'_base, hb₀, hb₁⟩ := hex_conic
  obtain ⟨S_orb, T_orb, hTS_orb, hS_rng, hS_ev, hT_J, hcard_orb⟩ :=
    orbit_weighted_zeros_in_chart X hF_irr hF_deg hF_inv T γ hper hon hdisj α β hD_pos
      G' hG'_ne hG'_deg hG'_base
  let emb : ℝ × ℝ → ℂ × ℂ := fun p ↦ ((p.1 : ℂ), (p.2 : ℂ))
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Prod.ext (Complex.ofReal_injective (congr_arg Prod.fst h))
      (Complex.ofReal_injective (congr_arg Prod.snd h))
  have hnot_on_orb : ∀ (b : ℂ × ℂ),
      MvPolynomial.eval ![b.1, b.2] (MvPolynomial.pderiv 0 F'_ℂ) = 0 →
      MvPolynomial.eval ![b.1, b.2] (MvPolynomial.pderiv 1 F'_ℂ) = 0 →
      b ∉ S_orb.image emb := by
    intro b hbx hby hmem
    rcases Finset.mem_image.mp hmem with ⟨q, hq, rfl⟩
    obtain ⟨i, t, rfl⟩ := hS_rng q hq
    have hD_ne : 1 + α * (γ i t).1 + β * (γ i t).2 ≠ 0 := (hD_pos i t).ne'
    have hF'x_r : MvPolynomial.eval ![(Φ (γ i t)).1, (Φ (γ i t)).2] (MvPolynomial.pderiv 0 F') = 0 := by
      have h1 : MvPolynomial.eval ![((Φ (γ i t)).1 : ℂ), ((Φ (γ i t)).2 : ℂ)]
          (MvPolynomial.pderiv 0 F'_ℂ) =
          (MvPolynomial.eval ![(Φ (γ i t)).1, (Φ (γ i t)).2] (MvPolynomial.pderiv 0 F') : ℂ) := by
        rw [show MvPolynomial.pderiv 0 F'_ℂ = (MvPolynomial.pderiv 0 F').map (algebraMap ℝ ℂ) by
          simp [F'_ℂ, MvPolynomial.pderiv_map]]
        suffices ∀ P : MvPolynomial (Fin 2) ℝ,
            MvPolynomial.eval ![((Φ (γ i t)).1 : ℂ), ((Φ (γ i t)).2 : ℂ)] (P.map (algebraMap ℝ ℂ)) =
              (MvPolynomial.eval ![(Φ (γ i t)).1, (Φ (γ i t)).2] P : ℂ) from this _
        intro P; induction P using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p j hp => rw [map_mul, map_mul, hp]; fin_cases j <;> simp
      exact Complex.ofReal_injective (by rw [← h1]; exact hbx)
    have hF'y_r : MvPolynomial.eval ![(Φ (γ i t)).1, (Φ (γ i t)).2] (MvPolynomial.pderiv 1 F') = 0 := by
      have h1 : MvPolynomial.eval ![((Φ (γ i t)).1 : ℂ), ((Φ (γ i t)).2 : ℂ)]
          (MvPolynomial.pderiv 1 F'_ℂ) =
          (MvPolynomial.eval ![(Φ (γ i t)).1, (Φ (γ i t)).2] (MvPolynomial.pderiv 1 F') : ℂ) := by
        rw [show MvPolynomial.pderiv 1 F'_ℂ = (MvPolynomial.pderiv 1 F').map (algebraMap ℝ ℂ) by
          simp [F'_ℂ, MvPolynomial.pderiv_map]]
        suffices ∀ P : MvPolynomial (Fin 2) ℝ,
            MvPolynomial.eval ![((Φ (γ i t)).1 : ℂ), ((Φ (γ i t)).2 : ℂ)] (P.map (algebraMap ℝ ℂ)) =
              (MvPolynomial.eval ![(Φ (γ i t)).1, (Φ (γ i t)).2] P : ℂ) from this _
        intro P; induction P using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p j hp => rw [map_mul, map_mul, hp]; fin_cases j <;> simp
      exact Complex.ofReal_injective (by rw [← h1]; exact hby)
    have hFx0 : MvPolynomial.eval ![(γ i t).1, (γ i t).2] (MvPolynomial.pderiv 0 F) = 0 := by
      set H : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - MvPolynomial.C (γ i t).2
      have hH_deg : H.totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      have hH0 : MvPolynomial.eval ![(γ i t).1, (γ i t).2] H = 0 := by simp [H]
      have hiff := jacobian_chartTransformReal_iff 4 1 α β (le_of_eq hF_deg) hH_deg
        (γ i t).1 (γ i t).2 hD_ne (hon i t) hH0
      have hR : MvPolynomial.eval ![(Φ (γ i t)).1, (Φ (γ i t)).2]
          (MvPolynomial.pderiv 0 F' * MvPolynomial.pderiv 1 (chartTransformReal 1 α β H) -
           MvPolynomial.pderiv 1 F' * MvPolynomial.pderiv 0 (chartTransformReal 1 α β H)) = 0 := by
        simp [map_sub, map_mul, hF'x_r, hF'y_r]
      have hL := hiff.mpr hR
      have hH0' : MvPolynomial.pderiv 0 H = 0 := by
        simp [H, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      have hH1' : MvPolynomial.pderiv 1 H = 1 := by simp [H]
      simpa [hH0', hH1'] using hL
    have hFy0 : MvPolynomial.eval ![(γ i t).1, (γ i t).2] (MvPolynomial.pderiv 1 F) = 0 := by
      set H : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.C (γ i t).1
      have hH_deg : H.totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      have hH0 : MvPolynomial.eval ![(γ i t).1, (γ i t).2] H = 0 := by simp [H]
      have hiff := jacobian_chartTransformReal_iff 4 1 α β (le_of_eq hF_deg) hH_deg
        (γ i t).1 (γ i t).2 hD_ne (hon i t) hH0
      have hR : MvPolynomial.eval ![(Φ (γ i t)).1, (Φ (γ i t)).2]
          (MvPolynomial.pderiv 0 F' * MvPolynomial.pderiv 1 (chartTransformReal 1 α β H) -
           MvPolynomial.pderiv 1 F' * MvPolynomial.pderiv 0 (chartTransformReal 1 α β H)) = 0 := by
        simp [map_sub, map_mul, hF'x_r, hF'y_r]
      have hL := hiff.mpr hR
      have hH0' : MvPolynomial.pderiv 0 H = 1 := by simp [H]
      have hH1' : MvPolynomial.pderiv 1 H = 0 := by
        simp [H, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      simpa [hH0', hH1'] using hL
    exact (periodicOrbit_avoids_singular_point X (hper i) hF_irr (by omega) (hon i) hF_inv t).elim
      (· hFx0) (· hFy0)
  have hb0_not : b₀ ∉ S_orb.image emb := hnot_on_orb b₀ hb₀.2.1 hb₀.2.2.1
  have hb1_not : b₁ ∉ S_orb.image emb := hnot_on_orb b₁ hb₁.2.1 hb₁.2.2.1
  set S_all : Finset (ℂ × ℂ) := insert b₀ (insert b₁ (S_orb.image emb))
  set T_all : Finset (ℂ × ℂ) := insert b₀ (insert b₁ (T_orb.image emb))
  have hG'C_ne : G'.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦
    hG'_ne (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by rw [h0, map_zero]))
  have hG'C_deg : (G'.map (algebraMap ℝ ℂ)).totalDegree ≤ 2 := by
    rw [totalDegree_map_complex]; exact hG'_deg
  have hG'C_deg1 : 1 ≤ (G'.map (algebraMap ℝ ℂ)).totalDegree := by
    by_contra h0
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show (G'.map (algebraMap ℝ ℂ)).totalDegree = 0 by omega)
    have h0' := hb₀.2.2.2
    rw [hc, MvPolynomial.eval_C] at h0'
    exact hG'C_ne (by rw [hc, h0', map_zero])
  have hndvd : ¬ (F'_ℂ ∣ G'.map (algebraMap ℝ ℂ)) := by
    rintro ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hG'C_ne (by rw [hQ, h0, mul_zero])
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hF'_irr.ne_zero hQ_ne
    rw [← hQ, hF'_deg] at hdeg; omega
  have hbez := bezout_weighted_count_le hF'_irr hG'C_ne hndvd (by omega) hG'C_deg1
    S_all T_all
    (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image hTS_orb)))
    (fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨hb₀.1, hb₀.2.2.2⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨hb₁.1, hb₁.2.2.2⟩
        · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          have hev := hS_ev q hq
          have hl : ∀ P : MvPolynomial (Fin 2) ℝ, MvPolynomial.eval ![q.1, q.2] P = 0 →
              MvPolynomial.eval ![(q.1 : ℂ), (q.2 : ℂ)] (P.map (algebraMap ℝ ℂ)) = 0 := by
            have h1 : ∀ P : MvPolynomial (Fin 2) ℝ,
                MvPolynomial.eval ![(q.1 : ℂ), (q.2 : ℂ)] (P.map (algebraMap ℝ ℂ)) =
                  (MvPolynomial.eval ![q.1, q.2] P : ℂ) := by
              intro P
              induction P using MvPolynomial.induction_on with
              | C r => simp
              | add a b ha hb => simp [ha, hb]
              | mul_X a j ha => rw [map_mul, map_mul, ha]; fin_cases j <;> simp
            intro P hP
            rw [h1 P, hP, Complex.ofReal_zero]
          exact ⟨hl F' hev.1, hl G' hev.2⟩)
    (fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [map_sub, map_mul]
        rw [show (chartTransformReal 4 α β F).map (algebraMap ℝ ℂ) = F'_ℂ from rfl,
          hb₀.2.1, hb₀.2.2.1]
        ring
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · simp only [map_sub, map_mul]
          rw [show (chartTransformReal 4 α β F).map (algebraMap ℝ ℂ) = F'_ℂ from rfl,
            hb₁.2.1, hb₁.2.2.1]
          ring
        · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          have hJ := hT_J q hq
          set J := MvPolynomial.pderiv 0 F' * MvPolynomial.pderiv 1 G' -
            MvPolynomial.pderiv 1 F' * MvPolynomial.pderiv 0 G'
          have hJ_map : MvPolynomial.pderiv 0 F'_ℂ * MvPolynomial.pderiv 1 (G'.map (algebraMap ℝ ℂ)) -
              MvPolynomial.pderiv 1 F'_ℂ * MvPolynomial.pderiv 0 (G'.map (algebraMap ℝ ℂ)) =
              J.map (algebraMap ℝ ℂ) := by
            simp [J, F'_ℂ, map_sub, map_mul, MvPolynomial.pderiv_map]
          rw [hJ_map]
          have h1 : MvPolynomial.eval ![(q.1 : ℂ), (q.2 : ℂ)] (J.map (algebraMap ℝ ℂ)) =
              (MvPolynomial.eval ![q.1, q.2] J : ℂ) := by
            suffices ∀ P : MvPolynomial (Fin 2) ℝ,
                MvPolynomial.eval ![(q.1 : ℂ), (q.2 : ℂ)] (P.map (algebraMap ℝ ℂ)) =
                  (MvPolynomial.eval ![q.1, q.2] P : ℂ) from this J
            intro P; induction P using MvPolynomial.induction_on with
            | C r => simp
            | add a b ha hb => simp [ha, hb]
            | mul_X a j ha => rw [map_mul, map_mul, ha]; fin_cases j <;> simp
          rw [h1, hJ, Complex.ofReal_zero])
  have hSc : S_all.card = S_orb.card + 2 := by
    dsimp only [S_all]
    rw [Finset.card_insert_of_notMem (by simp [hb_ne, hb0_not]),
      Finset.card_insert_of_notMem hb1_not, Finset.card_image_of_injective _ hemb_inj]
  have hTc : T_all.card = T_orb.card + 2 := by
    have hb0T : b₀ ∉ T_orb.image emb := fun h ↦ hb0_not (Finset.image_subset_image hTS_orb h)
    have hb1T : b₁ ∉ T_orb.image emb := fun h ↦ hb1_not (Finset.image_subset_image hTS_orb h)
    dsimp only [T_all]
    rw [Finset.card_insert_of_notMem (by simp [hb_ne, hb0T]),
      Finset.card_insert_of_notMem hb1T, Finset.card_image_of_injective _ hemb_inj]
  rw [hSc, hTc, hF'_deg] at hbez
  have hprod : 4 * (G'.map (algebraMap ℝ ℂ)).totalDegree ≤ 8 := by omega
  omega

end LogarithmicRigidity
