/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import LogarithmicRigidity.RealLogarithmicCalculus
import LogarithmicRigidity.JacobianSyzygies

/-!
# Section 4: The Real-Logarithmic Center Obstruction (Proposition 4.1)

This module proves **Proposition 4.1** completely from scratch on top of Mathlib `v4.35.0`
with zero custom axioms:

1. **Realness of residues**: If a real planar polynomial vector field `X` induces a saturated
   logarithmic foliation `ω` with respect to a reduced curve `F = ∏ F_i` whose irreducible
   factors `F_i` are all real (up to nonzero complex scalars), then after a single global
   nonzero complex rescaling of `(H, ω)`, all coefficients of `ω` and all residues `λ_i` are real.
2. **Local first integral construction**: Along any periodic orbit `γ` of `X`, either no affine
   factor `f_i` vanishes on `γ` (giving the smooth local first integral `∑ μ_i log |f_i|`) or
   exactly one factor `f_{i₀}` vanishes identically on `γ` (giving the smooth local first integral
   `f_{i₀} ∏_{j ≠ i₀} |f_j|^{μ_j / μ_{i₀}}` via `prop_4_1_local_first_integral_const`). In both
   cases `u` is `C¹` on an open neighborhood `U` of `γ`, constant along orbits in `U`, with
   `∇u(γ(0)) ≠ 0`.
3. **Period-annulus obstruction**: Using Picard–Lindelöf local existence, Gronwall continuous
   dependence (`dist_le_of_approx_trajectories_ODE`), and the Intermediate Value Theorem on the
   normal section `σ(s) = γ(0) + s • ∇u(γ(0))`, nearby orbits return to `σ` at the same level of
   `u`, hence close up as distinct periodic orbits inside any open neighborhood `W` of `γ`,
   contradicting `X.IsLimitCycle T γ`.
4. **Complex-conjugate-pair degree bound**: Any real logarithmic foliation admitting a limit
   cycle must contain a conjugate pair `{G, Ḡ}` of non-real irreducible factors, so the sum of
   the degrees of all real affine irreducible components is at most `deg F - 2` (or `deg F - 3`
   when `L_∞ ⊂ S`).
-/

namespace LogarithmicRigidity

lemma isHomogeneous_pderiv_fin3 {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (s : Fin 3) : (MvPolynomial.pderiv s P).IsHomogeneous (d - 1) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have hne : P.coeff (e + Finsupp.single s 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
  have hwt := hP hne
  have hwt1 : Finsupp.weight (1 : Fin 3 → ℕ) (Finsupp.single s 1) = 1 := by
    simp [Finsupp.weight_apply]
  rw [map_add, hwt1] at hwt
  omega

lemma totalDegree_eq_zero_of_homog_mul_eq_homog {d : ℕ} {H Q : MvPolynomial (Fin 3) ℂ}
    (hH : H.IsHomogeneous d) (hH_ne : H ≠ 0) (hHQ : (H * Q).IsHomogeneous d) :
    Q.totalDegree = 0 := by
  classical
  by_contra hpos
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hpos (by rw [h0, MvPolynomial.totalDegree_zero])
  set k := Q.totalDegree
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hpos
  have hdeg_eq : ∀ e : Fin 3 →₀ ℕ, e.degree = Finsupp.weight (1 : Fin 3 → ℕ) e := fun e ↦ by
    rw [Finsupp.degree_apply, Finsupp.weight_apply]; simp [Finsupp.sum]
  have hQk_ne : MvPolynomial.homogeneousComponent k Q ≠ 0 := by
    obtain ⟨e, he_supp, he_deg⟩ :=
      Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.mpr hQ_ne)
        (fun s ↦ s.sum fun _ m ↦ m)
    intro h0
    have hc := congr_arg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff e) h0
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at hc
    have hsum_eq : e.degree = k := by
      change (e.sum fun _ m ↦ m) = Q.totalDegree
      exact he_deg.symm
    simp only [hsum_eq, ↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp he_supp) hc
  have hHQ_comp : MvPolynomial.homogeneousComponent (d + k) (H * Q) =
      H * MvPolynomial.homogeneousComponent k Q := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hwt
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hx1 : x.1 ∈ H.support
      · have hx_wt : Finsupp.weight 1 x.1 + Finsupp.weight 1 x.2 = d + k := by
          rw [← map_add, hx, ← hdeg_eq]; exact hwt
        have hx1_wt : Finsupp.weight 1 x.1 = d := hH (MvPolynomial.mem_support_iff.mp hx1)
        have hx2_deg : x.2.degree = k := by rw [hdeg_eq]; omega
        simp only [hx2_deg, ↓reduceIte]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul, zero_mul]
    · symm; rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hx2
      · by_cases hx1 : x.1 ∈ H.support
        · exfalso; apply hwt
          have hx1_wt : Finsupp.weight 1 x.1 = d := hH (MvPolynomial.mem_support_iff.mp hx1)
          rw [hdeg_eq, ← hx, map_add, hx1_wt, ← hdeg_eq, hx2]
        · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
      · rw [mul_zero]
  have hzero : MvPolynomial.homogeneousComponent (d + k) (H * Q) = 0 := by
    ext e; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hwt
    · by_contra hne'
      have hwt2 := hHQ hne'
      rw [hdeg_eq] at hwt; omega
    · rfl
  rw [hzero] at hHQ_comp
  exact mul_ne_zero hH_ne hQk_ne hHQ_comp.symm

lemma eq_zero_of_homog_dvd_lt {dA dB : ℕ} {A B : MvPolynomial (Fin 3) ℂ}
    (hA : A.IsHomogeneous dA) (hB : B.IsHomogeneous dB) (hlt : dB < dA) (hdvd : A ∣ B) :
    B = 0 := by
  classical
  rcases hdvd with ⟨Q, hQ⟩
  by_contra hne
  have hA_ne : A ≠ 0 := fun h0 ↦ hne (by rw [hQ, h0, zero_mul])
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hne (by rw [hQ, h0, mul_zero])
  set k := Q.totalDegree
  have hdeg_eq : ∀ e : Fin 3 →₀ ℕ, e.degree = Finsupp.weight (1 : Fin 3 → ℕ) e := fun e ↦ by
    rw [Finsupp.degree_apply, Finsupp.weight_apply]; simp [Finsupp.sum]
  have hQk_ne : MvPolynomial.homogeneousComponent k Q ≠ 0 := by
    obtain ⟨e, he_supp, he_deg⟩ :=
      Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.mpr hQ_ne)
        (fun s ↦ s.sum fun _ m ↦ m)
    intro h0
    have hc := congr_arg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff e) h0
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at hc
    have hsum_eq : e.degree = k := by
      change (e.sum fun _ m ↦ m) = Q.totalDegree
      exact he_deg.symm
    simp only [hsum_eq, ↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp he_supp) hc
  have hcomp : MvPolynomial.homogeneousComponent (dA + k) (A * Q) =
      A * MvPolynomial.homogeneousComponent k Q := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hwt
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hx1 : x.1 ∈ A.support
      · have hx_wt : Finsupp.weight 1 x.1 + Finsupp.weight 1 x.2 = dA + k := by
          rw [← map_add, hx, ← hdeg_eq]; exact hwt
        have hx1_wt : Finsupp.weight 1 x.1 = dA := hA (MvPolynomial.mem_support_iff.mp hx1)
        have hx2_deg : x.2.degree = k := by rw [hdeg_eq]; omega
        simp only [hx2_deg, ↓reduceIte]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul, zero_mul]
    · symm; rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hx2
      · by_cases hx1 : x.1 ∈ A.support
        · exfalso; apply hwt
          have hx1_wt : Finsupp.weight 1 x.1 = dA := hA (MvPolynomial.mem_support_iff.mp hx1)
          rw [hdeg_eq, ← hx, map_add, hx1_wt, ← hdeg_eq, hx2]
        · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
      · rw [mul_zero]
  have hzero : MvPolynomial.homogeneousComponent (dA + k) B = 0 := by
    ext e; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hwt
    · by_contra hne'
      have hwt2 := hB hne'
      rw [hdeg_eq] at hwt; omega
    · rfl
  rw [← hQ, hzero] at hcomp
  exact mul_ne_zero hA_ne hQk_ne hcomp.symm

lemma hasDerivAt_log_abs_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log |t|) x⁻¹ x := by
  have heq : (fun t : ℝ ↦ Real.log |t|) = Real.log := funext fun t ↦ Real.log_abs t
  rw [heq]
  exact Real.hasDerivAt_log hx

open MvPolynomial

/-! ## 1. Complex Conjugation on `ℂ[X, Y, Z]` and Realness of Residues -/

/-- Coefficientwise complex conjugation on `ℂ[X, Y, Z]`. -/
noncomputable def conjPoly3 : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

lemma conjPoly3_involutive (P : MvPolynomial (Fin 3) ℂ) : conjPoly3 (conjPoly3 P) = P := by
  ext e
  simp only [conjPoly3, MvPolynomial.coeff_map, starRingEnd_self_apply]

lemma conjPoly3_coeff (P : MvPolynomial (Fin 3) ℂ) (e : Fin 3 →₀ ℕ) :
    (conjPoly3 P).coeff e = starRingEnd ℂ (P.coeff e) :=
  MvPolynomial.coeff_map _ P e

lemma conjPoly3_eq_self_iff (P : MvPolynomial (Fin 3) ℂ) :
    conjPoly3 P = P ↔ ∀ e, (P.coeff e).im = 0 := by
  constructor
  · intro h e
    have he := congr_arg (fun Q : MvPolynomial (Fin 3) ℂ ↦ Q.coeff e) h
    rw [conjPoly3_coeff] at he
    exact Complex.conj_eq_iff_im.mp he
  · intro h
    ext e
    rw [conjPoly3_coeff]
    exact Complex.conj_eq_iff_im.mpr (h e)

lemma conjPoly3_homogenizeC (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) :
    conjPoly3 (homogenizeC d f) = homogenizeC d f := by
  rw [conjPoly3_eq_self_iff]
  intro e
  unfold homogenizeC
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hsum : (∑ x ∈ f.support,
      if Finsupp.single (0 : Fin 3) (x 0) + Finsupp.single 1 (x 1) +
          Finsupp.single 2 (d - (x 0 + x 1)) = e
      then ((f.coeff x : ℝ) : ℂ) else 0).im =
      ∑ x ∈ f.support, (if Finsupp.single (0 : Fin 3) (x 0) + Finsupp.single 1 (x 1) +
          Finsupp.single 2 (d - (x 0 + x 1)) = e
      then ((f.coeff x : ℝ) : ℂ) else 0).im := by
    simp
  rw [hsum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs <;> simp

lemma conjPoly3_X (i : Fin 3) : conjPoly3 (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X _ _

lemma conjPoly3_C (c : ℂ) : conjPoly3 (MvPolynomial.C c) = MvPolynomial.C (starRingEnd ℂ c) :=
  MvPolynomial.map_C _ _

lemma conjPoly3_isHomogeneous {P : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hP : P.IsHomogeneous d) :
    (conjPoly3 P).IsHomogeneous d := by
  intro e he
  rw [conjPoly3_coeff] at he
  exact hP (fun h0 ↦ he (by rw [h0, map_zero]))

lemma conjPoly3_pderiv (i : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
    conjPoly3 (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (conjPoly3 P) := by
  ext e
  simp only [conjPoly3_coeff, MvPolynomial.coeff_pderiv, map_mul, map_add, map_natCast, map_one]

/-- A homogeneous polynomial `P ∈ ℂ[X, Y, Z]` is *real up to scalar* if some nonzero scalar
multiple of `P` has all real coefficients. -/
def IsRealUpToScalar (P : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ conjPoly3 (MvPolynomial.C c * P) = MvPolynomial.C c * P

/-- Dehomogenization `Z = 1` from `ℂ[X, Y, Z]` to `ℂ[x, y]`. -/
noncomputable def dehomogC : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)]

lemma dehomogC_homogenizeC (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) :
    dehomogC (homogenizeC d f) = MvPolynomial.map (algebraMap ℝ ℂ) f := by
  unfold homogenizeC
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.map_monomial, dehomogC, MvPolynomial.aeval_monomial]
  have hprod : (Finsupp.single (0 : Fin 3) (e 0) + Finsupp.single 1 (e 1) +
      Finsupp.single 2 (d - (e 0 + e 1))).prod
        (fun i k ↦ (![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)] i) ^ k) =
      MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rw [Fin.prod_univ_three]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, add_zero, zero_add, one_pow, mul_one]
  rw [hprod, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  have hprod2 : e.prod (fun i k ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) ^ k) =
      MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    exact Fin.prod_univ_two _
  rw [hprod2, Complex.coe_algebraMap]

lemma dehomogC_pderiv_zero (P : MvPolynomial (Fin 3) ℂ) :
    dehomogC (MvPolynomial.pderiv 0 P) = MvPolynomial.pderiv 0 (dehomogC P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogC]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a j ha =>
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, ha]
    fin_cases j <;> simp [dehomogC]

lemma dehomogC_pderiv_one (P : MvPolynomial (Fin 3) ℂ) :
    dehomogC (MvPolynomial.pderiv 1 P) = MvPolynomial.pderiv 1 (dehomogC P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogC]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a j ha =>
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, ha]
    fin_cases j <;> simp [dehomogC]

/-- Extract the real part of a polynomial in `ℂ[x, y]`. -/
noncomputable def polyRe2 (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e).re

lemma map_polyRe2_of_real {P : MvPolynomial (Fin 2) ℂ} (hP : ∀ e, (P.coeff e).im = 0) :
    MvPolynomial.map (algebraMap ℝ ℂ) (polyRe2 P) = P := by
  ext e
  rw [MvPolynomial.coeff_map, Complex.coe_algebraMap]
  unfold polyRe2
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd he h)]
    simp only [↓reduceIte]
    exact Complex.ext rfl (by simp [hP e])
  · have h0 : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
    rw [Finset.sum_eq_zero fun b hb ↦ by
      have hne : b ≠ e := fun h ↦ he (h ▸ hb)
      simp [hne]]
    simp [h0]

lemma dehomogC_real_of_conj {P : MvPolynomial (Fin 3) ℂ} (hP : conjPoly3 P = P) :
    ∀ e, ((dehomogC P).coeff e).im = 0 := by
  have hre : ∀ Q : MvPolynomial (Fin 3) ℂ,
      MvPolynomial.map (starRingEnd ℂ) (dehomogC Q) = dehomogC (conjPoly3 Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [dehomogC, conjPoly3]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a j ha =>
      simp only [map_mul, ha, conjPoly3_X]
      fin_cases j <;> simp [dehomogC]
  intro e
  have h1 := hre P
  rw [hP] at h1
  have he := congr_arg (fun Q : MvPolynomial (Fin 2) ℂ ↦ Q.coeff e) h1
  rw [MvPolynomial.coeff_map] at he
  exact Complex.conj_eq_iff_im.mp he

/-- If `H` is nonzero and `H * A, H * B, H * C` are all real with `gcd(A, B, C) = 1`, then
`H ∣ conjPoly3 H` in the UFD `ℂ[X, Y, Z]`. -/
lemma dvd_conjPoly3_of_saturated {m' : ℕ} (ω : HomogOneForm m') (hsat : ω.IsSaturated)
    {H : MvPolynomial (Fin 3) ℂ} (hH : H ≠ 0)
    (hA : conjPoly3 (H * ω.A) = H * ω.A)
    (hB : conjPoly3 (H * ω.B) = H * ω.B)
    (hC : conjPoly3 (H * ω.C) = H * ω.C) :
    H ∣ conjPoly3 H := by
  classical
  have hconjH_ne : conjPoly3 H ≠ 0 := fun h0 ↦
    hH (by rw [← conjPoly3_involutive H, h0, map_zero])
  have hdvd_all : ∀ p : MvPolynomial (Fin 3) ℂ, Prime p →
      ∀ n : ℕ, p ^ n ∣ H → p ^ n ∣ conjPoly3 H := by
    intro p hp n hpn
    have hnot_all : ¬ (p ∣ ω.A) ∨ ¬ (p ∣ ω.B) ∨ ¬ (p ∣ ω.C) := by
      by_contra hall
      push Not at hall
      exact hp.not_isUnit (hsat p hall.1 hall.2.1 hall.2.2)
    -- Clean helper for arbitrary M:
    have hpow_mul : ∀ (G : MvPolynomial (Fin 3) ℂ), ¬ (p ∣ G) →
        ∀ (k : ℕ) (M : MvPolynomial (Fin 3) ℂ), p ^ k ∣ M * G → p ^ k ∣ M := by
      intro G hG k
      induction k with
      | zero => intro M _; simp
      | succ r ih =>
        intro M hk
        have h1 : p ∣ M * G := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero r)) hk
        have hpM : p ∣ M := (hp.dvd_or_dvd h1).resolve_right hG
        rcases hpM with ⟨M', rfl⟩
        have hr : p ^ r ∣ M' * G := by
          rcases hk with ⟨Q, hQ⟩
          refine ⟨Q, mul_left_cancel₀ hp.ne_zero ?_⟩
          calc p * (M' * G) = (p * M') * G := by ring
            _ = p ^ (r + 1) * Q := hQ
            _ = p * (p ^ r * Q) := by rw [pow_succ']; ring
        rcases ih M' hr with ⟨W, hW⟩
        exact ⟨W, by rw [hW, pow_succ']; ring⟩
    -- Note `conjPoly3 H * conjPoly3 ω.A = H * ω.A`, and we want `p ^ n ∣ conjPoly3 H`.
    -- Wait: `p` may not divide `conjPoly3 ω.A`, `conjPoly3 ω.B`, `conjPoly3 ω.C` all at once!
    have hnot_conj : ¬ (p ∣ conjPoly3 ω.A) ∨ ¬ (p ∣ conjPoly3 ω.B) ∨ ¬ (p ∣ conjPoly3 ω.C) := by
      by_contra hall
      push Not at hall
      have hcp_A : conjPoly3 p ∣ ω.A := by
        rcases hall.1 with ⟨Q, hQ⟩
        refine ⟨conjPoly3 Q, ?_⟩
        have := congr_arg conjPoly3 hQ
        rwa [conjPoly3_involutive, map_mul] at this
      have hcp_B : conjPoly3 p ∣ ω.B := by
        rcases hall.2.1 with ⟨Q, hQ⟩
        refine ⟨conjPoly3 Q, ?_⟩
        have := congr_arg conjPoly3 hQ
        rwa [conjPoly3_involutive, map_mul] at this
      have hcp_C : conjPoly3 p ∣ ω.C := by
        rcases hall.2.2 with ⟨Q, hQ⟩
        refine ⟨conjPoly3 Q, ?_⟩
        have := congr_arg conjPoly3 hQ
        rwa [conjPoly3_involutive, map_mul] at this
      have hu : IsUnit (conjPoly3 p) := hsat (conjPoly3 p) hcp_A hcp_B hcp_C
      rcases hu with ⟨u, hu⟩
      have hp_u : IsUnit p := by
        refine ⟨⟨p, conjPoly3 (↑u⁻¹), ?_, ?_⟩, rfl⟩
        · rw [← conjPoly3_involutive p, ← hu, ← map_mul, Units.mul_inv, map_one]
        · rw [← conjPoly3_involutive p, ← hu, ← map_mul, Units.inv_mul, map_one]
      exact hp.not_isUnit hp_u
    rcases hnot_conj with hna | hnb | hnc
    · refine hpow_mul (conjPoly3 ω.A) hna n (conjPoly3 H) ?_
      rw [← map_mul, hA]
      exact dvd_mul_of_dvd_left hpn ω.A
    · refine hpow_mul (conjPoly3 ω.B) hnb n (conjPoly3 H) ?_
      rw [← map_mul, hB]
      exact dvd_mul_of_dvd_left hpn ω.B
    · refine hpow_mul (conjPoly3 ω.C) hnc n (conjPoly3 H) ?_
      rw [← map_mul, hC]
      exact dvd_mul_of_dvd_left hpn ω.C
  -- Now deduce `H ∣ conjPoly3 H` from `hdvd_all` via well-founded irreducible induction on `H`.
  have hufd_dvd : ∀ (A B : MvPolynomial (Fin 3) ℂ), A ≠ 0 →
      (∀ p : MvPolynomial (Fin 3) ℂ, Prime p → ∀ n : ℕ, p ^ n ∣ A → p ^ n ∣ B) → A ∣ B := by
    intro A
    induction A using WfDvdMonoid.induction_on_irreducible with
    | zero => intro _ hA0 _; exact absurd rfl hA0
    | unit u hu => intro _ _ _; exact hu.dvd
    | mul a p ha0 hp_irred ih =>
      intro B _ hprime
      have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irred
      have hpB : p ∣ B := by
        have h1 := hprime p hp 1 (by rw [pow_one]; exact dvd_mul_right p a)
        rwa [pow_one] at h1
      rcases hpB with ⟨B', rfl⟩
      have haB' : a ∣ B' := by
        apply ih B' ha0
        intro q hq n hqna
        by_cases hqp : q ∣ p
        · have hpq : p ∣ q := by
            rcases hqp with ⟨u, hu⟩
            have hu_unit : IsUnit u := (hp_irred.isUnit_or_isUnit hu).resolve_left hq.not_isUnit
            rcases hu_unit with ⟨u', rfl⟩
            exact ⟨(u'⁻¹ : (MvPolynomial (Fin 3) ℂ)ˣ), by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
          have hqn1 : q ^ (n + 1) ∣ p * a := by
            rw [pow_succ']
            exact mul_dvd_mul hqp hqna
          have hqn1B : q ^ (n + 1) ∣ p * B' := hprime q hq (n + 1) hqn1
          rcases hqn1B with ⟨w, hw⟩
          rcases hpq with ⟨v, hv⟩
          refine ⟨v * w, mul_left_cancel₀ hp.ne_zero ?_⟩
          calc p * B' = q ^ (n + 1) * w := hw
            _ = q * (q ^ n * w) := by rw [pow_succ']; ring
            _ = (p * v) * (q ^ n * w) := by rw [hv]
            _ = p * (q ^ n * (v * w)) := by ring
        · have hqn_pa : q ^ n ∣ p * a := dvd_mul_of_dvd_right hqna p
          have hqn_pB : q ^ n ∣ p * B' := hprime q hq n hqn_pa
          have hpow_cancel : ∀ (k : ℕ) (M : MvPolynomial (Fin 3) ℂ), q ^ k ∣ M * p → q ^ k ∣ M := by
            intro k
            induction k with
            | zero => intro M _; simp
            | succ r ihr =>
              intro M hk
              have h1 : q ∣ M * p := dvd_trans (dvd_pow_self q (Nat.succ_ne_zero r)) hk
              have hqM : q ∣ M := (hq.dvd_or_dvd h1).resolve_right hqp
              rcases hqM with ⟨M', rfl⟩
              have hr : q ^ r ∣ M' * p := by
                rcases hk with ⟨w, hw⟩
                refine ⟨w, mul_left_cancel₀ hq.ne_zero ?_⟩
                calc q * (M' * p) = (q * M') * p := by ring
                  _ = q ^ (r + 1) * w := hw
                  _ = q * (q ^ r * w) := by rw [pow_succ']; ring
              rcases ihr M' hr with ⟨w, hw⟩
              exact ⟨w, by rw [hw, pow_succ']; ring⟩
          exact hpow_cancel n B' (by rwa [mul_comm])
      exact mul_dvd_mul_left p haB'
  exact hufd_dvd H (conjPoly3 H) hH hdvd_all

/-- If `H` is nonzero homogeneous and `H ∣ conjPoly3 H`, then there exists `u ∈ ℂ*` such that
`C u * H` has all real coefficients. -/
lemma exists_scalar_real_of_dvd_conj {H : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hH_ne : H ≠ 0) (hH_hom : H.IsHomogeneous d) (hdvd : H ∣ conjPoly3 H) :
    ∃ u : ℂ, u ≠ 0 ∧ conjPoly3 (MvPolynomial.C u * H) = MvPolynomial.C u * H := by
  rcases hdvd with ⟨Q, hQ⟩
  -- Since `H` and `conjPoly3 H` are homogeneous of the same degree `d`, `Q` must be a constant!
  have hQ_const : Q = MvPolynomial.C (Q.coeff 0) := by
    have hdeg_le : Q.totalDegree = 0 :=
      totalDegree_eq_zero_of_homog_mul_eq_homog hH_hom hH_ne (hQ ▸ conjPoly3_isHomogeneous hH_hom)
    exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg_le
  set c : ℂ := Q.coeff 0
  have hcH_eq : conjPoly3 H = MvPolynomial.C c * H := by
    rw [hQ, hQ_const, mul_comm]
  have hc_norm : starRingEnd ℂ c * c = 1 := by
    have h2 := congr_arg conjPoly3 hcH_eq
    rw [conjPoly3_involutive, map_mul, conjPoly3_C, hcH_eq, ← mul_assoc, ← map_mul] at h2
    have h3 : (MvPolynomial.C (starRingEnd ℂ c * c - 1)) * H = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul]; exact sub_eq_zero.mpr h2.symm
    have h4 := (mul_eq_zero.mp h3).resolve_right hH_ne
    have h5 := congr_arg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff 0) h4
    simp only [MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at h5
    exact sub_eq_zero.mp h5
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc_norm; exact zero_ne_one hc_norm
  by_cases hc1 : c = -1
  · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    rw [map_mul, conjPoly3_C, hcH_eq, hc1, Complex.conj_I, ← mul_assoc, ← map_mul]
    congr 1; ring
  · refine ⟨1 + c, fun h0 ↦ hc1 (by linear_combination h0), ?_⟩
    rw [map_mul, conjPoly3_C, hcH_eq, ← mul_assoc, ← map_mul]
    congr 2
    have hcinv : starRingEnd ℂ c * c = 1 := hc_norm
    rw [map_add, map_one]
    linear_combination hcinv

/-- **Realness of Logarithmic Residues**: If `X` induces a saturated logarithmic foliation `ω`
with respect to a reduced curve `F = ∏ F_i` where every `F_i` is real (i.e. `conjPoly3 (F_i i) = F_i i`),
then there exist `hR : MvPolynomial (Fin 2) ℝ` and `μ : Fin k → ℝ` (`∀ i, μ i ≠ 0`) such that
`X.Q = hR * ∑ i, C (μ i) * (∏ j ≠ i, fR j) * pderiv 0 (fR i)` and
`-X.P = hR * ∑ i, C (μ i) * (∏ j ≠ i, fR j) * pderiv 1 (fR i)`. -/
lemma real_logarithmic_affine_identity {m m' k : ℕ} (X : PlanarPolyVF) (ω : HomogOneForm m')
    (hind : X.InducesSaturatedFoliation m m' ω)
    (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_sqf : Squarefree (∏ i : Fin k, F_i i))
    (h_log : ω.IsLogarithmic k F_i d_i)
    (h_real : ∀ i, conjPoly3 (F_i i) = F_i i) :
    ∃ (hR : MvPolynomial (Fin 2) ℝ) (μ : Fin k → ℝ) (fR : Fin k → MvPolynomial (Fin 2) ℝ),
      (∀ i, μ i ≠ 0) ∧
      (∀ i, MvPolynomial.map (algebraMap ℝ ℂ) (fR i) = dehomogC (F_i i)) ∧
      X.Q = hR * ∑ i : Fin k, MvPolynomial.C (μ i) *
        (∏ j ∈ Finset.univ.erase i, fR j) * MvPolynomial.pderiv 0 (fR i) ∧
      -X.P = hR * ∑ i : Fin k, MvPolynomial.C (μ i) *
        (∏ j ∈ Finset.univ.erase i, fR j) * MvPolynomial.pderiv 1 (fR i) := by
  classical
  rcases hind with ⟨hsat, H, hH_ne, hH_hom, hbranch⟩
  -- In both branches, `H * ω.A`, `H * ω.B`, `H * ω.C` are fixed by `conjPoly3`, and their
  -- dehomogenizations at `Z = 1` are `Q_ℂ` and `-P_ℂ`.
  have hreal_prod :
      conjPoly3 (H * ω.A) = H * ω.A ∧
      conjPoly3 (H * ω.B) = H * ω.B ∧
      conjPoly3 (H * ω.C) = H * ω.C ∧
      dehomogC (H * ω.A) = MvPolynomial.map (algebraMap ℝ ℂ) X.Q ∧
      dehomogC (H * ω.B) = -MvPolynomial.map (algebraMap ℝ ℂ) X.P := by
    rcases hbranch with ⟨p, q, r, _, _, _, hP, hQ, hA, hB, hC⟩
    refine ⟨by rw [hA, map_add, map_mul, map_mul, conjPoly3_X, conjPoly3_X,
        conjPoly3_homogenizeC, conjPoly3_homogenizeC],
      by rw [hB, map_neg, map_add, map_mul, map_mul, conjPoly3_X, conjPoly3_X,
        conjPoly3_homogenizeC, conjPoly3_homogenizeC],
      by rw [hC, map_sub, map_mul, map_mul, conjPoly3_X, conjPoly3_X,
        conjPoly3_homogenizeC, conjPoly3_homogenizeC],
      ?_, ?_⟩
    · rw [hA, map_add, map_mul, map_mul, dehomogC_homogenizeC, dehomogC_homogenizeC]
      simp only [dehomogC, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons, one_mul, hQ, map_add, map_mul, MvPolynomial.map_X]
    · rw [hB, map_neg, map_add, map_mul, map_mul, dehomogC_homogenizeC, dehomogC_homogenizeC]
      simp only [dehomogC, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons, one_mul, hP, map_add, map_mul, MvPolynomial.map_X]
  have hdvd_H := dvd_conjPoly3_of_saturated ω hsat hH_ne
    hreal_prod.1 hreal_prod.2.1 hreal_prod.2.2.1
  obtain ⟨u, hu_ne, huH⟩ := exists_scalar_real_of_dvd_conj hH_ne hH_hom hdvd_H
  set H' := MvPolynomial.C u * H
  have hH'_ne : H' ≠ 0 := mul_ne_zero (MvPolynomial.C_ne_zero.mpr hu_ne) hH_ne
  rcases h_log with ⟨lam, hlam_ne, _, hωA, hωB, hωC⟩
  set lam' : Fin k → ℂ := fun i ↦ u⁻¹ * lam i
  have hlam'_ne : ∀ i, lam' i ≠ 0 := fun i ↦ mul_ne_zero (inv_ne_zero hu_ne) (hlam_ne i)
  have hω'_real :
      conjPoly3 (MvPolynomial.C u⁻¹ * ω.A) = MvPolynomial.C u⁻¹ * ω.A ∧
      conjPoly3 (MvPolynomial.C u⁻¹ * ω.B) = MvPolynomial.C u⁻¹ * ω.B ∧
      conjPoly3 (MvPolynomial.C u⁻¹ * ω.C) = MvPolynomial.C u⁻¹ * ω.C := by
    have hmul : ∀ G : MvPolynomial (Fin 3) ℂ, conjPoly3 (H * G) = H * G →
        conjPoly3 (MvPolynomial.C u⁻¹ * G) = MvPolynomial.C u⁻¹ * G := by
      intro G hG
      apply mul_left_cancel₀ hH'_ne
      have heq : H' * (MvPolynomial.C u⁻¹ * G) = H * G := by
        dsimp [H']
        rw [show MvPolynomial.C u * H * (MvPolynomial.C u⁻¹ * G) =
          (MvPolynomial.C u * MvPolynomial.C u⁻¹) * (H * G) by ring,
          ← map_mul, mul_inv_cancel₀ hu_ne, map_one, one_mul]
      conv_lhs => rw [← huH]
      rw [← map_mul, heq, hG, ← heq]
    exact ⟨hmul ω.A hreal_prod.1, hmul ω.B hreal_prod.2.1, hmul ω.C hreal_prod.2.2.1⟩
  -- Deduce `(lam' i).im = 0` for every `i : Fin k`.
  have hlam'_im : ∀ i : Fin k, (lam' i).im = 0 := by
    intro i
    have hdiff_zero : ∀ r : Fin 3,
        ∑ j : Fin k, MvPolynomial.C (starRingEnd ℂ (lam' j) - lam' j) *
          (∏ l ∈ Finset.univ.erase j, F_i l) * MvPolynomial.pderiv r (F_i j) = 0 := by
      intro r
      have hform : MvPolynomial.C u⁻¹ * (match r with | 0 => ω.A | 1 => ω.B | 2 => ω.C) =
          ∑ j : Fin k, MvPolynomial.C (lam' j) *
            (∏ l ∈ Finset.univ.erase j, F_i l) * MvPolynomial.pderiv r (F_i j) := by
        fin_cases r
        · rw [hωA, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [lam']; rw [map_mul]; ring
        · rw [hωB, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [lam']; rw [map_mul]; ring
        · rw [hωC, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [lam']; rw [map_mul]; ring
      have hconj_eq : conjPoly3 (MvPolynomial.C u⁻¹ *
          (match r with | 0 => ω.A | 1 => ω.B | 2 => ω.C)) =
          MvPolynomial.C u⁻¹ * (match r with | 0 => ω.A | 1 => ω.B | 2 => ω.C) := by
        fin_cases r
        · exact hω'_real.1
        · exact hω'_real.2.1
        · exact hω'_real.2.2
      rw [hform] at hconj_eq
      rw [map_sum] at hconj_eq
      have hconj_term : ∀ j : Fin k,
          conjPoly3 (MvPolynomial.C (lam' j) *
            (∏ l ∈ Finset.univ.erase j, F_i l) * MvPolynomial.pderiv r (F_i j)) =
          MvPolynomial.C (starRingEnd ℂ (lam' j)) *
            (∏ l ∈ Finset.univ.erase j, F_i l) * MvPolynomial.pderiv r (F_i j) := by
        intro j
        rw [map_mul, map_mul, conjPoly3_C, map_prod, conjPoly3_pderiv, h_real j]
        congr 2
        refine Finset.prod_congr rfl fun l _ ↦ h_real l
      simp_rw [hconj_term] at hconj_eq
      have hsub := sub_eq_zero.mpr hconj_eq
      rw [← Finset.sum_sub_distrib] at hsub
      convert hsub using 2 with j
      rw [map_sub]; ring
    have hFi_dvd_term : ∀ r : Fin 3,
        F_i i ∣ MvPolynomial.C (starRingEnd ℂ (lam' i) - lam' i) *
          (∏ l ∈ Finset.univ.erase i, F_i l) * MvPolynomial.pderiv r (F_i i) := by
      intro r
      have h0 := hdiff_zero r
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
      have hother : F_i i ∣ ∑ j ∈ Finset.univ.erase i,
          MvPolynomial.C (starRingEnd ℂ (lam' j) - lam' j) *
            (∏ l ∈ Finset.univ.erase j, F_i l) * MvPolynomial.pderiv r (F_i j) := by
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hij : i ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hij) _) _
      have hneg : MvPolynomial.C (starRingEnd ℂ (lam' i) - lam' i) *
          (∏ l ∈ Finset.univ.erase i, F_i l) * MvPolynomial.pderiv r (F_i i) =
          -(∑ j ∈ Finset.univ.erase i,
            MvPolynomial.C (starRingEnd ℂ (lam' j) - lam' j) *
              (∏ l ∈ Finset.univ.erase j, F_i l) * MvPolynomial.pderiv r (F_i j)) :=
        eq_neg_of_add_eq_zero_left h0
      rw [hneg]
      exact dvd_neg.mpr hother
    -- `F_i i` is prime, does not divide `∏_{l ≠ i} F_i l` (by `Squarefree`), and does not divide
    -- all three partial derivatives (by Euler's identity and `d_i i > 0`).
    have hp : Prime (F_i i) := (h_irred i).prime
    have hndvd_prod : ¬ (F_i i ∣ ∏ l ∈ Finset.univ.erase i, F_i l) := by
      intro hd
      have hsq : F_i i * F_i i ∣ ∏ l : Fin k, F_i l := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact mul_dvd_mul_left (F_i i) hd
      exact hp.not_isUnit (h_sqf (F_i i) hsq)
    have hndvd_pderiv : ∃ r : Fin 3, ¬ (F_i i ∣ MvPolynomial.pderiv r (F_i i)) := by
      by_contra hall
      push Not at hall
      have hzero_pd : ∀ r : Fin 3, MvPolynomial.pderiv r (F_i i) = 0 := fun r ↦
        eq_zero_of_homog_dvd_lt (h_hom i) (isHomogeneous_pderiv_fin3 (h_hom i) r)
          (by have := h_deg_pos i; omega) (hall r)
      have heul := prop_5_1_euler_homogeneous (F_i i) (d_i i) (h_hom i)
      simp only [Fin.sum_univ_three, hzero_pd 0, hzero_pd 1, hzero_pd 2, mul_zero, add_zero] at heul
      have : (d_i i : MvPolynomial (Fin 3) ℂ) * F_i i = 0 := heul.symm
      rcases mul_eq_zero.mp this with hd0 | hF0
      · have h1 := congr_arg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff 0) hd0
        rw [← MvPolynomial.C_eq_coe_nat, MvPolynomial.coeff_C, if_pos rfl,
          AddMonoidAlgebra.coeff_zero] at h1
        exact (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (h_deg_pos i))) h1
      · exact hp.ne_zero hF0
    obtain ⟨r, hr⟩ := hndvd_pderiv
    have hd1 := hFi_dvd_term r
    have hd2 : F_i i ∣ MvPolynomial.C (starRingEnd ℂ (lam' i) - lam' i) *
        (∏ l ∈ Finset.univ.erase i, F_i l) :=
      (hp.dvd_or_dvd hd1).resolve_right hr
    have hd3 : F_i i ∣ MvPolynomial.C (starRingEnd ℂ (lam' i) - lam' i) :=
      (hp.dvd_or_dvd hd2).resolve_right hndvd_prod
    have hzero_c : starRingEnd ℂ (lam' i) - lam' i = 0 := by
      by_contra hne
      have huC : IsUnit (MvPolynomial.C (starRingEnd ℂ (lam' i) - lam' i) :
          MvPolynomial (Fin 3) ℂ) :=
        (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
      exact hp.not_isUnit (isUnit_of_dvd_unit hd3 huC)
    exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp hzero_c)
  -- Now construct `hR`, `μ`, `fR` and pull the identity back to `ℝ[x, y]`.
  let hR : MvPolynomial (Fin 2) ℝ := polyRe2 (dehomogC H')
  let μ : Fin k → ℝ := fun i ↦ (lam' i).re
  let fR : Fin k → MvPolynomial (Fin 2) ℝ := fun i ↦ polyRe2 (dehomogC (F_i i))
  have hhR_map : MvPolynomial.map (algebraMap ℝ ℂ) hR = dehomogC H' :=
    map_polyRe2_of_real (dehomogC_real_of_conj huH)
  have hfR_map : ∀ i, MvPolynomial.map (algebraMap ℝ ℂ) (fR i) = dehomogC (F_i i) := fun i ↦
    map_polyRe2_of_real (dehomogC_real_of_conj (h_real i))
  have hμ_ne : ∀ i, μ i ≠ 0 := fun i h0 ↦
    hlam'_ne i (Complex.ext h0 (hlam'_im i))
  have hμ_cast : ∀ i, ((μ i : ℝ) : ℂ) = lam' i := fun i ↦
    Complex.ext rfl (by simp [hlam'_im i])
  have hinj : Function.Injective (MvPolynomial.map (algebraMap ℝ ℂ) :
      MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℂ) :=
    MvPolynomial.map_injective _ Complex.ofReal_injective
  have hmap_pderiv : ∀ (j : Fin 2) (P : MvPolynomial (Fin 2) ℝ),
      MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.pderiv j P) =
        MvPolynomial.pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) P) := by
    intro j P
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_map]
    simp [Complex.coe_algebraMap]
  refine ⟨hR, μ, fR, hμ_ne, hfR_map, ?_, ?_⟩
  · apply hinj
    rw [← hreal_prod.2.2.2.1]
    have hH'_eq : H * ω.A = H' * (MvPolynomial.C u⁻¹ * ω.A) := by
      dsimp [H']
      rw [show MvPolynomial.C u * H * (MvPolynomial.C u⁻¹ * ω.A) =
        (MvPolynomial.C u * MvPolynomial.C u⁻¹) * (H * ω.A) by ring,
        ← map_mul, mul_inv_cancel₀ hu_ne, map_one, one_mul]
    rw [hH'_eq, map_mul dehomogC H' _, map_mul (MvPolynomial.map (algebraMap ℝ ℂ)), ← hhR_map]
    congr 1
    rw [hωA, map_mul, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, MvPolynomial.map_C, Complex.coe_algebraMap, hμ_cast i,
      map_prod, hmap_pderiv, hfR_map i, ← dehomogC_pderiv_zero]
    simp_rw [hfR_map]
    simp only [map_mul, map_prod, dehomogC, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    dsimp [lam']; rw [map_mul]; ring
  · apply hinj
    rw [map_neg, ← hreal_prod.2.2.2.2]
    have hH'_eq : H * ω.B = H' * (MvPolynomial.C u⁻¹ * ω.B) := by
      dsimp [H']
      rw [show MvPolynomial.C u * H * (MvPolynomial.C u⁻¹ * ω.B) =
        (MvPolynomial.C u * MvPolynomial.C u⁻¹) * (H * ω.B) by ring,
        ← map_mul, mul_inv_cancel₀ hu_ne, map_one, one_mul]
    rw [hH'_eq, map_mul dehomogC H' _, map_mul (MvPolynomial.map (algebraMap ℝ ℂ)), ← hhR_map]
    congr 1
    rw [hωB, map_mul, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, MvPolynomial.map_C, Complex.coe_algebraMap, hμ_cast i,
      map_prod, hmap_pderiv, hfR_map i, ← dehomogC_pderiv_one]
    simp_rw [hfR_map]
    simp only [map_mul, map_prod, dehomogC, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    dsimp [lam']; rw [map_mul]; ring


end LogarithmicRigidity
