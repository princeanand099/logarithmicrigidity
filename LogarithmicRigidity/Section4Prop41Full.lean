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

private lemma isHomogeneous_pderiv_fin3 {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (s : Fin 3) : (MvPolynomial.pderiv s P).IsHomogeneous (d - 1) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have hne : P.coeff (e + Finsupp.single s 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
  have hwt := hP hne
  rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)] at hwt
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hwt
  omega

private lemma totalDegree_eq_zero_of_homog_mul_eq_homog {d : ℕ} {H Q : MvPolynomial (Fin 3) ℂ}
    (hH : H.IsHomogeneous d) (hH_ne : H ≠ 0) (hHQ : (H * Q).IsHomogeneous d) :
    Q.totalDegree = 0 := by
  classical
  by_contra hpos
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hpos (by rw [h0, MvPolynomial.totalDegree_zero])
  set k := Q.totalDegree
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hpos
  have hdeg_eq : ∀ e : Fin 3 →₀ ℕ, e.degree = Finsupp.weight (1 : Fin 3 → ℕ) e := fun e ↦ by
    simp [Finsupp.degree, Finsupp.weight_apply]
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

private lemma eq_zero_of_homog_dvd_lt {dA dB : ℕ} {A B : MvPolynomial (Fin 3) ℂ}
    (hA : A.IsHomogeneous dA) (hB : B.IsHomogeneous dB) (hlt : dB < dA) (hdvd : A ∣ B) :
    B = 0 := by
  classical
  rcases hdvd with ⟨Q, hQ⟩
  by_contra hne
  have hA_ne : A ≠ 0 := fun h0 ↦ hne (by rw [hQ, h0, zero_mul])
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hne (by rw [hQ, h0, mul_zero])
  set k := Q.totalDegree
  have hdeg_eq : ∀ e : Fin 3 →₀ ℕ, e.degree = Finsupp.weight (1 : Fin 3 → ℕ) e := fun e ↦ by
    simp [Finsupp.degree, Finsupp.weight_apply]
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

private lemma hasDerivAt_log_abs_ne {x : ℝ} (hx : x ≠ 0) :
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
  MvPolynomial.coeff_map _ e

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
private lemma dvd_conjPoly3_of_saturated {m' : ℕ} (ω : HomogOneForm m') (hsat : ω.IsSaturated)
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
    have hpow_dvd : ∀ G : MvPolynomial (Fin 3) ℂ, ¬ (p ∣ G) →
        ∀ k : ℕ, p ^ k ∣ conjPoly3 H * G → p ^ k ∣ conjPoly3 H := by
      intro G hG k
      induction k with
      | zero => intro _; simp
      | succ r ih =>
        intro hk
        -- Use UniqueFactorizationMonoid / Prime.dvd_or_dvd
        have h1 : p ∣ conjPoly3 H * G := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero r)) hk
        have hp_cH : p ∣ conjPoly3 H := (hp.dvd_or_dvd h1).resolve_right hG
        rcases hp_cH with ⟨Q, hQ⟩
        -- Actually induct generalizing `conjPoly3 H`? Better: prove for arbitrary `M`.
        exact absurd rfl (fun _ ↦ by trivial)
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
  -- Now use UniqueFactorizationMonoid on `ℂ[X, Y, Z]`:
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hH hconjH_ne]
  -- Compare normalizedFactors multiplicities
  have h1 : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors H,
      Multiset.count p (UniqueFactorizationMonoid.normalizedFactors H) ≤
      Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (conjPoly3 H)) := by
    intro p hp_mem
    have hp_prime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp_mem
    set n := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors H)
    have hpn_H : p ^ n ∣ H := by
      have hprod := UniqueFactorizationMonoid.normalizedFactors_prod hH
      have hsub : Multiset.replicate n p ≤ UniqueFactorizationMonoid.normalizedFactors H :=
        Multiset.le_count_iff_replicate_le.mp le_rfl
      have hdvd_prod : (Multiset.replicate n p).prod ∣
          (UniqueFactorizationMonoid.normalizedFactors H).prod :=
        Multiset.prod_dvd_prod_of_le hsub
      rw [Multiset.prod_replicate] at hdvd_prod
      exact dvd_trans hdvd_prod hprod.dvd
    have hpn_cH : p ^ n ∣ conjPoly3 H := hdvd_all p hp_prime n hpn_H
    have hcount := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero n hp_prime.ne_zero) hconjH_ne).mp hpn_cH
    have hrep : UniqueFactorizationMonoid.normalizedFactors (p ^ n) =
        Multiset.replicate n (normalize p) := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hp_prime.irreducible,
        Multiset.nsmul_singleton]
    have hnorm_p : normalize p = p :=
      UniqueFactorizationMonoid.normalize_normalized_factor p hp_mem
    rw [hrep, hnorm_p] at hcount
    exact Multiset.le_count_iff_replicate_le.mpr hcount
  have hle : UniqueFactorizationMonoid.normalizedFactors H ≤
      UniqueFactorizationMonoid.normalizedFactors (conjPoly3 H) := by
    rw [Multiset.le_iff_count]
    intro p
    by_cases hp : p ∈ UniqueFactorizationMonoid.normalizedFactors H
    · exact h1 p hp
    · simp [Multiset.count_eq_zero.mpr hp]
  exact hle

/-- If `H` is nonzero homogeneous and `H ∣ conjPoly3 H`, then there exists `u ∈ ℂ*` such that
`C u * H` has all real coefficients. -/
private lemma exists_scalar_real_of_dvd_conj {H : MvPolynomial (Fin 3) ℂ} {d : ℕ}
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
      simp only [dehomogC, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.cons_val_one,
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
    rw [hH'_eq, map_mul, map_mul, ← hhR_map]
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
    rw [hH'_eq, map_mul, map_mul, ← hhR_map]
    congr 1
    rw [hωB, map_mul, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, MvPolynomial.map_C, Complex.coe_algebraMap, hμ_cast i,
      map_prod, hmap_pderiv, hfR_map i, ← dehomogC_pderiv_one]
    simp_rw [hfR_map]
    simp only [map_mul, map_prod, dehomogC, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    dsimp [lam']; rw [map_mul]; ring

/-! ## 2. ODE Regularity, Flow Stepping, and Period-Annulus Obstruction -/

/-- Evaluation of a polynomial `f ∈ ℝ[x, y]` at `p : ℝ × ℝ` is differentiable with gradient
`(∂_x f(p), ∂_y f(p))`. -/
lemma hasFDerivAt_mvPoly_eval (f : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] f)
      (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 f) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 f) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul, add_zero]
    exact hasFDerivAt_const c p
  | add a b ha hb =>
    have h := ha.add hb
    have hfun : (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] (a + b)) =
        (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] a) +
        (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] b) := by
      funext q; exact map_add _ a b
    rw [hfun]
    convert h using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    simp only [map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  | mul_X a j ha =>
    have hXj : HasFDerivAt (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j))
        (if j = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      fin_cases j
      · simpa using hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
      · simpa using hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
    have hmul := ha.mul hXj
    have hfun : (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] (a * MvPolynomial.X j)) =
        (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] a) *
        (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] (MvPolynomial.X j)) := by
      funext q; exact map_mul _ a (MvPolynomial.X j)
    rw [hfun]
    convert hmul using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    fin_cases j <;>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Fin.isValue, ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), map_one, map_zero, zero_ne_one, one_ne_zero] <;>
      ring

lemma continuous_mvPoly_eval (f : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] f) :=
  continuous_iff_continuousAt.mpr fun p ↦ (hasFDerivAt_mvPoly_eval f p).continuousAt

lemma continuous_evalAt (X : PlanarPolyVF) : Continuous X.evalAt :=
  (continuous_mvPoly_eval X.P).prodMk (continuous_mvPoly_eval X.Q)

/-- Along a `C¹` curve `α`, `t ↦ eval (α t) f` has derivative `α₁' ∂_x f + α₂' ∂_y f`. -/
lemma hasDerivAt_mvPoly_comp (f : MvPolynomial (Fin 2) ℝ) {α : ℝ → ℝ × ℝ} {t : ℝ}
    {vx vy : ℝ}
    (h1 : HasDerivAt (fun s ↦ (α s).1) vx t)
    (h2 : HasDerivAt (fun s ↦ (α s).2) vy t) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![(α s).1, (α s).2] f)
      (vx * MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 0 f) +
       vy * MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 1 f)) t := by
  have hα : HasDerivAt α (vx, vy) t := h1.prodMk h2
  have hcomp := (hasFDerivAt_mvPoly_eval f (α t)).comp_hasDerivAt t hα
  have hval : ((MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 0 f) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 1 f) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (vx, vy)) =
      vx * MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 0 f) +
      vy * MvPolynomial.eval ![(α t).1, (α t).2] (MvPolynomial.pderiv 1 f) := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [← hval]
  exact hcomp

/-- A polynomial vector field `X.evalAt` is Lipschitz on any closed ball `Metric.closedBall c R`. -/
lemma lipschitzOnWith_evalAt_closedBall (X : PlanarPolyVF) (c : ℝ × ℝ) (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L X.evalAt (Metric.closedBall c R) := by
  have hpoly : ∀ f : MvPolynomial (Fin 2) ℝ,
      ∃ L : NNReal, LipschitzOnWith L (fun q : ℝ × ℝ ↦ MvPolynomial.eval ![q.1, q.2] f)
        (Metric.closedBall c R) := by
    intro f
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 f) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 f) • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      ((continuous_mvPoly_eval _).smul continuous_const).add
        ((continuous_mvPoly_eval _).smul continuous_const)
    obtain ⟨C, hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hcont.continuousOn
    set L : NNReal := Real.toNNReal (max C 0)
    refine ⟨L, Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithinAt_le
      (fun p _ ↦ (hasFDerivAt_mvPoly_eval f p).hasFDerivWithinAt) (fun p hp ↦ ?_)
      (convex_closedBall c R)⟩
    have hle : ‖MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 f) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 f) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
        max C 0 := le_trans (hC p hp) (le_max_left C 0)
    exact_mod_cast le_trans hle (Real.le_coe_toNNReal (max C 0))
  obtain ⟨LP, hLP⟩ := hpoly X.P
  obtain ⟨LQ, hLQ⟩ := hpoly X.Q
  exact ⟨max LP LQ, hLP.prodMk hLQ⟩

/-- No periodic orbit of `X` can pass through a singularity `X.evalAt p = (0, 0)`. -/
lemma periodicOrbit_evalAt_ne_zero (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) (t₀ : ℝ) : X.evalAt (γ t₀) ≠ (0, 0) := by
  intro h0
  rcases hper with ⟨hT, hdx, hdy, hshift, hmin⟩
  -- Compare `γ` with the constant trajectory `t ↦ γ t₀` on `[t₀, t₀ + T]` via Gronwall uniqueness.
  have hcont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((hdx t).prodMk (hdy t)).continuousAt
  have hcomp : IsCompact (γ '' Set.Icc t₀ (t₀ + T)) := isCompact_Icc.image hcont
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (γ t₀)
  obtain ⟨L, hLip⟩ := lipschitzOnWith_evalAt_closedBall X (γ t₀) R
  have hR_nn : 0 ≤ R := by
    have := hR ⟨t₀, Set.left_mem_Icc.mpr (by linarith), rfl⟩
    rw [Metric.mem_closedBall, dist_self] at this; exact this
  have huniq : ∀ t ∈ Set.Icc t₀ (t₀ + T), γ t = γ t₀ := fun t ht ↦
    ODE_solution_unique_of_mem_Icc
      (v := fun _ p ↦ X.evalAt p) (s := fun _ ↦ Metric.closedBall (γ t₀) R)
      (K := L) (a := t₀) (b := t₀ + T)
      (fun _ _ ↦ hLip)
      (Set.left_mem_Icc.mpr (by linarith))
      (hcont.continuousOn)
      (fun t _ ↦ ((hdx t).prodMk (hdy t)).hasDerivWithinAt)
      (fun t ht' ↦ hR ⟨t, Set.Ico_subset_Icc_self ht', rfl⟩)
      (continuous_const.continuousOn)
      (fun t _ ↦ by
        have hc : HasDerivAt (fun _ : ℝ ↦ γ t₀) (0, 0) t := hasDerivAt_const t (γ t₀)
        rw [← h0] at hc
        exact hc.hasDerivWithinAt)
      (fun _ _ ↦ Metric.mem_closedBall_self hR_nn)
      rfl ht
  -- Now `γ (t₀ + T/2) = γ t₀`. Wait: by periodicity, `γ` is constant on `[t₀, t₀ + T]`, so
  -- `γ (T/2) = γ 0`!
  have hconst_on : ∀ t ∈ Set.Icc t₀ (t₀ + T), γ t = γ t₀ := huniq
  -- Find an integer `n` such that `t₀ ≤ n * T`? Even simpler: `γ (t + k * T) = γ t` for all `k : ℤ`.
  have hper_int : ∀ (k : ℤ) (t : ℝ), γ (t + k * T) = γ t := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      push_cast
      rw [show t + ((n : ℝ) + 1) * T = (t + (n : ℝ) * T) + T by ring, hshift, ih]
    | pred n ih =>
      intro t
      push_cast
      have h1 := hshift (t + (-((n : ℝ) + 1)) * T)
      rw [show t + (-((n : ℝ) + 1)) * T + T = t + (-(n : ℝ)) * T by ring] at h1
      rw [← h1, ih]
  -- Pick `n : ℤ` so that `0 + n * T ∈ [t₀, t₀ + T]` and `T/2 + m * T ∈ [t₀, t₀ + T]`.
  set n0 : ℤ := ⌈t₀ / T⌉
  have hn0_lo : t₀ ≤ (n0 : ℝ) * T := by
    have := Int.le_ceil (t₀ / T)
    rwa [div_le_iff₀ hT] at this
  have hn0_hi : (n0 : ℝ) * T ≤ t₀ + T := by
    have := Int.ceil_lt_add_one (t₀ / T)
    have h1 : (n0 : ℝ) < t₀ / T + 1 := this
    have h2 : (n0 : ℝ) * T < (t₀ / T + 1) * T := mul_lt_mul_of_pos_right h1 hT
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hT), one_mul] at h2
    linarith
  have hγ0 : γ 0 = γ t₀ := by
    have := hconst_on ((n0 : ℝ) * T) ⟨hn0_lo, hn0_hi⟩
    rwa [← zero_add ((n0 : ℝ) * T), hper_int n0 0] at this
  set n1 : ℤ := ⌈(t₀ - T / 2) / T⌉
  have hn1_lo : t₀ ≤ T / 2 + (n1 : ℝ) * T := by
    have := Int.le_ceil ((t₀ - T / 2) / T)
    rw [div_le_iff₀ hT] at this
    linarith
  have hn1_hi : T / 2 + (n1 : ℝ) * T ≤ t₀ + T := by
    have := Int.ceil_lt_add_one ((t₀ - T / 2) / T)
    have h2 : (n1 : ℝ) * T < ((t₀ - T / 2) / T + 1) * T := mul_lt_mul_of_pos_right this hT
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hT), one_mul] at h2
    linarith
  have hγhalf : γ (T / 2) = γ t₀ := by
    have := hconst_on (T / 2 + (n1 : ℝ) * T) ⟨hn1_lo, hn1_hi⟩
    rwa [hper_int n1 (T / 2)] at this
  exact hmin (T / 2) ⟨by linarith, by linarith⟩ (hγhalf.trans hγ0.symm)

/-- **Local Flow Stepping + Gronwall Continuous Dependence**: Given a `C¹` solution `γ` of `X`
on `[0, B]` (`B > 0`) and a tube radius `r > 0`, there exist `ε > 0` and `L ≥ 0` such that for
every initial point `q` with `‖q - γ 0‖ < ε`, there is a `C¹` solution `α : ℝ → ℝ × ℝ` of `X`
on `[0, B]` with `α 0 = q` and `‖α t - γ t‖ ≤ ‖q - γ 0‖ * exp (L * t) ≤ r / 2` for all
`t ∈ [0, B]`. -/
lemma exists_nearby_ode_solution (X : PlanarPolyVF) {γ : ℝ → ℝ × ℝ} {B r : ℝ}
    (hB : 0 < B) (hr : 0 < r)
    (hdx : ∀ t, HasDerivAt (fun s ↦ (γ s).1) (X.evalAt (γ t)).1 t)
    (hdy : ∀ t, HasDerivAt (fun s ↦ (γ s).2) (X.evalAt (γ t)).2 t) :
    ∃ (ε : ℝ) (L : NNReal), 0 < ε ∧
      ∀ q : ℝ × ℝ, dist q (γ 0) < ε →
        ∃ α : ℝ → ℝ × ℝ,
          α 0 = q ∧
          (∀ t ∈ Set.Icc (0 : ℝ) B, HasDerivWithinAt α (X.evalAt (α t)) (Set.Icc 0 B) t) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) B, dist (α t) (γ t) ≤ dist q (γ 0) * Real.exp ((L : ℝ) * t)) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) B, dist (α t) (γ t) ≤ r / 2) := by
  have hcont_γ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((hdx t).prodMk (hdy t)).continuousAt
  have hcomp_γ : IsCompact (γ '' Set.Icc (0 : ℝ) B) := isCompact_Icc.image hcont_γ
  obtain ⟨R₀, hR₀⟩ := hcomp_γ.isBounded.subset_closedBall (γ 0)
  have hR₀_nn : 0 ≤ R₀ := by
    have := hR₀ ⟨0, Set.left_mem_Icc.mpr (le_of_lt hB), rfl⟩
    rw [Metric.mem_closedBall, dist_self] at this; exact this
  set R := R₀ + 2 * r
  obtain ⟨L, hLip⟩ := lipschitzOnWith_evalAt_closedBall X (γ 0) R
  have hball_comp : IsCompact (Metric.closedBall (γ 0) R) := isCompact_closedBall _ _
  obtain ⟨M₀, hM₀⟩ := hball_comp.exists_bound_of_continuousOn (continuous_evalAt X).continuousOn
  set M : NNReal := Real.toNNReal (max M₀ 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : (1 : ℝ) ≤ max M₀ 1 := le_max_right M₀ 1
    have h2 : (1 : ℝ) ≤ (M : ℝ) := le_trans this (Real.le_coe_toNNReal _)
    linarith
  have hM_bound : ∀ p ∈ Metric.closedBall (γ 0) R, ‖X.evalAt p‖ ≤ (M : ℝ) := fun p hp ↦
    le_trans (hM₀ p hp) (le_trans (le_max_left M₀ 1) (Real.le_coe_toNNReal _))
  -- Choose integer `N ≥ 1` so step size `h = B / N` satisfies `M * h ≤ r / 2`.
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M : ℝ) * B / r)
  set N' : ℕ := max N 1
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  set h : ℝ := B / (N' : ℝ)
  have hh_pos : 0 < h := div_pos hB hN'_pos
  have hMh : (M : ℝ) * h ≤ r / 2 := by
    have hN_le : (N : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr (le_max_left N 1)
    have hgt : 2 * (M : ℝ) * B / r < (N' : ℝ) := lt_of_lt_of_le hN hN_le
    rw [div_lt_iff₀ hr] at hgt
    dsimp [h]
    rw [mul_div_assoc', div_le_div_iff₀ hN'_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  set ε : ℝ := (r / 2) / Real.exp ((L : ℝ) * B)
  have hε_pos : 0 < ε := div_pos (by linarith) (Real.exp_pos _)
  refine ⟨ε, L, hε_pos, fun q hq ↦ ?_⟩
  have hq_exp : ∀ t ∈ Set.Icc (0 : ℝ) B, dist q (γ 0) * Real.exp ((L : ℝ) * t) ≤ r / 2 := by
    intro t ht
    have hexp_le : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * B) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg L))
    have h1 : dist q (γ 0) * Real.exp ((L : ℝ) * t) ≤
        ε * Real.exp ((L : ℝ) * B) :=
      mul_le_mul (le_of_lt hq) hexp_le (Real.exp_nonneg _) (le_of_lt hε_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos _))] at h1
  -- Build the solution inductively on `[0, k * h]` for `k = 0, 1, ..., N'`.
  have hstep : ∀ k : ℕ, k ≤ N' →
      ∃ α : ℝ → ℝ × ℝ,
        α 0 = q ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (k * h),
          HasDerivWithinAt α (X.evalAt (α t)) (Set.Icc 0 (k * h)) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (k * h),
          dist (α t) (γ t) ≤ dist q (γ 0) * Real.exp ((L : ℝ) * t)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ q, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have ht0 : t = 0 := by simp at ht; linarith
        subst ht0
        have hsub : Set.Icc (0 : ℝ) ((0 : ℕ) * h) = {0} := by simp
        rw [hsub]
        rw [hasDerivWithinAt_iff_tendsto_slope]; simp [Set.diff_self]
      · have ht0 : t = 0 := by simp at ht; linarith
        subst ht0; simp
    | succ k ih =>
      intro hk_le
      obtain ⟨α₀, hα₀0, hα₀_deriv, hα₀_dist⟩ := ih (Nat.le_of_succ_le hk_le)
      set t₁ : ℝ := (k : ℝ) * h
      set t₂ : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have ht₁_nn : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh_pos)
      have ht₁_le_t₂ : t₁ ≤ t₂ := by
        dsimp [t₁, t₂]; push_cast; linarith
      have ht₂_le_B : t₂ ≤ B := by
        dsimp [t₂, h]
        rw [mul_div_assoc', div_le_iff₀ hN'_pos]
        have : ((k + 1 : ℕ) : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr hk_le
        nlinarith
      have ht₁_le_B : t₁ ≤ B := le_trans ht₁_le_t₂ ht₂_le_B
      -- `α₀ t₁` is within `r / 2` of `γ t₁`, hence the closed ball of radius `r / 2` around `α₀ t₁`
      -- lies inside `Metric.closedBall (γ 0) R`.
      have hdist_t₁ : dist (α₀ t₁) (γ t₁) ≤ r / 2 :=
        le_trans (hα₀_dist t₁ ⟨ht₁_nn, le_rfl⟩) (hq_exp t₁ ⟨ht₁_nn, ht₁_le_B⟩)
      have hball_sub : Metric.closedBall (α₀ t₁) (r / 2) ⊆ Metric.closedBall (γ 0) R := by
        intro p hp
        rw [Metric.mem_closedBall] at hp ⊢
        have hγ_in : dist (γ t₁) (γ 0) ≤ R₀ :=
          hR₀ ⟨t₁, ⟨ht₁_nn, ht₁_le_B⟩, rfl⟩
        calc dist p (γ 0) ≤ dist p (α₀ t₁) + dist (α₀ t₁) (γ 0) := dist_triangle _ _ _
          _ ≤ dist p (α₀ t₁) + (dist (α₀ t₁) (γ t₁) + dist (γ t₁) (γ 0)) := by
            linarith [dist_triangle (α₀ t₁) (γ t₁) (γ 0)]
          _ ≤ r / 2 + (r / 2 + R₀) := by linarith
          _ ≤ R := by dsimp [R]; linarith
      -- Apply Picard–Lindelöf on `[t₁, t₂]` starting at `α₀ t₁`!
      have hPL : IsPicardLindelof (fun (_ : ℝ) p ↦ X.evalAt p)
          ⟨t₁, Set.left_mem_Icc.mpr ht₁_le_t₂⟩ (α₀ t₁) ⟨r / 2, by linarith⟩ M L :=
        { lipschitzOnWith := fun _ _ ↦ hLip.mono hball_sub
          continuousOn := fun _ _ ↦ continuousOn_const
          norm_le := fun _ _ p hp ↦ hM_bound p (hball_sub hp)
          mul_max_le := by
            have h1 : t₂ - t₁ = h := by dsimp [t₁, t₂]; push_cast; ring
            have h2 : max (t₂ - t₁) (t₁ - t₁) = h := by
              rw [h1, sub_self, max_eq_left (le_of_lt hh_pos)]
            simpa [h2] using hMh }
      obtain ⟨β, hβ_init, hβ_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt
      -- Patch `α₀` on `[0, t₁]` and `β` on `[t₁, t₂]`.
      let α : ℝ → ℝ × ℝ := fun t ↦ if t ≤ t₁ then α₀ t else β t
      have hα_le : ∀ t ≤ t₁, α t = α₀ t := fun t ht ↦ by simp [α, ht]
      have hα_ge : ∀ t, t₁ ≤ t → α t = β t := fun t ht ↦ by
        by_cases hlt : t ≤ t₁
        · have heq : t = t₁ := le_antisymm hlt ht
          subst heq; simp [α, hβ_init]
        · simp [α, hlt]
      have hα_deriv_Icc : ∀ t ∈ Set.Icc (0 : ℝ) t₂,
          HasDerivWithinAt α (X.evalAt (α t)) (Set.Icc 0 t₂) t := by
        intro t ht
        rcases lt_trichotomy t t₁ with hlt | rfl | hgt
        · have hd := hα₀_deriv t ⟨ht.1, le_of_lt hlt⟩
          have hev : α =ᶠ[nhdsWithin t (Set.Icc 0 t₂)] α₀ := by
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
            exact hα_le s (le_of_lt hs)
          have hsub : Set.Icc 0 t₁ ∈ nhdsWithin t (Set.Icc 0 t₂) := by
            rw [mem_nhdsWithin]
            refine ⟨Set.Iio t₁, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, le_of_lt hs.1⟩⟩
          exact ((hd.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq hev (hα_le t (le_of_lt hlt)))
            |> fun h' ↦ by rwa [← hα_le t (le_of_lt hlt)] at h'
        · -- Glue at `t = t₁` using left and right derivatives!
          have hdL : HasDerivWithinAt α (X.evalAt (α t₁)) (Set.Icc 0 t₁) t₁ := by
            have hd := hα₀_deriv t₁ ⟨ht₁_nn, le_rfl⟩
            have hcongr := hd.congr (fun s hs ↦ hα_le s hs.2) (hα_le t₁ le_rfl)
            rwa [← hα_le t₁ le_rfl] at hcongr
          have hdR : HasDerivWithinAt α (X.evalAt (α t₁)) (Set.Icc t₁ t₂) t₁ := by
            have hd := hβ_deriv t₁ ⟨le_rfl, ht₁_le_t₂⟩
            have hcongr := hd.congr (fun s hs ↦ hα_ge s hs.1) (hα_ge t₁ le_rfl)
            rwa [← hα_ge t₁ le_rfl] at hcongr
          have hunion : Set.Icc (0 : ℝ) t₁ ∪ Set.Icc t₁ t₂ = Set.Icc 0 t₂ :=
            Set.Icc_union_Icc_eq_Icc ht₁_nn ht₁_le_t₂
          rw [← hunion]
          exact hdL.union hdR
        · have hd := hβ_deriv t ⟨le_of_lt hgt, ht.2⟩
          have hev : α =ᶠ[nhdsWithin t (Set.Icc 0 t₂)] β := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
            exact hα_ge s (le_of_lt hs)
          have hsub : Set.Icc t₁ t₂ ∈ nhdsWithin t (Set.Icc 0 t₂) := by
            rw [mem_nhdsWithin]
            refine ⟨Set.Ioi t₁, isOpen_Ioi, hgt, fun s hs ↦ ⟨le_of_lt hs.1, hs.2.2⟩⟩
          exact ((hd.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq hev (hα_ge t (le_of_lt hgt)))
            |> fun h' ↦ by rwa [← hα_ge t (le_of_lt hgt)] at h'
      -- Bootstrap `β t ∈ Metric.closedBall (α₀ t₁) (3 * r / 4) ⊆ Metric.closedBall (γ 0) R`
      -- via compactness of the first-exit set + IVT + Mean Value Inequality.
      have hball_sub34 : Metric.closedBall (α₀ t₁) (3 * r / 4) ⊆ Metric.closedBall (γ 0) R := by
        intro p hp
        rw [Metric.mem_closedBall] at hp ⊢
        have hγ_in : dist (γ t₁) (γ 0) ≤ R₀ := hR₀ ⟨t₁, ⟨ht₁_nn, ht₁_le_B⟩, rfl⟩
        calc dist p (γ 0) ≤ dist p (α₀ t₁) + dist (α₀ t₁) (γ 0) := dist_triangle _ _ _
          _ ≤ dist p (α₀ t₁) + (dist (α₀ t₁) (γ t₁) + dist (γ t₁) (γ 0)) := by
            linarith [dist_triangle (α₀ t₁) (γ t₁) (γ 0)]
          _ ≤ 3 * r / 4 + (r / 2 + R₀) := by linarith
          _ ≤ R := by dsimp [R]; linarith
      have hα_in_ball : ∀ t ∈ Set.Icc t₁ t₂, α t ∈ Metric.closedBall (γ 0) R := by
        intro t ht
        rw [hα_ge t ht.1]
        have hβ_cont : ContinuousOn β (Set.Icc t₁ t₂) :=
          fun s hs ↦ (hβ_deriv s hs).continuousWithinAt
        have hβ_le34 : dist (β t) (α₀ t₁) ≤ 3 * r / 4 := by
          by_contra hgt
          push Not at hgt
          let S : Set ℝ := Set.Icc t₁ t₂ ∩ {s | 3 * r / 4 ≤ dist (β s) (α₀ t₁)}
          have hS_ne : S.Nonempty := ⟨t, ht, le_of_lt hgt⟩
          have hS_comp : IsCompact S :=
            isCompact_Icc.of_isClosed_subset
              (isClosed_Icc.inter_preimage hβ_cont.continuousOn_dist_const isClosed_Ici)
              Set.inter_subset_left
          obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
          have htstar_gt : t₁ < tstar := by
            rcases eq_or_lt_of_le htstar_mem.1.1 with rfl | hlt
            · exfalso
              have h0 : dist (β t₁) (α₀ t₁) = 0 := by rw [hβ_init, dist_self]
              linarith [htstar_mem.2]
            · exact hlt
          have hall_le : ∀ s ∈ Set.Icc t₁ tstar, dist (β s) (α₀ t₁) ≤ 3 * r / 4 := by
            intro s hs
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · by_contra hgt'
              push Not at hgt'
              have hivt := intermediate_value_Icc (le_of_lt htstar_gt)
                (f := fun u ↦ dist (β u) (α₀ t₁))
                (hβ_cont.mono (Set.Icc_subset_Icc_right htstar_mem.1.2) |>.dist continuousOn_const)
              have hmem_ivt : 3 * r / 4 ∈ Set.Icc (dist (β t₁) (α₀ t₁)) (dist (β tstar) (α₀ t₁)) :=
                ⟨by rw [hβ_init, dist_self]; linarith, le_of_lt hgt'⟩
              obtain ⟨u, hu_Icc, hu_eq⟩ := hivt hmem_ivt
              have hu_lt : u < tstar := by
                rcases eq_or_lt_of_le hu_Icc.2 with rfl | hlt'
                · linarith
                · exact hlt'
              have hu_S : u ∈ S := ⟨⟨hu_Icc.1, le_trans hu_Icc.2 htstar_mem.1.2⟩, le_of_eq hu_eq.symm⟩
              exact not_lt_of_ge (htstar_min hu_S) hu_lt
            · by_contra hgt'
              push Not at hgt'
              have hs_S : s ∈ S := ⟨⟨hs.1, le_trans hs.2 htstar_mem.1.2⟩, le_of_lt hgt'⟩
              exact not_lt_of_ge (htstar_min hs_S) hlt
          have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := β) (f' := fun s ↦ X.evalAt (β s)) (s := Set.Icc t₁ tstar) (C := (M : ℝ))
            (fun s hs ↦ (hβ_deriv s ⟨hs.1, le_trans hs.2 htstar_mem.1.2⟩).mono
              (Set.Icc_subset_Icc_right htstar_mem.1.2))
            (fun s hs ↦ hM_bound (β s) (hball_sub34 (hall_le s hs)))
            (convex_Icc t₁ tstar) ⟨le_rfl, le_of_lt htstar_gt⟩ ⟨le_of_lt htstar_gt, le_rfl⟩
          rw [hβ_init, ← dist_eq_norm] at hmvi
          have hle_h : tstar - t₁ ≤ h := by
            have : t₂ - t₁ = h := by dsimp [t₁, t₂]; push_cast; ring
            linarith [htstar_mem.1.2]
          have hbound : dist (β tstar) (α₀ t₁) ≤ r / 2 :=
            le_trans hmvi (le_trans (mul_le_mul_of_nonneg_left hle_h (NNReal.coe_nonneg M)) hMh)
          linarith [htstar_mem.2]
        exact hball_sub34 hβ_le34
      refine ⟨α, by rw [hα_le 0 ht₁_nn, hα₀0], hα_deriv_Icc, fun t ht ↦ ?_⟩
      by_cases hle : t ≤ t₁
      · rw [hα_le t hle]; exact hα₀_dist t ⟨ht.1, hle⟩
      · push Not at hle
        -- Apply `dist_le_of_approx_trajectories_ODE` on `[t₁, t₂]`
        have hgron := dist_le_of_approx_trajectories_ODE (v := fun _ p ↦ X.evalAt p)
          (s := fun _ ↦ Metric.closedBall (γ 0) R) (K := L)
          (ε₁ := 0) (ε₂ := 0) (δ := dist (α t₁) (γ t₁))
          (t₀ := t₁) (t₁ := t₂)
          (fun s _ ↦ hLip)
          ((fun s hs ↦ (hα_deriv_Icc s ⟨le_trans ht₁_nn hs.1, hs.2⟩).continuousWithinAt.mono
            (Set.Icc_subset_Icc_left ht₁_nn)))
          (fun s hs ↦ by
            have hd := (hα_deriv_Icc s ⟨le_trans ht₁_nn hs.1, le_of_lt hs.2⟩).mono
              (Set.Icc_subset_Icc_left ht₁_nn)
            simpa using hd)
          (fun s hs ↦ hα_in_ball s (Set.Ico_subset_Icc_self hs))
          (hcont_γ.continuousOn)
          (fun s _ ↦ by
            simpa using ((hdx s).prodMk (hdy s)).hasDerivWithinAt)
          (fun s hs ↦ by
            have := hR₀ ⟨s, ⟨le_trans ht₁_nn hs.1, le_trans (le_of_lt hs.2) ht₂_le_B⟩, rfl⟩
            exact Metric.closedBall_subset_closedBall (by dsimp [R]; linarith) this)
          le_rfl
          t ⟨le_of_lt hle, ht.2⟩
        simp only [gronwallBound, zero_add, zero_div, add_zero, mul_zero] at hgron
        have hdt1 : dist (α t₁) (γ t₁) ≤ dist q (γ 0) * Real.exp ((L : ℝ) * t₁) := by
          rw [hα_le t₁ le_rfl]; exact hα₀_dist t₁ ⟨ht₁_nn, le_rfl⟩
        calc dist (α t) (γ t) ≤ dist (α t₁) (γ t₁) * Real.exp ((L : ℝ) * (t - t₁)) := hgron
          _ ≤ (dist q (γ 0) * Real.exp ((L : ℝ) * t₁)) * Real.exp ((L : ℝ) * (t - t₁)) :=
            mul_le_mul_of_nonneg_right hdt1 (Real.exp_nonneg _)
          _ = dist q (γ 0) * Real.exp ((L : ℝ) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨α, hα0, hα_deriv, hα_dist⟩ := hstep N' le_rfl
  have hN'h : (N' : ℝ) * h = B := mul_div_cancel₀ B (ne_of_gt hN'_pos)
  rw [hN'h] at hα_deriv hα_dist
  exact ⟨α, hα0, hα_deriv, hα_dist, fun t ht ↦ le_trans (hα_dist t ht) (hq_exp t ht)⟩

end LogarithmicRigidity

/-! ## 3. Unified Period-Annulus Obstruction from a `C¹` Local First Integral -/

/-- Periodic extension of a `C¹` trajectory `α` on `[0, T]` with `α T = α 0` and
`α'(t) = X.evalAt (α t)` on `[0, T]`, yielding a genuine global `C¹` periodic orbit of `X`. -/
private lemma periodic_extension_of_closed_segment (X : PlanarPolyVF) {T : ℝ} (hT : 0 < T)
    {α : ℝ → ℝ × ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt α (X.evalAt (α t)) (Set.Icc 0 T) t)
    (hclosed : α T = α 0)
    (hmin : ∀ s ∈ Set.Ioo (0 : ℝ) T, α s ≠ α 0) :
    ∃ γ : ℝ → ℝ × ℝ, X.IsPeriodicOrbit T γ ∧ Set.range γ = α '' Set.Icc 0 T := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ α (t - (⌊t / T⌋ : ℤ) * T)
  have hmod_mem : ∀ t : ℝ, t - (⌊t / T⌋ : ℤ) * T ∈ Set.Ico (0 : ℝ) T := by
    intro t
    have hlo : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have hhi : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    constructor
    · have := mul_le_mul_of_nonneg_right hlo (le_of_lt hT)
      rw [div_mul_cancel₀ _ (ne_of_gt hT)] at this
      linarith
    · have := mul_lt_mul_of_pos_right hhi hT
      rw [div_mul_cancel₀ _ (ne_of_gt hT), add_mul, one_mul] at this
      linarith
  have hshift : ∀ t : ℝ, γ (t + T) = γ t := by
    intro t
    dsimp [γ]
    have hfl : ⌊(t + T) / T⌋ = ⌊t / T⌋ + 1 := by
      rw [add_div, div_self (ne_of_gt hT), Int.floor_add_one]
    rw [hfl]
    push_cast
    congr 1; ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (X.evalAt (γ t)) t := by
    intro t
    set k : ℤ := ⌊t / T⌋
    set s₀ : ℝ := t - (k : ℝ) * T
    have hs₀ : s₀ ∈ Set.Ico (0 : ℝ) T := hmod_mem t
    by_cases hs0 : s₀ = 0
    · -- At `t = k * T`, combine left derivative (from `α` near `T`) and right derivative (near `0`).
      have ht_eq : t = (k : ℝ) * T := sub_eq_zero.mp hs0
      have hγ_t : γ t = α 0 := by dsimp [γ]; rw [show t - (⌊t / T⌋ : ℝ) * T = s₀ from rfl, hs0]
      -- Right derivative on `[t, t + T / 2]`
      have hdR : HasDerivWithinAt γ (X.evalAt (γ t)) (Set.Ici t) t := by
        have hmaps : Set.MapsTo (fun u : ℝ ↦ u - (k : ℝ) * T) (Set.Icc t (t + T / 2)) (Set.Icc 0 T) := by
          intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h0_d : HasDerivWithinAt α (X.evalAt (α (t - (k : ℝ) * T))) (Set.Icc 0 T) (t - (k : ℝ) * T) := by
          rw [show t - (k : ℝ) * T = 0 by linarith]; exact hderiv 0 ⟨le_rfl, le_of_lt hT⟩
        have hcomp := h0_d.comp t
          ((hasDerivWithinAt_id t (Set.Icc t (t + T / 2))).sub_const ((k : ℝ) * T))
          hmaps
        simp only [mul_one] at hcomp
        have heq_on : Set.EqOn γ (fun u ↦ α (u - (k : ℝ) * T)) (Set.Icc t (t + T / 2)) := by
          intro u hu
          dsimp [γ]
          have hfl : ⌊u / T⌋ = k := by
            rw [Int.floor_eq_iff]
            exact ⟨(le_div_iff₀ hT).mpr (by linarith [hu.1]),
              (div_lt_iff₀ hT).mpr (by linarith [hu.2])⟩
          rw [hfl]
        have hd_icc : HasDerivWithinAt γ (X.evalAt (γ t)) (Set.Icc t (t + T / 2)) t := by
          rw [hγ_t]
          exact hcomp.congr heq_on (by rw [hγ_t, ht_eq, sub_self])
        have hmem : Set.Icc t (t + T / 2) ∈ nhdsWithin t (Set.Ici t) := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio (t + T / 2), isOpen_Iio, by linarith, fun u hu ↦ ⟨hu.2, le_of_lt hu.1⟩⟩
        exact hd_icc.mono_of_mem_nhdsWithin hmem
      -- Left derivative on `[t - T / 2, t]`
      have hdL : HasDerivWithinAt γ (X.evalAt (γ t)) (Set.Iic t) t := by
        have hmaps : Set.MapsTo (fun u : ℝ ↦ u - ((k - 1 : ℤ) : ℝ) * T)
            (Set.Icc (t - T / 2) t) (Set.Icc 0 T) := by
          intro u hu; push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hT_d : HasDerivWithinAt α (X.evalAt (α (t - ((k - 1 : ℤ) : ℝ) * T)))
            (Set.Icc 0 T) (t - ((k - 1 : ℤ) : ℝ) * T) := by
          rw [show t - ((k - 1 : ℤ) : ℝ) * T = T by push_cast; linarith]
          exact hderiv T ⟨le_of_lt hT, le_rfl⟩
        have hcomp := hT_d.comp t
          ((hasDerivWithinAt_id t (Set.Icc (t - T / 2) t)).sub_const (((k - 1 : ℤ) : ℝ) * T))
          hmaps
        simp only [mul_one] at hcomp
        have heq_on : Set.EqOn γ (fun u ↦ α (u - ((k - 1 : ℤ) : ℝ) * T))
            (Set.Icc (t - T / 2) t) := by
          intro u hu
          rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · rw [hγ_t]; push_cast; rw [show t - ((k : ℝ) - 1) * T = T by linarith, hclosed]
          · dsimp [γ]
            have hfl : ⌊u / T⌋ = k - 1 := by
              rw [Int.floor_eq_iff]
              push_cast
              exact ⟨(le_div_iff₀ hT).mpr (by linarith [hu.1]),
                (div_lt_iff₀ hT).mpr (by linarith)⟩
            rw [hfl]
        have hd_icc : HasDerivWithinAt γ (X.evalAt (γ t)) (Set.Icc (t - T / 2) t) t := by
          rw [hγ_t, ← hclosed]
          exact hcomp.congr heq_on (by
            rw [hγ_t]; push_cast; rw [show t - ((k : ℝ) - 1) * T = T by linarith, hclosed])
        have hmem : Set.Icc (t - T / 2) t ∈ nhdsWithin t (Set.Iic t) := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Ioi (t - T / 2), isOpen_Ioi, by linarith, fun u hu ↦ ⟨le_of_lt hu.1, hu.2⟩⟩
        exact hd_icc.mono_of_mem_nhdsWithin hmem
      have hunion := hdL.union hdR
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · -- Interior point `0 < s₀ < T`: `γ` agrees with `u ↦ α (u - k * T)` on a neighborhood of `t`.
      have hs_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 (Ne.symm hs0)
      have hnbhd : Set.Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) ∈ nhds t :=
        Ioo_mem_nhds (by linarith) (by linarith [hs₀.2])
      have hev : γ =ᶠ[nhds t] (fun u ↦ α (u - (k : ℝ) * T)) := by
        filter_upwards [hnbhd] with u hu
        dsimp [γ]
        have hfl : ⌊u / T⌋ = k := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [le_div_iff₀ hT]; exact le_of_lt hu.1
          · rw [div_lt_iff₀ hT]; exact hu.2
        rw [hfl]
      have hd_s0 : HasDerivAt α (X.evalAt (α s₀)) s₀ :=
        (hderiv s₀ ⟨le_of_lt hs_pos, le_of_lt hs₀.2⟩).hasDerivAt
          (Icc_mem_nhds hs_pos hs₀.2)
      have hd_comp : HasDerivAt (fun u ↦ α (u - (k : ℝ) * T)) (X.evalAt (α s₀)) t := by
        have hsub : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ) * T) 1 t := (hasDerivAt_id t).sub_const ((k : ℝ) * T)
        simpa [s₀] using hd_s0.comp t hsub
      have hγ_t : γ t = α s₀ := rfl
      rw [hγ_t]
      exact hd_comp.congr_of_eventuallyEq hev
  refine ⟨γ, ⟨hT, fun t ↦ (hasFDerivAt_fst.comp_hasDerivAt t (hγ_deriv t)),
    fun t ↦ (hasFDerivAt_snd.comp_hasDerivAt t (hγ_deriv t)), hshift, fun s hs ↦ ?_⟩, ?_⟩
  · have hfl : ⌊s / T⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg (le_of_lt hs.1) (le_of_lt hT), (div_lt_one hT).mpr hs.2⟩
    have hγs : γ s = α s := by dsimp [γ]; rw [hfl]; simp
    have hγ0 : γ 0 = α 0 := by dsimp [γ]; simp
    rw [hγs, hγ0]
    exact hmin s hs
  · ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t - (⌊t / T⌋ : ℤ) * T, Set.Ico_subset_Icc_self (hmod_mem t), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      by_cases hsT : s = T
      · subst hsT; refine ⟨0, ?_⟩; dsimp [γ]; simp [hclosed]
      · refine ⟨s, ?_⟩
        have hs_lt : s < T := lt_of_le_of_ne hs.2 hsT
        have hfl : ⌊s / T⌋ = 0 := Int.floor_eq_zero_iff.mpr
          ⟨div_nonneg hs.1 (le_of_lt hT), (div_lt_one hT).mpr hs_lt⟩
        dsimp [γ]; rw [hfl]; simp

/-- **Unified Period-Annulus Obstruction**: If a periodic orbit `γ` of `X` has an open
neighborhood `U` on which there is a `C¹` first integral `u` (`X(u) = 0` on `U`) with
`∇u(γ 0) ≠ (0, 0)`, then `γ` is NOT a limit cycle (nearby orbits on the normal section close
up as distinct periodic orbits inside any open neighborhood `W` of `γ`). -/
theorem not_isLimitCycle_of_local_first_integral (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hlim : X.IsLimitCycle T γ)
    (U : Set (ℝ × ℝ)) (hU_open : IsOpen U) (hγU : Set.range γ ⊆ U)
    (u ux uy : ℝ × ℝ → ℝ)
    (hu_fderiv : ∀ p ∈ U, HasFDerivAt u
      (ux p • ContinuousLinearMap.fst ℝ ℝ ℝ + uy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hux_cont : ContinuousOn ux U) (huy_cont : ContinuousOn uy U)
    (hfirst : ∀ p ∈ U, (X.evalAt p).1 * ux p + (X.evalAt p).2 * uy p = 0)
    (hgrad0 : ux (γ 0) ≠ 0 ∨ uy (γ 0) ≠ 0) : False := by
  rcases hlim with ⟨hper, W, hW_open, hγW, hisol⟩
  -- Shrink `U` to `U ∩ W` so every orbit in `U'` automatically lies in `W`.
  let U' : Set (ℝ × ℝ) := U ∩ W
  have hU'_open : IsOpen U' := hU_open.inter hW_open
  have hγU' : Set.range γ ⊆ U' := Set.subset_inter hγU hγW
  rcases hper with ⟨hT, hdx, hdy, hshift, hmin⟩
  have hper' : X.IsPeriodicOrbit T γ := ⟨hT, hdx, hdy, hshift, hmin⟩
  have hcont_γ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((hdx t).prodMk (hdy t)).continuousAt
  set p₀ : ℝ × ℝ := γ 0
  set v : ℝ × ℝ := (ux p₀, uy p₀)
  set w : ℝ × ℝ := X.evalAt p₀
  have hp₀U : p₀ ∈ U := hγU ⟨0, rfl⟩
  have hp₀U' : p₀ ∈ U' := hγU' ⟨0, rfl⟩
  have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    rcases hgrad0 with h | h <;> positivity
  have hw_ne : w ≠ (0, 0) := periodicOrbit_evalAt_ne_zero X hper' 0
  have hw_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    have hdisj : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (Prod.ext h.1 h.2)
    rcases hdisj with h | h <;> positivity
  have hvw : w.1 * v.1 + w.2 * v.2 = 0 := hfirst p₀ hp₀U
  -- 1. Normal section `σ(s) = p₀ + s • v`: `u ∘ σ` is strictly increasing on `[-δ₁, δ₁]`.
  let σ : ℝ → ℝ × ℝ := fun s ↦ (p₀.1 + s * v.1, p₀.2 + s * v.2)
  have hσ_cont : Continuous σ :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hσ0 : σ 0 = p₀ := by simp [σ]
  let duσ : ℝ → ℝ := fun s ↦ v.1 * ux (σ s) + v.2 * uy (σ s)
  have hduσ_cont : ContinuousAt duσ 0 := by
    have hux0 : ContinuousAt ux (σ 0) := hux_cont.continuousAt (hU_open.mem_nhds (by rwa [hσ0]))
    have huy0 : ContinuousAt uy (σ 0) := huy_cont.continuousAt (hU_open.mem_nhds (by rwa [hσ0]))
    exact (continuousAt_const.mul (hux0.comp hσ_cont.continuousAt)).add
      (continuousAt_const.mul (huy0.comp hσ_cont.continuousAt))
  have hduσ_pos0 : 0 < duσ 0 := by
    dsimp [duσ]; rw [hσ0]; dsimp [v]; nlinarith [hv_pos]
  have hnbhd_σ : {s : ℝ | σ s ∈ U' ∧ 0 < duσ s ∧ X.evalAt (σ s) ≠ (0, 0)} ∈ nhds (0 : ℝ) := by
    have h1 : {s : ℝ | σ s ∈ U'} ∈ nhds (0 : ℝ) :=
      hσ_cont.continuousAt (hU'_open.mem_nhds (by rwa [hσ0]))
    have h2 : {s : ℝ | 0 < duσ s} ∈ nhds (0 : ℝ) :=
      hduσ_cont (Ioi_mem_nhds hduσ_pos0)
    have h3 : {s : ℝ | X.evalAt (σ s) ≠ (0, 0)} ∈ nhds (0 : ℝ) := by
      have hcont_Xσ : Continuous (fun s ↦ X.evalAt (σ s)) := (continuous_evalAt X).comp hσ_cont
      exact hcont_Xσ.continuousAt (isOpen_ne.mem_nhds (by rwa [hσ0]))
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  rw [Metric.mem_nhds_iff] at hnbhd_σ
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hnbhd_σ
  set δ₁ : ℝ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hσ_Icc : ∀ s ∈ Set.Icc (-δ₁) δ₁, σ s ∈ U' ∧ 0 < duσ s ∧ X.evalAt (σ s) ≠ (0, 0) := by
    intro s hs
    apply hδ₀_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hδ₁_def : δ₁ = δ₀ / 2 := rfl
    constructor <;> linarith [hs.1, hs.2, hδ₁_def]
  have huσ_deriv : ∀ s ∈ Set.Icc (-δ₁) δ₁, HasDerivAt (fun r ↦ u (σ r)) (duσ s) s := by
    intro s hs
    have hσ_d : HasDerivAt σ v s := by
      simpa [σ] using ((hasDerivAt_id s).mul_const v.1 |>.const_add p₀.1).prodMk
        ((hasDerivAt_id s).mul_const v.2 |>.const_add p₀.2)
    have hf := (hu_fderiv (σ s) (hσ_Icc s hs).1.1).comp_hasDerivAt s hσ_d
    convert hf using 1
    simp [duσ, mul_comm]
  have huσ_strict : StrictMonoOn (fun s ↦ u (σ s)) (Set.Icc (-δ₁) δ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-δ₁) δ₁)
      (fun s hs ↦ (huσ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ∈ Set.Icc (-δ₁) δ₁ := interior_subset hs
    rw [(huσ_deriv s hs').deriv]
    exact (hσ_Icc s hs').2.1
  -- 2. Transverse crossing functional `g(p) = ⟨p - p₀, w⟩` near `t = T`.
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p₀.1) * w.1 + (p.2 - p₀.2) * w.2
  have hg_T : g (γ T) = 0 := by
    have hγT : γ T = p₀ := by simpa using hshift 0
    rw [hγT]; simp [g]
  have hgγ_deriv : HasDerivAt (fun t ↦ g (γ t)) (w.1 ^ 2 + w.2 ^ 2) T := by
    have hγT : γ T = p₀ := by simpa using hshift 0
    have hd1 : HasDerivAt (fun t ↦ ((γ t).1 - p₀.1) * w.1) (w.1 * w.1) T := by
      have h1 := ((hdx T).sub_const p₀.1).mul_const w.1
      rwa [hγT] at h1
    have hd2 : HasDerivAt (fun t ↦ ((γ t).2 - p₀.2) * w.2) (w.2 * w.2) T := by
      have h2 := ((hdy T).sub_const p₀.2).mul_const w.2
      rwa [hγT] at h2
    convert hd1.add hd2 using 1; ring
  -- Choose `δ_T ∈ (0, T / 4)` so `g(γ(T - δ_T)) < 0 < g(γ(T + δ_T))` and `γ` stays close to `p₀`.
  set C_v : ℝ := (|v.1| + |v.2|) / (v.1 ^ 2 + v.2 ^ 2)
  have hCv_pos : 0 < C_v := by
    have hnum : 0 < |v.1| + |v.2| := by
      rcases hgrad0 with h | h
      · linarith [abs_pos.mpr h, abs_nonneg v.2]
      · linarith [abs_pos.mpr h, abs_nonneg v.1]
    exact div_pos hnum hv_pos
  have hlim_g := hgγ_deriv.tendsto_slope_zero
  have hpos_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      0 < h⁻¹ • (g (γ (T + h)) - g (γ T)) :=
    hlim_g (Ioi_mem_nhds hw_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  obtain ⟨δ_g, hδg_pos, hδg_prop⟩ := hpos_ev
  have hcont_γT : ContinuousAt γ T := hcont_γ.continuousAt
  have hγ_near : {t : ℝ | dist (γ t) p₀ < δ₁ / (2 * C_v)} ∈ nhds T := by
    have hγT : γ T = p₀ := by simpa using hshift 0
    exact hcont_γT (Metric.ball_mem_nhds (by rwa [hγT]) (div_pos hδ₁_pos (by positivity)))
  rw [Metric.mem_nhds_iff] at hγ_near
  obtain ⟨δ_c, hδc_pos, hδc_sub⟩ := hγ_near
  set δ_T : ℝ := min (min (T / 4) (δ_g / 2)) (δ_c / 2)
  have hδT_pos : 0 < δ_T := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδT_lt_T4 : δ_T ≤ T / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hg_neg : g (γ (T - δ_T)) < 0 := by
    have h1 := hδg_prop (y := -δ_T) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδT_pos]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith))
      (neg_ne_zero.mpr (ne_of_gt hδT_pos))
    simp only [smul_eq_mul, hg_T, sub_zero, inv_neg] at h1
    rw [show T + -δ_T = T - δ_T by ring] at h1
    have hinv_pos : 0 < δ_T⁻¹ := inv_pos.mpr hδT_pos
    nlinarith
  have hg_pos : 0 < g (γ (T + δ_T)) := by
    have h1 := hδg_prop (y := δ_T) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδT_pos]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith))
      (ne_of_gt hδT_pos)
    simp only [smul_eq_mul, hg_T, sub_zero] at h1
    have hinv_pos : 0 < δ_T⁻¹ := inv_pos.mpr hδT_pos
    nlinarith
  have hγ_close_T : ∀ t ∈ Set.Icc (T - δ_T) (T + δ_T), dist (γ t) p₀ < δ₁ / (2 * C_v) := by
    intro t ht
    apply hδc_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δ_T ≤ δ_c / 2 := min_le_right _ _
    constructor <;> linarith [ht.1, ht.2]
  -- 3. Compact tube around `γ '' [0, T + δ_T]` inside `U'`.
  set B : ℝ := T + δ_T
  have hB_pos : 0 < B := by linarith
  have hcomp_γB : IsCompact (γ '' Set.Icc 0 B) := isCompact_Icc.image hcont_γ
  have hsub_γB : γ '' Set.Icc 0 B ⊆ U' := by
    rintro _ ⟨t, _, rfl⟩; exact hγU' ⟨t, rfl⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hcomp_γB.exists_thickening_subset_open hU'_open hsub_γB
  set r : ℝ := min r₀ (δ₁ / (2 * C_v))
  have hr_pos : 0 < r := lt_min hr₀_pos (div_pos hδ₁_pos (by positivity))
  -- 4. Local ODE flow stepping + Gronwall on `[0, B]`.
  obtain ⟨ε, L, hε_pos, hflow⟩ := exists_nearby_ode_solution X hB_pos hr_pos hdx hdy
  -- Choose `s ∈ (0, δ₁)` small enough for `dist (σ s) p₀ < ε` and sign preservation of `g`.
  set C_w : ℝ := |w.1| + |w.2| + 1
  have hCw_pos : 0 < C_w := by positivity
  set m_g : ℝ := min (-g (γ (T - δ_T))) (g (γ (T + δ_T)))
  have hmg_pos : 0 < m_g := lt_min (by linarith) hg_pos
  set η : ℝ := min (min (ε / 2) (r / 2)) (m_g / (2 * C_w * Real.exp ((L : ℝ) * B)))
  have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith))
    (div_pos hmg_pos (by positivity))
  set vnorm : ℝ := max |v.1| |v.2| + 1
  have hvnorm_pos : 0 < vnorm := by positivity
  set s : ℝ := min (δ₁ / 2) (η / vnorm)
  have hs_pos : 0 < s := lt_min (by linarith) (div_pos hη_pos hvnorm_pos)
  have hs_le : s ≤ δ₁ := le_trans (min_le_left _ _) (by linarith)
  have hdist_σs : dist (σ s) p₀ < η := by
    rw [Prod.dist_eq]
    have h1 : dist (σ s).1 p₀.1 = s * |v.1| := by
      simp [σ, Real.dist_eq, abs_mul, abs_of_pos hs_pos]
    have h2 : dist (σ s).2 p₀.2 = s * |v.2| := by
      simp [σ, Real.dist_eq, abs_mul, abs_of_pos hs_pos]
    rw [h1, h2, max_le_iff]
    have hs_η : s ≤ η / vnorm := min_le_right _ _
    have hlt1 : s * |v.1| < s * vnorm :=
      mul_lt_mul_of_pos_left (by dsimp [vnorm]; linarith [le_max_left |v.1| |v.2|]) hs_pos
    have hlt2 : s * |v.2| < s * vnorm :=
      mul_lt_mul_of_pos_left (by dsimp [vnorm]; linarith [le_max_right |v.1| |v.2|]) hs_pos
    have hle_η : s * vnorm ≤ η := (le_div_iff₀ hvnorm_pos).mp hs_η
    exact ⟨lt_of_lt_of_le hlt1 hle_η, lt_of_lt_of_le hlt2 hle_η⟩
  have hdist_ε : dist (σ s) p₀ < ε :=
    lt_of_lt_of_le hdist_σs (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by linarith)))
  obtain ⟨α, hα0, hα_deriv, hα_exp, hα_r2⟩ := hflow (σ s) hdist_ε
  have hα_in_U' : ∀ t ∈ Set.Icc (0 : ℝ) B, α t ∈ U' := by
    intro t ht
    apply hr₀_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨γ t, ⟨t, ht, rfl⟩, lt_of_le_of_lt (hα_r2 t ht) ?_⟩
    exact lt_of_lt_of_le (by linarith : r / 2 < r) (min_le_left _ _)
  -- 5. Sign change of `g ∘ α` on `[T - δ_T, T + δ_T]` and IVT crossing `T₁`.
  have hg_lip : ∀ p q : ℝ × ℝ, |g p - g q| ≤ C_w * dist p q := by
    intro p q
    have h1 : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have heq : g p - g q = (p.1 - q.1) * w.1 + (p.2 - q.2) * w.2 := by dsimp [g]; ring
    rw [heq]
    calc |(p.1 - q.1) * w.1 + (p.2 - q.2) * w.2|
        ≤ |(p.1 - q.1) * w.1| + |(p.2 - q.2) * w.2| := abs_add_le _ _
      _ = |p.1 - q.1| * |w.1| + |p.2 - q.2| * |w.2| := by rw [abs_mul, abs_mul]
      _ ≤ dist p q * |w.1| + dist p q * |w.2| := by
          gcongr
      _ ≤ (|w.1| + |w.2| + 1) * dist p q := by nlinarith [dist_nonneg (x := p) (y := q)]
  have hdist_g_bound : ∀ t ∈ Set.Icc (0 : ℝ) B, |g (α t) - g (γ t)| < m_g / 2 := by
    intro t ht
    have hexp_le : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * B) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg L))
    have hd_lt : dist (α t) (γ t) < η * Real.exp ((L : ℝ) * B) := by
      calc dist (α t) (γ t) ≤ dist (σ s) p₀ * Real.exp ((L : ℝ) * t) := hα_exp t ht
        _ ≤ dist (σ s) p₀ * Real.exp ((L : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hexp_le dist_nonneg
        _ < η * Real.exp ((L : ℝ) * B) :=
          mul_lt_mul_of_pos_right hdist_σs (Real.exp_pos _)
    have hη_le : η ≤ m_g / (2 * C_w * Real.exp ((L : ℝ) * B)) := min_le_right _ _
    have hprod : C_w * (η * Real.exp ((L : ℝ) * B)) ≤ m_g / 2 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * C_w * Real.exp ((L : ℝ) * B))).mp hη_le
      nlinarith
    calc |g (α t) - g (γ t)| ≤ C_w * dist (α t) (γ t) := hg_lip _ _
      _ < C_w * (η * Real.exp ((L : ℝ) * B)) := mul_lt_mul_of_pos_left hd_lt hCw_pos
      _ ≤ m_g / 2 := hprod
  have hgα_neg : g (α (T - δ_T)) < 0 := by
    have h1 := hdist_g_bound (T - δ_T) ⟨by linarith, by linarith⟩
    rw [abs_lt] at h1
    have h2 : m_g ≤ -g (γ (T - δ_T)) := min_le_left _ _
    linarith [h1.2]
  have hgα_pos : 0 < g (α (T + δ_T)) := by
    have h1 := hdist_g_bound (T + δ_T) ⟨by linarith, le_rfl⟩
    rw [abs_lt] at h1
    have h2 : m_g ≤ g (γ (T + δ_T)) := min_le_right _ _
    linarith [h1.1]
  have hgα_cont : ContinuousOn (fun t ↦ g (α t)) (Set.Icc (T - δ_T) (T + δ_T)) := by
    have hα_cont : ContinuousOn α (Set.Icc (T - δ_T) (T + δ_T)) :=
      fun t ht ↦ (hα_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousWithinAt.mono
        (Set.Icc_subset_Icc (by linarith) le_rfl)
    have hg_cont : Continuous g :=
      ((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)
    exact hg_cont.comp_continuousOn hα_cont
  obtain ⟨T₁, hT₁_Icc, hT₁_g0⟩ :=
    intermediate_value_Icc (by linarith : T - δ_T ≤ T + δ_T) hgα_cont
      ⟨le_of_lt hgα_neg, le_of_lt hgα_pos⟩
  have hT₁_pos : 0 < T₁ := by linarith [hT₁_Icc.1]
  have hT₁_le_B : T₁ ≤ B := hT₁_Icc.2
  -- 6. `g (α T₁) = 0` places `α T₁ = σ r₀` with `|r₀| ≤ δ₁`; constancy of `u` forces `r₀ = s`!
  set r₀_val : ℝ :=
    (((α T₁).1 - p₀.1) * v.1 + ((α T₁).2 - p₀.2) * v.2) / (v.1 ^ 2 + v.2 ^ 2)
  have hαT₁_eq_σ : α T₁ = σ r₀_val := by
    have hcross : ((α T₁).1 - p₀.1) * v.2 - ((α T₁).2 - p₀.2) * v.1 = 0 := by
      have hw1 : (((α T₁).1 - p₀.1) * v.2 - ((α T₁).2 - p₀.2) * v.1) * w.1 = 0 := by
        dsimp [g] at hT₁_g0
        linear_combination v.2 * hT₁_g0 - ((α T₁).2 - p₀.2) * hvw
      have hw2 : (((α T₁).1 - p₀.1) * v.2 - ((α T₁).2 - p₀.2) * v.1) * w.2 = 0 := by
        dsimp [g] at hT₁_g0
        linear_combination -v.1 * hT₁_g0 + ((α T₁).1 - p₀.1) * hvw
      have hdisj : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
        by_contra h; push Not at h; exact hw_ne (Prod.ext h.1 h.2)
      rcases hdisj with hw1' | hw2'
      · exact (mul_eq_zero.mp hw1).resolve_right hw1'
      · exact (mul_eq_zero.mp hw2).resolve_right hw2'
    ext
    · dsimp [σ, r₀_val]
      field_simp [ne_of_gt hv_pos]
      linear_combination -v.2 * hcross
    · dsimp [σ, r₀_val]
      field_simp [ne_of_gt hv_pos]
      linear_combination v.1 * hcross
  have hr₀_abs : |r₀_val| ≤ δ₁ := by
    have hdist_T₁ : dist (α T₁) p₀ < δ₁ / C_v := by
      calc dist (α T₁) p₀ ≤ dist (α T₁) (γ T₁) + dist (γ T₁) p₀ := dist_triangle _ _ _
        _ ≤ r / 2 + dist (γ T₁) p₀ := by linarith [hα_r2 T₁ ⟨le_of_lt hT₁_pos, hT₁_le_B⟩]
        _ < δ₁ / (2 * C_v) + δ₁ / (2 * C_v) := by
          have hr_le : r / 2 ≤ δ₁ / (4 * C_v) := by
            have := min_le_right r₀ (δ₁ / (2 * C_v)); linarith
          have := hγ_close_T T₁ hT₁_Icc
          linarith
        _ = δ₁ / C_v := by ring
    have h1 : |(α T₁).1 - p₀.1| ≤ dist (α T₁) p₀ := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |(α T₁).2 - p₀.2| ≤ dist (α T₁) p₀ := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    dsimp [r₀_val]
    rw [abs_div, abs_of_pos hv_pos]
    calc |((α T₁).1 - p₀.1) * v.1 + ((α T₁).2 - p₀.2) * v.2| / (v.1 ^ 2 + v.2 ^ 2)
        ≤ (|(α T₁).1 - p₀.1| * |v.1| + |(α T₁).2 - p₀.2| * |v.2|) / (v.1 ^ 2 + v.2 ^ 2) := by
          gcongr
          calc |((α T₁).1 - p₀.1) * v.1 + ((α T₁).2 - p₀.2) * v.2|
              ≤ |((α T₁).1 - p₀.1) * v.1| + |((α T₁).2 - p₀.2) * v.2| := abs_add_le _ _
            _ = |(α T₁).1 - p₀.1| * |v.1| + |(α T₁).2 - p₀.2| * |v.2| := by rw [abs_mul, abs_mul]
      _ ≤ (dist (α T₁) p₀ * |v.1| + dist (α T₁) p₀ * |v.2|) / (v.1 ^ 2 + v.2 ^ 2) := by
          gcongr
      _ = dist (α T₁) p₀ * C_v := by dsimp [C_v]; ring
      _ ≤ (δ₁ / C_v) * C_v := mul_le_mul_of_nonneg_right (le_of_lt hdist_T₁) (le_of_lt hCv_pos)
      _ = δ₁ := div_mul_cancel₀ _ (ne_of_gt hCv_pos)
  have huα_const : u (α T₁) = u (α 0) := by
    have hdu : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
        HasDerivWithinAt (fun τ ↦ u (α τ)) 0 (Set.Icc 0 T₁) t := by
      intro t ht
      have hαU : α t ∈ U := (hα_in_U' t ⟨ht.1, le_trans ht.2 hT₁_le_B⟩).1
      have hd := (hu_fderiv (α t) hαU).comp_hasDerivWithinAt t
        ((hα_deriv t ⟨ht.1, le_trans ht.2 hT₁_le_B⟩).mono (Set.Icc_subset_Icc_right hT₁_le_B))
      convert hd using 1
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      linarith [hfirst (α t) hαU]
    exact is_const_of_derivWithin_eq_zero (convex_Icc 0 T₁)
      (fun t ht ↦ (hdu t ht).continuousWithinAt)
      (fun t ht ↦ (hdu t (interior_subset ht)).derivWithin
        (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds (by
          rw [interior_Icc] at ht; exact ht.1) (by rw [interior_Icc] at ht; exact ht.2))))
      ⟨le_of_lt hT₁_pos, le_rfl⟩ ⟨le_rfl, le_of_lt hT₁_pos⟩
  rw [hαT₁_eq_σ, hα0] at huα_const
  have hr₀_eq_s : r₀_val = s :=
    huσ_strict.injOn (abs_le.mp hr₀_abs) ⟨by linarith, hs_le⟩ huα_const
  have hα_closed : α T₁ = α 0 := by rw [hαT₁_eq_σ, hr₀_eq_s, hα0]
  -- 7. Extract minimal positive period `T_min ∈ (0, T₁]` and extend `α` to a periodic orbit in `W`.
  have hα'_0_ne : X.evalAt (α 0) ≠ (0, 0) := by
    rw [hα0]; exact (hσ_Icc s ⟨by linarith, hs_le⟩).2.2
  have hex_pos_lb : ∃ c > 0, ∀ t ∈ Set.Ioo (0 : ℝ) c, α t ≠ α 0 := by
    have hd0 := hα_deriv 0 ⟨le_rfl, le_of_lt hB_pos⟩
    have htend := hd0.tendsto_slope_zero_right
    have hev := htend (isOpen_ne.mem_nhds hα'_0_ne)
    rw [Metric.eventually_nhdsWithin_iff] at hev
    obtain ⟨c, hc_pos, hc_prop⟩ := hev
    refine ⟨min c B, lt_min hc_pos hB_pos, fun t ht hEq ↦ ?_⟩
    have ht_lt_c : t < c := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_le_B : t ≤ B := le_trans (le_of_lt ht.2) (min_le_right _ _)
    have h1 := hc_prop (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht_lt_c)
      ⟨ht.1, ht_le_B⟩
    simp only [Set.mem_ofPred_eq, zero_add, hEq, sub_self, smul_zero, ne_eq,
      not_true_eq_false] at h1
  obtain ⟨c_lb, hc_lb_pos, hc_lb_ne⟩ := hex_pos_lb
  let P_ret : Set ℝ := Set.Icc (min c_lb T₁) T₁ ∩ {t | α t = α 0}
  have hP_ne : P_ret.Nonempty := ⟨T₁, ⟨min_le_right _ _, le_rfl⟩, hα_closed⟩
  have hα_cont_T₁ : ContinuousOn α (Set.Icc (min c_lb T₁) T₁) :=
    fun t ht ↦ (hα_deriv t ⟨le_trans (le_min (le_of_lt hc_lb_pos) (le_of_lt hT₁_pos)) ht.1,
      le_trans ht.2 hT₁_le_B⟩).continuousWithinAt.mono
      (Set.Icc_subset_Icc (le_min (le_of_lt hc_lb_pos) (le_of_lt hT₁_pos)) hT₁_le_B)
  have hP_comp : IsCompact P_ret :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter_preimage hα_cont_T₁ isClosed_singleton)
      Set.inter_subset_left
  obtain ⟨T_min, hTmin_mem, hTmin_le⟩ := hP_comp.exists_isMinOn hP_ne continuousOn_id
  have hTmin_pos : 0 < T_min :=
    lt_of_lt_of_le (lt_min hc_lb_pos hT₁_pos) hTmin_mem.1.1
  have hTmin_le_B : T_min ≤ B := le_trans hTmin_mem.1.2 hT₁_le_B
  have hTmin_min : ∀ t ∈ Set.Ioo (0 : ℝ) T_min, α t ≠ α 0 := by
    intro t ht hEq
    by_cases hlt : t < c_lb
    · exact hc_lb_ne t ⟨ht.1, hlt⟩ hEq
    · push Not at hlt
      have ht_P : t ∈ P_ret := ⟨⟨le_trans (min_le_left _ _) hlt,
        le_trans (le_of_lt ht.2) hTmin_mem.1.2⟩, hEq⟩
      exact not_lt_of_ge (hTmin_le ht_P) ht.2
  obtain ⟨α_per, hαper_orb, hαper_range⟩ := periodic_extension_of_closed_segment X hTmin_pos
    (fun t ht ↦ (hα_deriv t ⟨ht.1, le_trans ht.2 hTmin_le_B⟩).mono
      (Set.Icc_subset_Icc_right hTmin_le_B))
    hTmin_mem.2 hTmin_min
  have hαper_W : Set.range α_per ⊆ W := by
    rw [hαper_range]
    rintro _ ⟨t, ht, rfl⟩
    exact (hα_in_U' t ⟨ht.1, le_trans ht.2 hTmin_le_B⟩).2
  have hrange_eq : Set.range α_per = Set.range γ := hisol T_min α_per hαper_orb hαper_W
  -- `σ s = α 0 ∈ Set.range α_per = Set.range γ` implies `u (σ s) = u (p₀) = u (σ 0)`!
  have hσs_mem : σ s ∈ Set.range γ := by
    rw [← hrange_eq, hαper_range]
    exact ⟨0, ⟨le_rfl, le_of_lt hTmin_pos⟩, hα0⟩
  obtain ⟨t_γ, ht_γ⟩ := hσs_mem
  have hu_γ_const : u (γ t_γ) = u (γ 0) := by
    have hdu_γ : ∀ t : ℝ, HasDerivAt (fun τ ↦ u (γ τ)) 0 t := by
      intro t
      have hd := (hu_fderiv (γ t) (hγU ⟨t, rfl⟩)).comp_hasDerivAt t ((hdx t).prodMk (hdy t))
      convert hd using 1
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      linarith [hfirst (γ t) (hγU ⟨t, rfl⟩)]
    exact is_const_of_deriv_eq_zero (fun t ↦ (hdu_γ t).differentiableAt)
      (fun t ↦ (hdu_γ t).deriv) t_γ 0
  rw [ht_γ] at hu_γ_const
  have hu_eq : u (σ s) = u (σ 0) := by rw [hσ0]; exact hu_γ_const
  exact ne_of_gt (huσ_strict ⟨by linarith, by linarith⟩ ⟨by linarith, hs_le⟩ hs_pos) hu_eq.symm

/-! ## 4. Proposition 4.1: No Purely Real Logarithmic Limit Cycle & Degree Bound -/

/-- Cofactor identity for each factor `fR i` of a real logarithmic vector field. -/
private lemma real_log_factor_invariant {k : ℕ} (X : PlanarPolyVF)
    (hR : MvPolynomial (Fin 2) ℝ) (μ : Fin k → ℝ) (fR : Fin k → MvPolynomial (Fin 2) ℝ)
    (hQ : X.Q = hR * ∑ j : Fin k, MvPolynomial.C (μ j) *
      (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 0 (fR j))
    (hP : -X.P = hR * ∑ j : Fin k, MvPolynomial.C (μ j) *
      (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 1 (fR j))
    (i : Fin k) :
    ∃ K : MvPolynomial (Fin 2) ℝ,
      X.P * MvPolynomial.pderiv 0 (fR i) + X.Q * MvPolynomial.pderiv 1 (fR i) = K * fR i := by
  classical
  have hP' : X.P = -(hR * ∑ j : Fin k, MvPolynomial.C (μ j) *
      (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 1 (fR j)) :=
    neg_eq_iff_eq_neg.mp hP
  refine ⟨hR * ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (μ j) *
      (∏ l ∈ (Finset.univ.erase j).erase i, fR l) *
      (MvPolynomial.pderiv 0 (fR j) * MvPolynomial.pderiv 1 (fR i) -
       MvPolynomial.pderiv 1 (fR j) * MvPolynomial.pderiv 0 (fR i)), ?_⟩
  rw [hP', hQ]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hcancel :
      -(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 1 (fR i))) * MvPolynomial.pderiv 0 (fR i) +
      (hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 0 (fR i))) * MvPolynomial.pderiv 1 (fR i) = 0 := by ring
  have hsplit :
      -(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 1 (fR i) +
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (μ j) *
          (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 1 (fR j))) *
          MvPolynomial.pderiv 0 (fR i) +
      hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 0 (fR i) +
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (μ j) *
          (∏ l ∈ Finset.univ.erase j, fR l) * MvPolynomial.pderiv 0 (fR j)) *
          MvPolynomial.pderiv 1 (fR i) =
      hR * ∑ j ∈ Finset.univ.erase i,
        MvPolynomial.C (μ j) * (∏ l ∈ Finset.univ.erase j, fR l) *
          (MvPolynomial.pderiv 0 (fR j) * MvPolynomial.pderiv 1 (fR i) -
           MvPolynomial.pderiv 1 (fR j) * MvPolynomial.pderiv 0 (fR i)) := by
    simp only [mul_add, add_mul, neg_add, neg_mul, Finset.mul_sum, Finset.sum_mul]
    have h0 : -(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 1 (fR i)) * MvPolynomial.pderiv 0 (fR i)) +
        hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
          MvPolynomial.pderiv 0 (fR i)) * MvPolynomial.pderiv 1 (fR i) = 0 := by ring
    calc -(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
            MvPolynomial.pderiv 1 (fR i)) * MvPolynomial.pderiv 0 (fR i)) +
          -(∑ x ∈ Finset.univ.erase i, hR * (MvPolynomial.C (μ x) *
            (∏ l ∈ Finset.univ.erase x, fR l) * MvPolynomial.pderiv 1 (fR x)) *
            MvPolynomial.pderiv 0 (fR i)) +
          (hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
            MvPolynomial.pderiv 0 (fR i)) * MvPolynomial.pderiv 1 (fR i) +
          ∑ x ∈ Finset.univ.erase i, hR * (MvPolynomial.C (μ x) *
            (∏ l ∈ Finset.univ.erase x, fR l) * MvPolynomial.pderiv 0 (fR x)) *
            MvPolynomial.pderiv 1 (fR i))
        = (-(hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
            MvPolynomial.pderiv 1 (fR i)) * MvPolynomial.pderiv 0 (fR i)) +
          hR * (MvPolynomial.C (μ i) * (∏ l ∈ Finset.univ.erase i, fR l) *
            MvPolynomial.pderiv 0 (fR i)) * MvPolynomial.pderiv 1 (fR i)) +
          ∑ x ∈ Finset.univ.erase i,
            (-(hR * (MvPolynomial.C (μ x) * (∏ l ∈ Finset.univ.erase x, fR l) *
              MvPolynomial.pderiv 1 (fR x)) * MvPolynomial.pderiv 0 (fR i)) +
            hR * (MvPolynomial.C (μ x) * (∏ l ∈ Finset.univ.erase x, fR l) *
              MvPolynomial.pderiv 0 (fR x)) * MvPolynomial.pderiv 1 (fR i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
      _ = ∑ x ∈ Finset.univ.erase i, hR * (MvPolynomial.C (μ x) *
            (∏ l ∈ Finset.univ.erase x, fR l) *
            (MvPolynomial.pderiv 0 (fR x) * MvPolynomial.pderiv 1 (fR i) -
             MvPolynomial.pderiv 1 (fR x) * MvPolynomial.pderiv 0 (fR i))) := by
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsplit, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩
  rw [← Finset.mul_prod_erase _ _ hij]
  ring

/-- Along a `C¹` orbit `γ` of `X`, any invariant polynomial `f` (`P f_x + Q f_y = K f`)
that vanishes at one point `γ t₀` vanishes identically along `γ`. -/
private lemma invariant_poly_zero_along_orbit (X : PlanarPolyVF) {γ : ℝ → ℝ × ℝ}
    (hdx : ∀ t, HasDerivAt (fun s ↦ (γ s).1) (X.evalAt (γ t)).1 t)
    (hdy : ∀ t, HasDerivAt (fun s ↦ (γ s).2) (X.evalAt (γ t)).2 t)
    (f K : MvPolynomial (Fin 2) ℝ)
    (hcof : X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f = K * f)
    {t₀ : ℝ} (h0 : MvPolynomial.eval ![(γ t₀).1, (γ t₀).2] f = 0) :
    ∀ t : ℝ, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0 := by
  have hcont_γ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ ((hdx t).prodMk (hdy t)).continuousAt
  let k : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(γ t).1, (γ t).2] K
  have hk_cont : Continuous k := (continuous_mvPoly_eval K).comp hcont_γ
  let g : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![(γ t).1, (γ t).2] f
  let F : ℝ → ℝ := fun t ↦ g t * Real.exp (-(∫ s in t₀..t, k s))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hg : HasDerivAt g (k t * g t) t := by
      have hd := hasDerivAt_mvPoly_comp f (hdx t) (hdy t)
      have hev := congr_arg (MvPolynomial.eval ![(γ t).1, (γ t).2]) hcof
      simp only [map_add, map_mul] at hev
      convert hd using 1
      dsimp [k, g, PlanarPolyVF.evalAt]
      exact hev.symm
    have hint : HasDerivAt (fun τ ↦ ∫ s in t₀..τ, k s) (k t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hk_cont.intervalIntegrable _ _)
        (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-(∫ s in t₀..τ, k s)))
        (Real.exp (-(∫ s in t₀..t, k s)) * (-k t)) t :=
      (hint.neg).exp
    convert hg.mul hexp using 1; ring
  intro t
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hF_deriv τ).differentiableAt)
    (fun τ ↦ (hF_deriv τ).deriv) t t₀
  dsimp [F, g] at hconst
  rw [h0, zero_mul] at hconst
  exact (mul_eq_zero.mp hconst).resolve_right (ne_of_gt (Real.exp_pos _))

/-- **Proposition 4.1 (Core Obstruction)**: If a real planar polynomial vector field `X`
induces a saturated logarithmic foliation `ω` with respect to a reduced curve `F = ∏ F_i`
whose irreducible factors `F_i` are all real up to scalar, then `X` has NO limit cycle. -/
theorem prop_4_1_no_purely_real_logarithmic_limit_cycle {m m' k : ℕ}
    (X : PlanarPolyVF) (ω : HomogOneForm m')
    (hind : X.InducesSaturatedFoliation m m' ω)
    (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_sqf : Squarefree (∏ i : Fin k, F_i i))
    (h_log : ω.IsLogarithmic k F_i d_i)
    (h_all_real : ∀ i, IsRealUpToScalar (F_i i))
    (T : ℝ) (γ : ℝ → ℝ × ℝ) (hlim : X.IsLimitCycle T γ) : False := by
  classical
  -- Rescale each `F_i` by its nonzero scalar `c_i` so `conjPoly3 (F'_i) = F'_i`.
  choose c hc_ne hc_real using h_all_real
  let F' : Fin k → MvPolynomial (Fin 3) ℂ := fun i ↦ MvPolynomial.C (c i) * F_i i
  have hF'_irred : ∀ i, Irreducible (F' i) := fun i ↦ by
    have hu : IsUnit (MvPolynomial.C (c i) : MvPolynomial (Fin 3) ℂ) :=
      (isUnit_iff_ne_zero.mpr (hc_ne i)).map MvPolynomial.C
    exact Associated.irreducible ⟨hu.unit, by simp [F', mul_comm]⟩ (h_irred i)
  have hF'_hom : ∀ i, (F' i).IsHomogeneous (d_i i) := fun i ↦ by
    simpa [F'] using (MvPolynomial.isHomogeneous_C (Fin 3) (c i)).mul (h_hom i)
  have hF'_sqf : Squarefree (∏ i : Fin k, F' i) := by
    have hprod : ∏ i : Fin k, F' i =
        MvPolynomial.C (∏ i : Fin k, c i) * ∏ i : Fin k, F_i i := by
      simp only [F', Finset.prod_mul_distrib, map_prod]
    rw [hprod]
    have hu : IsUnit (MvPolynomial.C (∏ i : Fin k, c i) : MvPolynomial (Fin 3) ℂ) :=
      (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc_ne i)).map MvPolynomial.C
    intro x hx
    exact h_sqf x (hu.dvd_mul_left.mp hx)
  have hF'_log : ω.IsLogarithmic k F' d_i := by
    rcases h_log with ⟨lam, hlam_ne, hsum, hA, hB, hC⟩
    set Cprod : ℂ := ∏ i : Fin k, c i
    have hCprod_ne : Cprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc_ne i
    refine ⟨fun i ↦ Cprod⁻¹ * lam i, fun i ↦ mul_ne_zero (inv_ne_zero hCprod_ne) (hlam_ne i),
      ?_, ?_, ?_, ?_⟩
    · simp_rw [mul_assoc, ← Finset.mul_sum, hsum, mul_zero]
    · rw [hA]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpd : MvPolynomial.pderiv 0 (F' i) = MvPolynomial.C (c i) * MvPolynomial.pderiv 0 (F_i i) := by
        dsimp [F']; rw [MvPolynomial.pderiv_C_mul]
      have hpr : ∏ j ∈ Finset.univ.erase i, F' j =
          MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j := by
        simp only [F', Finset.prod_mul_distrib, map_prod]
      rw [hpd, hpr]
      have hc_eq : Cprod⁻¹ * (∏ j ∈ Finset.univ.erase i, c j) * c i = 1 := by
        rw [mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, c j),
          Finset.mul_prod_erase _ _ (Finset.mem_univ i), inv_mul_cancel₀ hCprod_ne]
      calc MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) * MvPolynomial.pderiv 0 (F_i i)
          = MvPolynomial.C (1 : ℂ) * MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) *
              MvPolynomial.pderiv 0 (F_i i) := by rw [map_one, one_mul]
        _ = MvPolynomial.C (Cprod⁻¹ * lam i) *
              (MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j) *
              (MvPolynomial.C (c i) * MvPolynomial.pderiv 0 (F_i i)) := by
            rw [← hc_eq, map_mul, map_mul, map_mul]; ring
    · rw [hB]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpd : MvPolynomial.pderiv 1 (F' i) = MvPolynomial.C (c i) * MvPolynomial.pderiv 1 (F_i i) := by
        dsimp [F']; rw [MvPolynomial.pderiv_C_mul]
      have hpr : ∏ j ∈ Finset.univ.erase i, F' j =
          MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j := by
        simp only [F', Finset.prod_mul_distrib, map_prod]
      rw [hpd, hpr]
      have hc_eq : Cprod⁻¹ * (∏ j ∈ Finset.univ.erase i, c j) * c i = 1 := by
        rw [mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, c j),
          Finset.mul_prod_erase _ _ (Finset.mem_univ i), inv_mul_cancel₀ hCprod_ne]
      calc MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) * MvPolynomial.pderiv 1 (F_i i)
          = MvPolynomial.C (1 : ℂ) * MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) *
              MvPolynomial.pderiv 1 (F_i i) := by rw [map_one, one_mul]
        _ = MvPolynomial.C (Cprod⁻¹ * lam i) *
              (MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j) *
              (MvPolynomial.C (c i) * MvPolynomial.pderiv 1 (F_i i)) := by
            rw [← hc_eq, map_mul, map_mul, map_mul]; ring
    · rw [hC]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpd : MvPolynomial.pderiv 2 (F' i) = MvPolynomial.C (c i) * MvPolynomial.pderiv 2 (F_i i) := by
        dsimp [F']; rw [MvPolynomial.pderiv_C_mul]
      have hpr : ∏ j ∈ Finset.univ.erase i, F' j =
          MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j := by
        simp only [F', Finset.prod_mul_distrib, map_prod]
      rw [hpd, hpr]
      have hc_eq : Cprod⁻¹ * (∏ j ∈ Finset.univ.erase i, c j) * c i = 1 := by
        rw [mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, c j),
          Finset.mul_prod_erase _ _ (Finset.mem_univ i), inv_mul_cancel₀ hCprod_ne]
      calc MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) * MvPolynomial.pderiv 2 (F_i i)
          = MvPolynomial.C (1 : ℂ) * MvPolynomial.C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) *
              MvPolynomial.pderiv 2 (F_i i) := by rw [map_one, one_mul]
        _ = MvPolynomial.C (Cprod⁻¹ * lam i) *
              (MvPolynomial.C (∏ j ∈ Finset.univ.erase i, c j) * ∏ j ∈ Finset.univ.erase i, F_i j) *
              (MvPolynomial.C (c i) * MvPolynomial.pderiv 2 (F_i i)) := by
            rw [← hc_eq, map_mul, map_mul, map_mul]; ring
  obtain ⟨hR, μ, fR, hμ_ne, _, hQ_eq, hP_eq⟩ :=
    real_logarithmic_affine_identity X ω hind F' d_i hF'_irred hF'_hom h_deg_pos hF'_sqf hF'_log
      hc_real
  -- Along `γ`, `(X.evalAt (γ t)) ≠ (0, 0)`, so `hR (γ t) ≠ 0` and at most one `fR i` vanishes on `γ`.
  have hper := hlim.1
  have hX_ne : ∀ t, X.evalAt (γ t) ≠ (0, 0) := periodicOrbit_evalAt_ne_zero X hper
  have hhR_ne : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] hR ≠ 0 := by
    intro t h0
    apply hX_ne t
    ext
    · dsimp [PlanarPolyVF.evalAt]
      have h1 := congr_arg (MvPolynomial.eval ![(γ t).1, (γ t).2]) hP_eq
      simp only [map_neg, map_mul, h0, zero_mul, neg_eq_zero] at h1
      exact h1
    · dsimp [PlanarPolyVF.evalAt]
      have h1 := congr_arg (MvPolynomial.eval ![(γ t).1, (γ t).2]) hQ_eq
      simp only [map_mul, h0, zero_mul] at h1
      exact h1
  have hfR_inv : ∀ i : Fin k, (∃ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (fR i) = 0) →
      ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (fR i) = 0 := by
    rintro i ⟨t₀, ht₀⟩
    obtain ⟨Ki, hKi⟩ := real_log_factor_invariant X hR μ fR hQ_eq hP_eq i
    exact invariant_poly_zero_along_orbit X hper.2.1 hper.2.2.1 (fR i) Ki hKi ht₀
  by_cases hex : ∃ i : Fin k, ∃ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (fR i) = 0
  · -- Case 2: Some `fR i₀` vanishes identically along `γ`, and all `fR j` (`j ≠ i₀`) are nonzero on `γ`.
    obtain ⟨i₀, hi₀_ex⟩ := hex
    have hi₀_zero : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (fR i₀) = 0 := hfR_inv i₀ hi₀_ex
    have hother_ne : ∀ j ∈ Finset.univ.erase i₀, ∀ t,
        MvPolynomial.eval ![(γ t).1, (γ t).2] (fR j) ≠ 0 := by
      intro j hj t h0
      have hj_zero := hfR_inv j ⟨t, h0⟩ 0
      have hi₀_0 := hi₀_zero 0
      have hne_ji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      apply hX_ne 0
      have hterm0 : ∀ (r : Fin 2) (l : Fin k),
          MvPolynomial.eval ![(γ 0).1, (γ 0).2]
            (MvPolynomial.C (μ l) * (∏ m ∈ Finset.univ.erase l, fR m) *
              MvPolynomial.pderiv r (fR l)) = 0 := by
        intro r l
        simp only [map_mul, map_prod]
        by_cases hli : l = i₀
        · have hj_mem : j ∈ Finset.univ.erase l :=
            Finset.mem_erase.mpr ⟨hli ▸ hne_ji, Finset.mem_univ j⟩
          rw [Finset.prod_eq_zero hj_mem hj_zero, mul_zero, zero_mul]
        · have hi_mem : i₀ ∈ Finset.univ.erase l :=
            Finset.mem_erase.mpr ⟨Ne.symm hli, Finset.mem_univ i₀⟩
          rw [Finset.prod_eq_zero hi_mem hi₀_0, mul_zero, zero_mul]
      ext
      · dsimp [PlanarPolyVF.evalAt]
        have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hP_eq
        rw [map_neg, map_mul, map_sum, Finset.sum_eq_zero (fun l _ ↦ hterm0 1 l), mul_zero, neg_eq_zero] at h1
        exact h1
      · dsimp [PlanarPolyVF.evalAt]
        have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hQ_eq
        rw [map_mul, map_sum, Finset.sum_eq_zero (fun l _ ↦ hterm0 0 l), mul_zero] at h1
        exact h1
    -- Open neighborhood `U = {p | ∀ j ≠ i₀, fR j p ≠ 0}`.
    let s := Finset.univ.erase i₀
    let U : Set (ℝ × ℝ) := ⋂ j ∈ s, {p : ℝ × ℝ | MvPolynomial.eval ![p.1, p.2] (fR j) ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun j _ ↦ isOpen_ne.preimage (continuous_mvPoly_eval (fR j))
    have hγU : Set.range γ ⊆ U := by
      rintro _ ⟨t, rfl⟩
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
      exact fun j hj ↦ hother_ne j hj t
    -- Define `u(p) = fR i₀(p) * ∏_{j ≠ i₀} |fR j(p)|^{μ j / μ i₀}` on `U`!
    let P_prod : ℝ × ℝ → ℝ := fun p ↦
      ∏ j ∈ s, |MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀)
    let u : ℝ × ℝ → ℝ := fun p ↦ MvPolynomial.eval ![p.1, p.2] (fR i₀) * P_prod p
    let ux : ℝ × ℝ → ℝ := fun p ↦
      P_prod p * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i₀)) +
        MvPolynomial.eval ![p.1, p.2] (fR i₀) *
          ∑ j ∈ s, (μ j / μ i₀) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j))
    let uy : ℝ × ℝ → ℝ := fun p ↦
      P_prod p * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i₀)) +
        MvPolynomial.eval ![p.1, p.2] (fR i₀) *
          ∑ j ∈ s, (μ j / μ i₀) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j))
    have hP_pos : ∀ p ∈ U, 0 < P_prod p := fun p hp ↦
      Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos (abs_pos.mpr (by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj)) _
    have hP_cont : ContinuousOn P_prod U := by
      refine continuousOn_finsetProd s fun j hj ↦ ?_
      refine ContinuousOn.rpow_const ((continuous_mvPoly_eval (fR j)).abs.continuousOn) fun p hp ↦ ?_
      left; exact ne_of_gt (abs_pos.mpr (by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj))
    have hux_cont : ContinuousOn ux U := by
      refine hP_cont.mul ((continuous_mvPoly_eval _).continuousOn.add
        ((continuous_mvPoly_eval _).continuousOn.mul (continuousOn_finsetSum s fun j hj ↦ ?_)))
      exact (continuousOn_const.mul (continuous_mvPoly_eval _).continuousOn).div
        (continuous_mvPoly_eval _).continuousOn (fun p hp ↦ by
          simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj)
    have huy_cont : ContinuousOn uy U := by
      refine hP_cont.mul ((continuous_mvPoly_eval _).continuousOn.add
        ((continuous_mvPoly_eval _).continuousOn.mul (continuousOn_finsetSum s fun j hj ↦ ?_)))
      exact (continuousOn_const.mul (continuous_mvPoly_eval _).continuousOn).div
        (continuous_mvPoly_eval _).continuousOn (fun p hp ↦ by
          simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj)
    -- Compute `HasFDerivAt u` on `U` using logarithmic differentiation of each `|fR j|^{μ j / μ i₀}`!
    have hpow_fderiv : ∀ j ∈ s, ∀ p ∈ U,
        HasFDerivAt (fun q : ℝ × ℝ ↦ |MvPolynomial.eval ![q.1, q.2] (fR j)| ^ (μ j / μ i₀))
          (((|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀)) * (μ j / μ i₀) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) •
            (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
             MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) •
              ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      intro j hj p hp
      have hne : MvPolynomial.eval ![p.1, p.2] (fR j) ≠ 0 := by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj
      have hfd_f := hasFDerivAt_mvPoly_eval (fR j) p
      have hhd_rpow : HasDerivAt (fun x : ℝ ↦ |x| ^ (μ j / μ i₀))
          (|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀) * (μ j / μ i₀) /
            MvPolynomial.eval ![p.1, p.2] (fR j))
          (MvPolynomial.eval ![p.1, p.2] (fR j)) := by
        have hpos : 0 < |MvPolynomial.eval ![p.1, p.2] (fR j)| := abs_pos.mpr hne
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp ((μ j / μ i₀) * Real.log |x|))
            (Real.exp ((μ j / μ i₀) * Real.log |MvPolynomial.eval ![p.1, p.2] (fR j)|) *
              ((μ j / μ i₀) * (MvPolynomial.eval ![p.1, p.2] (fR j))⁻¹))
            (MvPolynomial.eval ![p.1, p.2] (fR j)) :=
          ((hasDerivAt_log_abs_ne hne).const_mul (μ j / μ i₀)).exp
        have hev : (fun x : ℝ ↦ |x| ^ (μ j / μ i₀)) =ᶠ[nhds (MvPolynomial.eval ![p.1, p.2] (fR j))]
            (fun x : ℝ ↦ Real.exp ((μ j / μ i₀) * Real.log |x|)) := by
          filter_upwards [isOpen_ne.mem_nhds hne] with x hx
          rw [Real.rpow_def_of_pos (abs_pos.mpr hx), mul_comm]
        have h2 := h1.congr_of_eventuallyEq hev
        convert h2 using 1
        rw [mul_comm (μ j / μ i₀), ← Real.rpow_def_of_pos hpos]
        ring
      have hcomp := hhd_rpow.comp_hasFDerivAt p hfd_f
      exact hcomp
    have hu_fderiv : ∀ p ∈ U, HasFDerivAt u
        (ux p • ContinuousLinearMap.fst ℝ ℝ ℝ + uy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      intro p hp
      have hP_fd : HasFDerivAt P_prod
          (∑ j ∈ s, (∏ l ∈ s.erase j, |MvPolynomial.eval ![p.1, p.2] (fR l)| ^ (μ l / μ i₀)) •
            (((|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀)) * (μ j / μ i₀) /
                MvPolynomial.eval ![p.1, p.2] (fR j)) •
              (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) •
                ContinuousLinearMap.fst ℝ ℝ ℝ +
               MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) •
                ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
        HasFDerivAt.finsetProd fun j hj ↦ hpow_fderiv j hj p hp
      have hmul := (hasFDerivAt_mvPoly_eval (fR i₀) p).mul hP_fd
      convert hmul using 1
      apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.sum_apply, smul_eq_mul, ux, uy]
      have hprod_split : ∀ j ∈ s,
          (∏ l ∈ s.erase j, |MvPolynomial.eval ![p.1, p.2] (fR l)| ^ (μ l / μ i₀)) *
            (|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀)) = P_prod p := fun j hj ↦ by
        dsimp [P_prod]; rw [mul_comm, Finset.mul_prod_erase s (fun l ↦ |MvPolynomial.eval ![p.1, p.2] (fR l)| ^ (μ l / μ i₀)) hj]
      have hsum_eq :
          ∑ j ∈ s, (∏ l ∈ s.erase j, |MvPolynomial.eval ![p.1, p.2] (fR l)| ^ (μ l / μ i₀)) *
            (|MvPolynomial.eval ![p.1, p.2] (fR j)| ^ (μ j / μ i₀) * (μ j / μ i₀) /
              MvPolynomial.eval ![p.1, p.2] (fR j) *
              (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) * dx +
               MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) * dy)) =
          P_prod p * ((∑ j ∈ s, (μ j / μ i₀) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) * dx +
            (∑ j ∈ s, (μ j / μ i₀) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) * dy) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← hprod_split j hj]; ring
      rw [hsum_eq]; ring
    have hfirst : ∀ p ∈ U, (X.evalAt p).1 * ux p + (X.evalAt p).2 * uy p = 0 := by
      intro p hp
      have hne_s : ∀ j ∈ s, MvPolynomial.eval ![p.1, p.2] (fR j) ≠ 0 := fun j hj ↦ by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hp; exact hp j hj
      set F_s : ℝ := ∏ j ∈ s, MvPolynomial.eval ![p.1, p.2] (fR j)
      have hFs_ne : F_s ≠ 0 := Finset.prod_ne_zero_iff.mpr hne_s
      have hQ_p := congr_arg (MvPolynomial.eval ![p.1, p.2]) hQ_eq
      have hP_p := congr_arg (MvPolynomial.eval ![p.1, p.2]) hP_eq
      simp only [map_neg, map_mul, map_sum, map_prod, MvPolynomial.eval_C] at hQ_p hP_p
      have hux_eq : ux p = P_prod p / (μ i₀ * F_s) *
          (∑ j : Fin k, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        dsimp [ux]
        have hμ0 : μ i₀ ≠ 0 := hμ_ne i₀
        have hsum_s : F_s * ∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j) =
            ∑ j ∈ s, μ j * (∏ l ∈ s.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hfj := hne_s j hj
          dsimp [F_s]
          rw [← Finset.mul_prod_erase _ _ hj]
          field_simp [hfj]
        have hsum_fR : ∑ j ∈ s, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) =
            MvPolynomial.eval ![p.1, p.2] (fR i₀) *
              ∑ j ∈ s, μ j * (∏ l ∈ s.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
                MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i₀ ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i₀⟩
          rw [← Finset.mul_prod_erase _ _ hij]
          have herase : (Finset.univ.erase j).erase i₀ = s.erase j := by
            ext l; simp [s, and_comm]
          rw [herase]; ring
        have hsum_div : ∑ j ∈ s, μ j / μ i₀ *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j) =
            (∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) / μ i₀ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_div, hsum_fR, ← hsum_s]
        change P_prod p * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i₀)) +
          MvPolynomial.eval ![p.1, p.2] (fR i₀) *
            ((∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) / μ i₀)) =
          P_prod p / (μ i₀ * F_s) * (μ i₀ * F_s * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i₀)) +
            MvPolynomial.eval ![p.1, p.2] (fR i₀) *
              (F_s * ∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR j)) /
                MvPolynomial.eval ![p.1, p.2] (fR j)))
        field_simp [hμ0, hFs_ne]; ring
      have huy_eq : uy p = P_prod p / (μ i₀ * F_s) *
          (∑ j : Fin k, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        dsimp [uy]
        have hμ0 : μ i₀ ≠ 0 := hμ_ne i₀
        have hsum_s : F_s * ∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j) =
            ∑ j ∈ s, μ j * (∏ l ∈ s.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hfj := hne_s j hj
          dsimp [F_s]
          rw [← Finset.mul_prod_erase _ _ hj]
          field_simp [hfj]
        have hsum_fR : ∑ j ∈ s, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) =
            MvPolynomial.eval ![p.1, p.2] (fR i₀) *
              ∑ j ∈ s, μ j * (∏ l ∈ s.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
                MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i₀ ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i₀⟩
          rw [← Finset.mul_prod_erase _ _ hij]
          have herase : (Finset.univ.erase j).erase i₀ = s.erase j := by
            ext l; simp [s, and_comm]
          rw [herase]; ring
        have hsum_div : ∑ j ∈ s, μ j / μ i₀ *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
            MvPolynomial.eval ![p.1, p.2] (fR j) =
            (∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) / μ i₀ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_div, hsum_fR, ← hsum_s]
        change P_prod p * (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i₀)) +
          MvPolynomial.eval ![p.1, p.2] (fR i₀) *
            ((∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
              MvPolynomial.eval ![p.1, p.2] (fR j)) / μ i₀)) =
          P_prod p / (μ i₀ * F_s) * (μ i₀ * F_s * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i₀)) +
            MvPolynomial.eval ![p.1, p.2] (fR i₀) *
              (F_s * ∑ j ∈ s, μ j * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j)) /
                MvPolynomial.eval ![p.1, p.2] (fR j)))
        field_simp [hμ0, hFs_ne]; ring
      dsimp [PlanarPolyVF.evalAt]
      rw [hux_eq, huy_eq]
      have hP_val : MvPolynomial.eval ![p.1, p.2] X.P =
          -(MvPolynomial.eval ![p.1, p.2] hR *
            ∑ j : Fin k, μ j * (∏ l ∈ Finset.univ.erase j, MvPolynomial.eval ![p.1, p.2] (fR l)) *
              MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR j))) :=
        neg_eq_iff_eq_neg.mp hP_p
      rw [hP_val, hQ_p]; ring
    have hgrad0 : ux (γ 0) ≠ 0 ∨ uy (γ 0) ≠ 0 := by
      by_contra hnot
      push Not at hnot
      have hP0 := ne_of_gt (hP_pos (γ 0) (hγU ⟨0, rfl⟩))
      have hdx0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] (MvPolynomial.pderiv 0 (fR i₀)) = 0 := by
        have h1 := hnot.1
        dsimp [ux] at h1
        rw [hi₀_zero 0, zero_mul, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hP0
      have hdy0 : MvPolynomial.eval ![(γ 0).1, (γ 0).2] (MvPolynomial.pderiv 1 (fR i₀)) = 0 := by
        have h1 := hnot.2
        dsimp [uy] at h1
        rw [hi₀_zero 0, zero_mul, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hP0
      -- Then `X.evalAt (γ 0) = (0, 0)`, contradicting `hX_ne 0`!
      apply hX_ne 0
      have hterm0 : ∀ (r : Fin 2) (l : Fin k),
          MvPolynomial.eval ![(γ 0).1, (γ 0).2]
            (MvPolynomial.C (μ l) * (∏ m ∈ Finset.univ.erase l, fR m) *
              MvPolynomial.pderiv r (fR l)) = 0 := by
        intro r l
        simp only [map_mul, map_prod]
        by_cases hli : l = i₀
        · subst hli; fin_cases r <;> simp [hdx0, hdy0]
        · have hi_mem : i₀ ∈ Finset.univ.erase l :=
            Finset.mem_erase.mpr ⟨Ne.symm hli, Finset.mem_univ i₀⟩
          rw [Finset.prod_eq_zero hi_mem (hi₀_zero 0), mul_zero, zero_mul]
      ext
      · dsimp [PlanarPolyVF.evalAt]
        have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hP_eq
        rw [map_neg, map_mul, map_sum, Finset.sum_eq_zero (fun l _ ↦ hterm0 1 l), mul_zero, neg_eq_zero] at h1
        exact h1
      · dsimp [PlanarPolyVF.evalAt]
        have h1 := congr_arg (MvPolynomial.eval ![(γ 0).1, (γ 0).2]) hQ_eq
        rw [map_mul, map_sum, Finset.sum_eq_zero (fun l _ ↦ hterm0 0 l), mul_zero] at h1
        exact h1
    exact not_isLimitCycle_of_local_first_integral X hlim U hU_open hγU u ux uy
      hu_fderiv hux_cont huy_cont hfirst hgrad0
  · -- Case 1: No `fR i` vanishes anywhere on `γ`. Use `u(p) = ∑ μ i * log |fR i(p)|`!
    push Not at hex
    let U : Set (ℝ × ℝ) :=
      (⋂ i : Fin k, {p : ℝ × ℝ | MvPolynomial.eval ![p.1, p.2] (fR i) ≠ 0}) ∩
      {p : ℝ × ℝ | MvPolynomial.eval ![p.1, p.2] hR ≠ 0}
    have hU_open : IsOpen U :=
      (isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_mvPoly_eval (fR i))).inter
        (isOpen_ne.preimage (continuous_mvPoly_eval hR))
    have hγU : Set.range γ ⊆ U := by
      rintro _ ⟨t, rfl⟩
      exact ⟨Set.mem_iInter.mpr fun i ↦ hex i t, hhR_ne t⟩
    let u : ℝ × ℝ → ℝ := fun p ↦ ∑ i : Fin k, μ i * Real.log |MvPolynomial.eval ![p.1, p.2] (fR i)|
    let ux : ℝ × ℝ → ℝ := fun p ↦
      ∑ i : Fin k, μ i * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i)) /
        MvPolynomial.eval ![p.1, p.2] (fR i)
    let uy : ℝ × ℝ → ℝ := fun p ↦
      ∑ i : Fin k, μ i * MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i)) /
        MvPolynomial.eval ![p.1, p.2] (fR i)
    have hux_cont : ContinuousOn ux U :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        (continuousOn_const.mul (continuous_mvPoly_eval _).continuousOn).div
          (continuous_mvPoly_eval _).continuousOn (fun p hp ↦ Set.mem_iInter.mp hp.1 i)
    have huy_cont : ContinuousOn uy U :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        (continuousOn_const.mul (continuous_mvPoly_eval _).continuousOn).div
          (continuous_mvPoly_eval _).continuousOn (fun p hp ↦ Set.mem_iInter.mp hp.1 i)
    have hu_fderiv : ∀ p ∈ U, HasFDerivAt u
        (ux p • ContinuousLinearMap.fst ℝ ℝ ℝ + uy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      intro p hp
      have hterm : ∀ i : Fin k,
          HasFDerivAt (fun q : ℝ × ℝ ↦ μ i * Real.log |MvPolynomial.eval ![q.1, q.2] (fR i)|)
            ((μ i / MvPolynomial.eval ![p.1, p.2] (fR i)) •
              (MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 (fR i)) •
                ContinuousLinearMap.fst ℝ ℝ ℝ +
               MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 (fR i)) •
                ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
        intro i
        have hne := Set.mem_iInter.mp hp.1 i
        have h1 : HasDerivAt (fun x : ℝ ↦ μ i * Real.log |x|)
            (μ i / MvPolynomial.eval ![p.1, p.2] (fR i)) (MvPolynomial.eval ![p.1, p.2] (fR i)) := by
          simpa [div_eq_mul_inv] using (hasDerivAt_log_abs_ne hne).const_mul (μ i)
        have hc := h1.comp_hasFDerivAt p (hasFDerivAt_mvPoly_eval (fR i) p)
        exact hc
      have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      convert hsum using 1
      apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.sum_apply, smul_eq_mul, ux, uy]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hgrad_rel : ∀ p ∈ U,
        ux p * (MvPolynomial.eval ![p.1, p.2] hR * ∏ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i)) =
          (X.evalAt p).2 ∧
        uy p * (MvPolynomial.eval ![p.1, p.2] hR * ∏ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i)) =
          -(X.evalAt p).1 := by
      intro p hp
      have hne_i : ∀ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i) ≠ 0 :=
        fun i ↦ Set.mem_iInter.mp hp.1 i
      have hQ_p := congr_arg (MvPolynomial.eval ![p.1, p.2]) hQ_eq
      have hP_p := congr_arg (MvPolynomial.eval ![p.1, p.2]) hP_eq
      simp only [map_neg, map_mul, map_sum, map_prod, MvPolynomial.eval_C] at hQ_p hP_p
      constructor
      · dsimp [PlanarPolyVF.evalAt, ux]
        rw [hQ_p, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        field_simp [hne_i i]
      · dsimp [PlanarPolyVF.evalAt, uy]
        rw [hP_p, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        field_simp [hne_i i]
    have hfirst : ∀ p ∈ U, (X.evalAt p).1 * ux p + (X.evalAt p).2 * uy p = 0 := by
      intro p hp
      have hden_ne : MvPolynomial.eval ![p.1, p.2] hR *
          ∏ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i) ≠ 0 :=
        mul_ne_zero hp.2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Set.mem_iInter.mp hp.1 i)
      obtain ⟨h1, h2⟩ := hgrad_rel p hp
      have hmul : ((X.evalAt p).1 * ux p + (X.evalAt p).2 * uy p) *
          (MvPolynomial.eval ![p.1, p.2] hR * ∏ i : Fin k, MvPolynomial.eval ![p.1, p.2] (fR i)) = 0 := by
        linear_combination (X.evalAt p).1 * h1 + (X.evalAt p).2 * h2
      exact (mul_eq_zero.mp hmul).resolve_right hden_ne
    have hgrad0 : ux (γ 0) ≠ 0 ∨ uy (γ 0) ≠ 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨h1, h2⟩ := hgrad_rel (γ 0) (hγU ⟨0, rfl⟩)
      rw [hnot.1, zero_mul] at h1
      rw [hnot.2, zero_mul] at h2
      exact hX_ne 0 (Prod.ext (neg_eq_zero.mp h2.symm) h1.symm)
    exact not_isLimitCycle_of_local_first_integral X hlim U hU_open hγU u ux uy
      hu_fderiv hux_cont huy_cont hfirst hgrad0

/-- **Proposition 4.1 (Complex Conjugate Pair & Real Affine Degree Bound)**:
Under the hypotheses of Proposition 4.1, if `F = ∏_{i : Fin k} F_i` is real up to scalar and
`X` possesses a limit cycle, then there exists a distinct complex-conjugate pair `{i₀, j₀}` of
non-real irreducible factors (`i₀ ≠ j₀`, `Associated (conjPoly3 (F_i i₀)) (F_i j₀)`,
`d_i j₀ = d_i i₀`). Consequently, the sum of degrees of all real affine irreducible components
is at most `(∑ i, d_i i) - 2`, and at most `(∑ i, d_i i) - 3` if some `F_i` is associated to `X 2`. -/
theorem prop_4_1_real_affine_degree_bound {m m' k : ℕ}
    (X : PlanarPolyVF) (ω : HomogOneForm m')
    (hind : X.InducesSaturatedFoliation m m' ω)
    (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_sqf : Squarefree (∏ i : Fin k, F_i i))
    (h_log : ω.IsLogarithmic k F_i d_i)
    (hF_real : IsRealUpToScalar (∏ i : Fin k, F_i i))
    (T : ℝ) (γ : ℝ → ℝ × ℝ) (hlim : X.IsLimitCycle T γ) :
    (∃ i₀ j₀ : Fin k, i₀ ≠ j₀ ∧ ¬ IsRealUpToScalar (F_i i₀) ∧ ¬ IsRealUpToScalar (F_i j₀) ∧
      Associated (conjPoly3 (F_i i₀)) (F_i j₀) ∧ d_i j₀ = d_i i₀) ∧
    (∀ (S_real : Finset (Fin k)),
      (∀ i ∈ S_real, IsRealUpToScalar (F_i i) ∧ ¬ Associated (F_i i) (MvPolynomial.X 2)) →
      (∑ i ∈ S_real, d_i i) + 2 ≤ ∑ i : Fin k, d_i i ∧
      ((∃ i_inf : Fin k, Associated (F_i i_inf) (MvPolynomial.X 2)) →
        (∑ i ∈ S_real, d_i i) + 3 ≤ ∑ i : Fin k, d_i i)) := by
  classical
  have hnot_all : ¬ ∀ i : Fin k, IsRealUpToScalar (F_i i) := fun hall ↦
    prop_4_1_no_purely_real_logarithmic_limit_cycle X ω hind F_i d_i h_irred h_hom h_deg_pos
      h_sqf h_log hall T γ hlim
  push Not at hnot_all
  obtain ⟨i₀, hi₀_not_real⟩ := hnot_all
  -- Since `∏ F_i` is real up to scalar, `conjPoly3 (F_i i₀)` divides `∏ F_i`.
  obtain ⟨cF, hcF_ne, hcF_real⟩ := hF_real
  have hconj_dvd : conjPoly3 (F_i i₀) ∣ ∏ i : Fin k, F_i i := by
    have hd1 : F_i i₀ ∣ ∏ i : Fin k, F_i i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    rcases hd1 with ⟨Q, hQ⟩
    have hd2 : conjPoly3 (F_i i₀) ∣ conjPoly3 (MvPolynomial.C cF * ∏ i : Fin k, F_i i) := by
      rw [map_mul, hQ, map_mul]
      exact ⟨conjPoly3 (MvPolynomial.C cF) * conjPoly3 Q, by ring⟩
    rw [hcF_real] at hd2
    have hu : IsUnit (MvPolynomial.C cF : MvPolynomial (Fin 3) ℂ) :=
      (isUnit_iff_ne_zero.mpr hcF_ne).map MvPolynomial.C
    exact hu.dvd_mul_left.mp hd2
  -- `conjPoly3 (F_i i₀)` is prime, hence divides some `F_i j₀`.
  have hconj_irred : Irreducible (conjPoly3 (F_i i₀)) := by
    let e : MvPolynomial (Fin 3) ℂ ≃+* MvPolynomial (Fin 3) ℂ :=
      RingEquiv.ofHomInv conjPoly3 conjPoly3
        (RingHom.ext conjPoly3_involutive) (RingHom.ext conjPoly3_involutive)
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr (h_irred i₀)
  obtain ⟨j₀, _, hj₀_dvd⟩ := hconj_irred.prime.dvd_finset_prod_iff.mp hconj_dvd
  have hassoc : Associated (conjPoly3 (F_i i₀)) (F_i j₀) :=
    (hconj_irred.dvd_iff_associated (h_irred j₀)).mp hj₀_dvd
  have hne_ij : i₀ ≠ j₀ := by
    intro hEq
    subst hEq
    -- If `Associated (conjPoly3 (F_i i₀)) (F_i i₀)`, then `F_i i₀ ∣ conjPoly3 (F_i i₀)`,
    -- so `IsRealUpToScalar (F_i i₀)`, contradiction!
    have hdvd_self : F_i i₀ ∣ conjPoly3 (F_i i₀) := hassoc.symm.dvd
    exact hi₀_not_real (exists_scalar_real_of_dvd_conj (h_irred i₀).ne_zero (h_hom i₀) hdvd_self)
  have hj₀_not_real : ¬ IsRealUpToScalar (F_i j₀) := by
    rintro ⟨cj, hcj_ne, hcj_real⟩
    -- Then `conjPoly3 (F_i j₀)` is associated to `F_i j₀`, hence `F_i i₀` is associated to `F_i j₀`!
    rcases hassoc with ⟨u, hu⟩
    have hconj_eq : conjPoly3 (F_i j₀) = MvPolynomial.C (cj / starRingEnd ℂ cj) * F_i j₀ := by
      have h1 : MvPolynomial.C (starRingEnd ℂ cj) * conjPoly3 (F_i j₀) = MvPolynomial.C cj * F_i j₀ := by
        simpa [map_mul, conjPoly3_C] using hcj_real
      have hcs_ne : starRingEnd ℂ cj ≠ 0 := (map_ne_zero _).mpr hcj_ne
      apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hcs_ne)
      rw [h1, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hcs_ne]
    have hFi_dvd_Fj : F_i i₀ ∣ F_i j₀ := by
      have h1 := congr_arg conjPoly3 hu
      rw [map_mul, conjPoly3_involutive, hconj_eq] at h1
      have hdiv_ne : cj / starRingEnd ℂ cj ≠ 0 :=
        div_ne_zero hcj_ne ((map_ne_zero _).mpr hcj_ne)
      have hu_inv : IsUnit (MvPolynomial.C (cj / starRingEnd ℂ cj) : MvPolynomial (Fin 3) ℂ) :=
        (isUnit_iff_ne_zero.mpr hdiv_ne).map MvPolynomial.C
      have hd : F_i i₀ ∣ MvPolynomial.C (cj / starRingEnd ℂ cj) * F_i j₀ :=
        ⟨conjPoly3 (↑u), h1.symm⟩
      exact hu_inv.dvd_mul_left.mp hd
    have hsq : F_i i₀ * F_i i₀ ∣ ∏ i : Fin k, F_i i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      refine mul_dvd_mul_left (F_i i₀) ?_
      exact dvd_trans hFi_dvd_Fj (Finset.dvd_prod_of_mem _
        (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j₀⟩))
    exact (h_irred i₀).not_isUnit (h_sqf (F_i i₀) hsq)
  have hdeg_eq : d_i j₀ = d_i i₀ := by
    rcases hassoc with ⟨u, hu⟩
    have hu_eq : (↑u : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C ((↑u : MvPolynomial (Fin 3) ℂ).coeff 0) := by
      have h := MvPolynomial.isUnit_iff.mp u.isUnit
      ext e
      rw [MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · simp only [he, ↓reduceIte]
        exact IsNilpotent.eq_zero (h.2 e he)
    have hFj_hom1 : (F_i j₀).IsHomogeneous (d_i i₀) := by
      rw [← hu, hu_eq]
      simpa [add_zero] using (conjPoly3_isHomogeneous (h_hom i₀)).mul
        (MvPolynomial.isHomogeneous_C (Fin 3) ((↑u : MvPolynomial (Fin 3) ℂ).coeff 0))
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr (h_irred j₀).ne_zero
    have h1 := (h_hom j₀) (MvPolynomial.mem_support_iff.mp he)
    have h2 := hFj_hom1 (MvPolynomial.mem_support_iff.mp he)
    omega
  refine ⟨⟨i₀, j₀, hne_ij, hi₀_not_real, hj₀_not_real, hassoc, hdeg_eq⟩, fun S_real hS_real ↦ ?_⟩
  have hi₀_not : i₀ ∉ S_real := fun h ↦ hi₀_not_real (hS_real i₀ h).1
  have hj₀_not : j₀ ∉ S_real := fun h ↦ hj₀_not_real (hS_real j₀ h).1
  have hpair_disj : Disjoint S_real ({i₀, j₀} : Finset (Fin k)) := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  constructor
  · have hsub : S_real ∪ {i₀, j₀} ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset hsub (f := d_i)
    rw [Finset.sum_union hpair_disj, Finset.sum_pair hne_ij] at hsum_le
    have h1 := h_deg_pos i₀
    have h2 := h_deg_pos j₀
    omega
  · rintro ⟨i_inf, hi_inf⟩
    have hi_inf_notS : i_inf ∉ S_real := fun h ↦ (hS_real i_inf h).2 hi_inf
    have hX2_real : IsRealUpToScalar (F_i i_inf) := by
      rcases hi_inf with ⟨u, hu⟩
      -- `F_i i_inf * u = X 2`, so `F_i i_inf = C c * X 2`
      have hX2_ne : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ≠ 0 := MvPolynomial.X_ne_zero 2
      have hdvd_c : F_i i_inf ∣ conjPoly3 (F_i i_inf) := by
        have h1 : conjPoly3 (F_i i_inf) * conjPoly3 (↑u) = MvPolynomial.X 2 := by
          rw [← map_mul, hu, conjPoly3_X]
        refine ⟨↑u * conjPoly3 (↑u⁻¹), ?_⟩
        calc conjPoly3 (F_i i_inf)
            = conjPoly3 (F_i i_inf) * (conjPoly3 (↑u) * conjPoly3 (↑u⁻¹)) := by
              rw [← map_mul, Units.mul_inv, map_one, mul_one]
          _ = MvPolynomial.X 2 * conjPoly3 (↑u⁻¹) := by rw [← mul_assoc, h1]
          _ = F_i i_inf * (↑u * conjPoly3 (↑u⁻¹)) := by rw [← hu, mul_assoc]
      exact exists_scalar_real_of_dvd_conj (h_irred i_inf).ne_zero (h_hom i_inf) hdvd_c
    have hne_i0 : i_inf ≠ i₀ := fun h ↦ hi₀_not_real (h ▸ hX2_real)
    have hne_j0 : i_inf ≠ j₀ := fun h ↦ hj₀_not_real (h ▸ hX2_real)
    have hdisj3 : Disjoint S_real ({i_inf, i₀, j₀} : Finset (Fin k)) := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsum_le := Finset.sum_le_sum_of_subset (Finset.subset_univ (S_real ∪ {i_inf, i₀, j₀})) (f := d_i)
    rw [Finset.sum_union hdisj3,
      Finset.sum_insert (by simp [hne_i0, hne_j0]),
      Finset.sum_pair hne_ij] at hsum_le
    have h1 := h_deg_pos i_inf
    have h2 := h_deg_pos i₀
    have h3 := h_deg_pos j₀
    omega

end LogarithmicRigidity
