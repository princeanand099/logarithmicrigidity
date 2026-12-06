/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib
import ChallengeDefs
import LogarithmicRigidity.ProjectiveBezout
import LogarithmicRigidity.Section5Part1Full
import LogarithmicRigidity.Section3LocalCarnicer

/-!
# Section 6: 1-Nodal Quartic Syzygy Rigidity

This module proves, with **zero custom axioms** on top of Mathlib `v4.35.0`, that an irreducible
projective quartic `F ∈ ℂ[X, Y, Z]` with a **unique** singular point `p ∈ ℂℙ²` which is an
**ordinary node** (`det Hess(F)(p) ≠ 0`) admits ONLY Koszul degree-3 Jacobian syzygies, and hence
cannot be a non-dicritical invariant curve of any saturated degree-3 foliation `ω` on `ℂℙ²`.
-/

namespace LogarithmicRigidity

private lemma dvd_of_dvd_mul_right_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a b x : R} (ha : a ≠ 0) (hcop : IsRelPrime a b)
    (h : a ∣ x * b) : a ∣ x :=
  ufd_dvd_of_dvd_mul_right ha (fun _ hg hga hgb ↦ hg.not_isUnit (hcop hga hgb)) h

private lemma weight_one_eq_degree {σ : Type*} (e : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) e = e.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  rfl

private lemma homogComp_eq_self {n : ℕ} {p : MvPolynomial (Fin 3) ℂ} (hp : p.IsHomogeneous n) :
    MvPolynomial.homogeneousComponent n p = p := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h ((weight_one_eq_degree e).symm.trans (hp (Ne.symm hne)))

private lemma eq_C_of_isHomogeneous_zero {p : MvPolynomial (Fin 3) ℂ} (hp : p.IsHomogeneous 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  ext e
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · rw [← h]
  · by_contra hne
    have h0 := hp hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h0
    simp only [Pi.one_apply, smul_eq_mul, mul_one, Fin.sum_univ_three] at h0
    have he0 : e 0 = 0 := by omega
    have he1 : e 1 = 0 := by omega
    have he2 : e 2 = 0 := by omega
    exact h (Finsupp.ext fun i ↦ by fin_cases i <;> simp [he0, he1, he2])

private lemma prime_mvPoly_X {n : ℕ} (i : Fin n) :
    Prime (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) := by
  let φ : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (MvPolynomial.aeval (fun j : Fin n ↦ if j = i then (0 : MvPolynomial (Fin n) ℂ) else MvPolynomial.X j)).toRingHom
  have hker : ∀ p : MvPolynomial (Fin n) ℂ, MvPolynomial.X i ∣ p ↔ φ p = 0 := by
    intro p
    constructor
    · rintro ⟨q, rfl⟩; simp [φ]
    · intro h0
      have hzero : ∀ e : Fin n →₀ ℕ, e i = 0 → p.coeff e = 0 := by
        intro e hei
        have hc : (φ p).coeff e = 0 := by rw [h0]; simp
        have hφ_c : (φ p).coeff e = p.coeff e := by
          conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single e]
          · dsimp only [φ]
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
            have hprod : (e.prod fun j k ↦ (if j = i then (0 : MvPolynomial (Fin n) ℂ) else MvPolynomial.X j) ^ k) =
                MvPolynomial.monomial e 1 := by
              rw [Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hji : j ≠ i := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hj hei
              simp [hji]
            rw [hprod, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
              MvPolynomial.coeff_monomial, ite_eq_left rfl]
          · intro d hd hne
            dsimp only [φ]
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
            by_cases hdi : d i = 0
            · have hprod : (d.prod fun j k ↦ (if j = i then (0 : MvPolynomial (Fin n) ℂ) else MvPolynomial.X j) ^ k) =
                  MvPolynomial.monomial d 1 := by
                rw [Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
                refine Finset.prod_congr rfl fun j hj ↦ ?_
                have hji : j ≠ i := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hj hdi
                simp [hji]
              rw [hprod, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
                MvPolynomial.coeff_monomial, ite_eq_right hne]
            · have hprod0 : (d.prod fun j k ↦ (if j = i then (0 : MvPolynomial (Fin n) ℂ) else MvPolynomial.X j) ^ k) = 0 := by
                rw [Finsupp.prod]
                exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdi) (by simp [zero_pow hdi])
              rw [hprod0, mul_zero]; simp
          · intro hnot
            rw [MvPolynomial.notMem_support_iff.mp hnot]
            simp [φ]
        rw [← hφ_c]; exact hc
      refine ⟨∑ e ∈ p.support, MvPolynomial.monomial (e - Finsupp.single i 1) (p.coeff e), ?_⟩
      ext e; rw [MvPolynomial.coeff_X_mul']
      split_ifs with hle
      · rw [MvPolynomial.coeff_sum]
        have hge1 : 1 ≤ e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hle)
        by_cases hmem : e ∈ p.support
        · rw [Finset.sum_eq_single e]
          · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
          · intro b hb hne
            rw [MvPolynomial.coeff_monomial, ite_eq_right]
            intro heq; apply hne
            have hbi : 1 ≤ b i := Nat.pos_of_ne_zero (fun h0 ↦ MvPolynomial.mem_support_iff.mp hb (hzero b h0))
            ext j
            have hj := congr_arg (fun d : Fin n →₀ ℕ ↦ d j) heq
            by_cases hji : j = i
            · subst hji; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj; omega
            · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, tsub_zero] at hj; exact hj
          · intro hnot; exact absurd hmem hnot
        · rw [MvPolynomial.notMem_support_iff.mp hmem]; symm
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          have hbi : 1 ≤ b i := Nat.pos_of_ne_zero (fun h0 ↦ MvPolynomial.mem_support_iff.mp hb (hzero b h0))
          have hbe : b = e := by
            ext j
            have hj := congr_arg (fun d : Fin n →₀ ℕ ↦ d j) heq
            by_cases hji : j = i
            · subst hji; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj; omega
            · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, tsub_zero] at hj; exact hj
          exact hmem (hbe ▸ hb)
      · exact hzero e (by by_contra hne; exact hle (Finsupp.mem_support_iff.mpr hne))
  refine ⟨MvPolynomial.X_ne_zero i, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 := (hker 1).mp (hu.dvd)
    rw [map_one] at h1; exact one_ne_zero h1
  · have h0 := (hker (a * b)).mp hab
    rw [map_mul] at h0
    exact (mul_eq_zero.mp h0).imp (hker a).mpr (hker b).mpr


/-! ## 1. Homogeneous Projection & UFD Syzygy Cancellation -/

private lemma homogeneousComponent_mul_of_isHomogeneous {n a b : ℕ}
    (U V : MvPolynomial (Fin n) ℂ) (hV : V.IsHomogeneous b) :
    MvPolynomial.homogeneousComponent (a + b) (U * V) =
      MvPolynomial.homogeneousComponent a U * V := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hx2 : V.coeff x.2 = 0
    · rw [hx2, mul_zero, mul_zero]
    · have hdeg2 : x.2.degree = b := (weight_one_eq_degree x.2).symm.trans (hV hx2)
      have hdeg1 : x.1.degree = a := by
        have hsum : x.1.degree + x.2.degree = e.degree := by
          rw [← map_add, hx]
        omega
      rw [ite_eq_left hdeg1]
  · symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hdeg1
    · by_cases hx2 : V.coeff x.2 = 0
      · rw [hx2, mul_zero]
      · exfalso; apply he
        have hdeg2 : x.2.degree = b := (weight_one_eq_degree x.2).symm.trans (hV hx2)
        rw [← hx, map_add, hdeg1, hdeg2]
    · rw [zero_mul]

/-- If `F_X, F_Y ∈ ℂ[X, Y, Z]` are homogeneous of degree `3` and relatively prime, and `P₃` is
homogeneous of degree `3` with `X 0 * P₃ ∈ (F_X, F_Y)` and `X 1 * P₃ ∈ (F_X, F_Y)`, then
`P₃ ∈ ℂ · F_X + ℂ · F_Y`. -/
theorem mem_span_of_X0_X1_mul_mem_ideal {FX FY P₃ : MvPolynomial (Fin 3) ℂ}
    (hFX_hom : FX.IsHomogeneous 3) (hFY_hom : FY.IsHomogeneous 3)
    (hP₃_hom : P₃.IsHomogeneous 3)
    (hFY_ne : FY ≠ 0) (hcop : IsRelPrime FX FY)
    (hX0 : MvPolynomial.X 0 * P₃ ∈ Ideal.span ({FX, FY} : Set (MvPolynomial (Fin 3) ℂ)))
    (hX1 : MvPolynomial.X 1 * P₃ ∈ Ideal.span ({FX, FY} : Set (MvPolynomial (Fin 3) ℂ))) :
    ∃ c d : ℂ, P₃ = MvPolynomial.C c * FX + MvPolynomial.C d * FY := by
  rw [Ideal.mem_span_pair] at hX0 hX1
  rcases hX0 with ⟨A₁', B₁', h1'⟩
  rcases hX1 with ⟨A₂', B₂', h2'⟩
  let A₁ := MvPolynomial.homogeneousComponent 1 A₁'
  let B₁ := MvPolynomial.homogeneousComponent 1 B₁'
  let A₂ := MvPolynomial.homogeneousComponent 1 A₂'
  let B₂ := MvPolynomial.homogeneousComponent 1 B₂'
  have hA₁_hom : A₁.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 A₁'
  have hB₁_hom : B₁.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 B₁'
  have hA₂_hom : A₂.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 A₂'
  have hB₂_hom : B₂.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 B₂'
  have hproj : ∀ (Q A B : MvPolynomial (Fin 3) ℂ),
      Q.IsHomogeneous 4 → A * FX + B * FY = Q →
      MvPolynomial.homogeneousComponent 1 A * FX +
      MvPolynomial.homogeneousComponent 1 B * FY = Q := by
    intro Q A B hQ hEq
    have h4 := congr_arg (MvPolynomial.homogeneousComponent 4) hEq
    rw [map_add, homogComp_eq_self hQ] at h4
    rw [show (4 : ℕ) = 1 + 3 from rfl,
      homogeneousComponent_mul_of_isHomogeneous A FX hFX_hom,
      homogeneousComponent_mul_of_isHomogeneous B FY hFY_hom] at h4
    exact h4
  have h1 : A₁ * FX + B₁ * FY = MvPolynomial.X 0 * P₃ :=
    hproj _ A₁' B₁' (by simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul hP₃_hom) h1'
  have h2 : A₂ * FX + B₂ * FY = MvPolynomial.X 1 * P₃ :=
    hproj _ A₂' B₂' (by simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).mul hP₃_hom) h2'
  have helim : (MvPolynomial.X 1 * A₁ - MvPolynomial.X 0 * A₂) * FX =
      -(MvPolynomial.X 1 * B₁ - MvPolynomial.X 0 * B₂) * FY := by
    linear_combination MvPolynomial.X 1 * h1 - MvPolynomial.X 0 * h2
  have hFY_dvd : FY ∣ (MvPolynomial.X 1 * A₁ - MvPolynomial.X 0 * A₂) :=
    dvd_of_dvd_mul_right_of_isRelPrime hFY_ne hcop.symm ⟨-(MvPolynomial.X 1 * B₁ - MvPolynomial.X 0 * B₂),
      by linear_combination helim⟩
  have hdiffA_hom : (MvPolynomial.X 1 * A₁ - MvPolynomial.X 0 * A₂).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).mul hA₁_hom).sub
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul hA₂_hom)
  have hdiffA_zero : MvPolynomial.X 1 * A₁ - MvPolynomial.X 0 * A₂ = 0 := by
    by_contra hne
    rcases hFY_dvd with ⟨Q, hQ⟩
    obtain ⟨k, hQk⟩ := isHomogeneous_of_dvd_homogeneous hdiffA_hom hne
      ⟨FY, hQ.trans (mul_comm _ _)⟩
    have hmul_hom : (FY * Q).IsHomogeneous (3 + k) := hFY_hom.mul hQk
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
    have he1 := hdiffA_hom (MvPolynomial.mem_support_iff.mp he)
    have he2 := hmul_hom (MvPolynomial.mem_support_iff.mp (hQ ▸ he))
    omega
  have hdiffB_zero : MvPolynomial.X 1 * B₁ - MvPolynomial.X 0 * B₂ = 0 := by
    rw [hdiffA_zero, zero_mul] at helim
    have h0 := (mul_eq_zero.mp helim.symm).resolve_right hFY_ne
    exact neg_eq_zero.mp h0
  have hX0_prime : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) := prime_mvPoly_X 0
  have hX0_nd_X1 : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ∣ MvPolynomial.X 1 := by
    rintro ⟨Q, hQ⟩
    have h := congr_arg (MvPolynomial.eval ![0, 1, 0]) hQ
    simp at h
  have hX0_dvd_A₁ : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ∣ A₁ := by
    have h : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ∣ MvPolynomial.X 1 * A₁ :=
      ⟨A₂, by linear_combination hdiffA_zero⟩
    exact (hX0_prime.dvd_or_dvd h).resolve_left hX0_nd_X1
  have hX0_dvd_B₁ : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ∣ B₁ := by
    have h : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ∣ MvPolynomial.X 1 * B₁ :=
      ⟨B₂, by linear_combination hdiffB_zero⟩
    exact (hX0_prime.dvd_or_dvd h).resolve_left hX0_nd_X1
  have hconst_of_X0_dvd : ∀ U : MvPolynomial (Fin 3) ℂ, U.IsHomogeneous 1 →
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ∣ U →
      ∃ c : ℂ, U = MvPolynomial.C c * MvPolynomial.X 0 := by
    intro U hU ⟨Q, hQ⟩
    refine ⟨Q.coeff 0, ?_⟩
    by_cases hU0 : U = 0
    · have hQ0 : Q = 0 := (mul_eq_zero.mp (hU0 ▸ hQ).symm).resolve_left (MvPolynomial.X_ne_zero 0)
      simp [hU0, hQ0]
    · obtain ⟨k, hQk⟩ := isHomogeneous_of_dvd_homogeneous hU hU0
        ⟨MvPolynomial.X 0, by rw [mul_comm]; exact hQ⟩
      have hmul := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul hQk
      obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hU0
      have hk0 : k = 0 := by
        have he1 := hU (MvPolynomial.mem_support_iff.mp he)
        have he2 := hmul (MvPolynomial.mem_support_iff.mp (hQ ▸ he))
        omega
      rw [hk0] at hQk
      have hQ_eq : Q = MvPolynomial.C (Q.coeff 0) :=
        eq_C_of_isHomogeneous_zero hQk
      rw [hQ, mul_comm, ← hQ_eq]
  obtain ⟨c, hc⟩ := hconst_of_X0_dvd A₁ hA₁_hom hX0_dvd_A₁
  obtain ⟨d, hd⟩ := hconst_of_X0_dvd B₁ hB₁_hom hX0_dvd_B₁
  refine ⟨c, d, ?_⟩
  apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 3) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ≠ 0)
  rw [← h1, hc, hd]
  ring

/-! ## 2. Idempotent Maximal Ideal & Nullstellensatz Membership at a Simple Node -/

/-- Elementary power-of-sup bound: `(I ⊔ J) ^ (a + b) ≤ I ^ a ⊔ J ^ b` for ideals `I, J`. -/
private lemma sup_pow_le_pow_sup_pow {R : Type*} [CommRing R] (I J : Ideal R) (a b : ℕ) :
    (I ⊔ J) ^ (a + b) ≤ I ^ a ⊔ J ^ b := by
  induction a generalizing b with
  | zero =>
    simp
  | succ a ih =>
    induction b with
    | zero =>
      simp
    | succ b ihb =>
      have h1 : (I ⊔ J) ^ (a + 1 + (b + 1)) = (I ⊔ J) * (I ⊔ J) ^ (a + b + 1) := by
        rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, pow_succ']
      rw [h1, Ideal.sup_mul]
      refine sup_le ?_ ?_
      · calc I * (I ⊔ J) ^ (a + b + 1)
            = I * (I ⊔ J) ^ (a + (b + 1)) := by rw [show a + b + 1 = a + (b + 1) by omega]
          _ ≤ I * (I ^ a ⊔ J ^ (b + 1)) := Ideal.mul_mono_right (ih (b + 1))
          _ = I * I ^ a ⊔ I * J ^ (b + 1) := Ideal.mul_sup _ _ _
          _ ≤ I ^ (a + 1) ⊔ J ^ (b + 1) := by
              refine sup_le ?_ ?_
              · rw [pow_succ' I a]; exact le_sup_left
              · exact le_trans (Ideal.mul_le.mpr fun _ _ _ hb ↦ Ideal.mul_mem_left _ _ hb) le_sup_right
      · calc J * (I ⊔ J) ^ (a + b + 1)
            = J * (I ⊔ J) ^ (a + 1 + b) := by rw [show a + b + 1 = a + 1 + b by omega]
          _ ≤ J * (I ^ (a + 1) ⊔ J ^ b) := Ideal.mul_mono_right ihb
          _ = J * I ^ (a + 1) ⊔ J * J ^ b := Ideal.mul_sup _ _ _
          _ ≤ I ^ (a + 1) ⊔ J ^ (b + 1) := by
              refine sup_le ?_ ?_
              · exact le_trans (Ideal.mul_le.mpr fun _ _ _ hb ↦ Ideal.mul_mem_left _ _ hb) le_sup_left
              · rw [pow_succ' J b]; exact le_sup_right

/-- If `fx, fy, fz ∈ ℂ[x, y]` satisfy:
1. `V(fx, fy, fz) = {(0, 0)}` in `ℂ²`,
2. `fx - y ∈ (x, y)²` and `fy - x ∈ (x, y)²`,
then `x ∈ (fx, fy, fz)` and `y ∈ (fx, fy, fz)` in `ℂ[x, y]`. -/
theorem X0_X1_mem_ideal_of_simple_node {fx fy fz : MvPolynomial (Fin 2) ℂ}
    (hV : ∀ q : Fin 2 → ℂ,
      MvPolynomial.eval q fx = 0 → MvPolynomial.eval q fy = 0 → MvPolynomial.eval q fz = 0 →
      q 0 = 0 ∧ q 1 = 0)
    (hfx_lin : fx - MvPolynomial.X 1 ∈
      (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) ^ 2)
    (hfy_lin : fy - MvPolynomial.X 0 ∈
      (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) ^ 2) :
    MvPolynomial.X 0 ∈ Ideal.span ({fx, fy, fz} : Set (MvPolynomial (Fin 2) ℂ)) ∧
    MvPolynomial.X 1 ∈ Ideal.span ({fx, fy, fz} : Set (MvPolynomial (Fin 2) ℂ)) := by
  let M : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))
  let I₂ : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span ({fx, fy} : Set (MvPolynomial (Fin 2) ℂ))
  let I₃ : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span ({fx, fy, fz} : Set (MvPolynomial (Fin 2) ℂ))
  have hI₂_le_I₃ : I₂ ≤ I₃ := Ideal.span_mono (by intro g hg; simp at hg ⊢; tauto)
  have hM_le_sq : M ≤ I₂ ⊔ M ^ 2 := by
    rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · have h1 : MvPolynomial.X 0 = fy - (fy - MvPolynomial.X 0) := by ring
      rw [h1]
      exact Submodule.sub_mem _
        (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
        (Ideal.mem_sup_right hfy_lin)
    · have h1 : MvPolynomial.X 1 = fx - (fx - MvPolynomial.X 1) := by ring
      rw [h1]
      exact Submodule.sub_mem _
        (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
        (Ideal.mem_sup_right hfx_lin)
  have hM_le_pow : ∀ k : ℕ, 1 ≤ k → M ≤ I₂ ⊔ M ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have ih' := ih (by omega)
        calc M ≤ I₂ ⊔ M ^ k := ih'
          _ = I₂ ⊔ M ^ (k - 1) * M := by
              congr 1; conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
          _ ≤ I₂ ⊔ M ^ (k - 1) * (I₂ ⊔ M ^ 2) :=
              sup_le_sup_left (Ideal.mul_mono_right hM_le_sq) _
          _ = I₂ ⊔ (M ^ (k - 1) * I₂ ⊔ M ^ (k - 1) * M ^ 2) := by
              rw [Ideal.mul_sup]
          _ ≤ I₂ ⊔ M ^ (k + 1) := by
              refine sup_le le_sup_left (sup_le ?_ ?_)
              · exact le_trans (Ideal.mul_le.mpr fun _ _ _ hb ↦ Ideal.mul_mem_left _ _ hb) le_sup_left
              · rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
                exact le_sup_right
  have hrad : ∀ i : Fin 2, MvPolynomial.X i ∈ I₃.radical := by
    intro i
    have hrad_eq : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I₃) = I₃.radical :=
      MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I₃
    rw [← hrad_eq]
    intro q hq
    have hfx0 : MvPolynomial.eval q fx = 0 := hq fx (Ideal.subset_span (by simp))
    have hfy0 : MvPolynomial.eval q fy = 0 := hq fy (Ideal.subset_span (by simp))
    have hfz0 : MvPolynomial.eval q fz = 0 := hq fz (Ideal.subset_span (by simp))
    have hq0 := hV q hfx0 hfy0 hfz0
    fin_cases i
    · simpa using hq0.1
    · simpa using hq0.2
  obtain ⟨a, ha⟩ := hrad 0
  obtain ⟨b, hb⟩ := hrad 1
  have hpow_le : M ^ (a + b + 1) ≤ I₃ := by
    have hM_eq : M = Ideal.span {MvPolynomial.X 0} ⊔ Ideal.span {MvPolynomial.X 1} := by
      simp [M, Ideal.span_insert]
    calc M ^ (a + b + 1)
        ≤ M ^ (a + b) := Ideal.pow_le_pow_right (by omega)
      _ = (Ideal.span {MvPolynomial.X 0} ⊔ Ideal.span {MvPolynomial.X 1}) ^ (a + b) := by rw [hM_eq]
      _ ≤ (Ideal.span {MvPolynomial.X 0}) ^ a ⊔ (Ideal.span {MvPolynomial.X 1}) ^ b :=
          sup_pow_le_pow_sup_pow _ _ a b
      _ ≤ I₃ := by
          rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow]
          exact sup_le ((Ideal.span_singleton_le_iff_mem I₃).mpr ha)
            ((Ideal.span_singleton_le_iff_mem I₃).mpr hb)
  have hM_le_I₃ : M ≤ I₃ := le_trans (hM_le_pow (a + b + 1) (by omega)) (sup_le hI₂_le_I₃ hpow_le)
  exact ⟨hM_le_I₃ (Ideal.subset_span (by simp)), hM_le_I₃ (Ideal.subset_span (by simp))⟩

/-! ## 3. Elementary `Z`-Cancellation Modulo `(F_X, F_Y)` & Homogenization -/

/-- Specialize `Z = 0` (`X 2 ↦ 0`) as a ring homomorphism `ℂ[X, Y, Z] →+* ℂ[X, Y]`. -/
noncomputable def evalZ0 : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.aeval ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1, 0]).toRingHom

/-- Specialize `Z = 1` (`X 2 ↦ 1`) as a ring homomorphism `ℂ[X, Y, Z] →+* ℂ[X, Y]`. -/
noncomputable def evalZ1 : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.aeval ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1, 1]).toRingHom

/-- Embed `ℂ[X, Y] →+* ℂ[X, Y, Z]` via `(x, y) ↦ (X, Y)`. -/
private noncomputable def liftXY : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 3) ℂ :=
  (MvPolynomial.aeval ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), MvPolynomial.X 1]).toRingHom

private lemma evalZ0_liftXY (p : MvPolynomial (Fin 2) ℂ) : evalZ0 (liftXY p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalZ0, liftXY]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; fin_cases i <;> simp [evalZ0, liftXY]

private lemma evalZ0_monomial (d : Fin 3 →₀ ℕ) (a : ℂ) :
    evalZ0 (MvPolynomial.monomial d a) =
      if d 2 = 0 then
        MvPolynomial.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) a
      else 0 := by
  change (MvPolynomial.aeval
    ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1, 0])
    (MvPolynomial.monomial d a) = _
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  by_cases hd2 : d 2 = 0
  · rw [ite_eq_left hd2, hd2, pow_zero, mul_one, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.C_mul_monomial, mul_one]
  · rw [ite_eq_right hd2, zero_pow hd2, mul_zero, mul_zero]

private lemma X2_dvd_iff_evalZ0_eq_zero (P : MvPolynomial (Fin 3) ℂ) :
    (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ P ↔ evalZ0 P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    simp [evalZ0]
  · intro h0
    have hcoeff_eq : ∀ (Q : MvPolynomial (Fin 3) ℂ) (e : Fin 3 →₀ ℕ), e 2 = 0 →
        Q.coeff e = (evalZ0 Q).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) := by
      intro Q e he2
      induction Q using MvPolynomial.induction_on' with
      | monomial d a =>
        rw [evalZ0_monomial, MvPolynomial.coeff_monomial]
        by_cases hd2 : d 2 = 0
        · rw [ite_eq_left hd2, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) =
              Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) ↔ d = e := by
            constructor
            · intro h
              have hd0 : d 0 = e 0 := by
                have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simpa using this
              have hd1 : d 1 = e 1 := by
                have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) h; simpa using this
              exact Finsupp.ext fun i ↦ by fin_cases i <;> simp [hd0, hd1, hd2, he2]
            · rintro rfl; rfl
          by_cases hde : d = e
          · subst hde; simp
          · rw [ite_eq_right (mt hiff.mp hde), ite_eq_right hde]
        · rw [ite_eq_right hd2]
          have hne : d ≠ e := fun h ↦ hd2 (by rw [h, he2])
          rw [ite_eq_right hne]; simp
      | add p q hp hq =>
        rw [map_add evalZ0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    have hcoeff : ∀ e : Fin 3 →₀ ℕ, e 2 = 0 → P.coeff e = 0 := fun e he2 ↦ by
      rw [hcoeff_eq P e he2, h0]; simp
    refine ⟨∑ e ∈ P.support, MvPolynomial.monomial (e - Finsupp.single 2 1) (P.coeff e), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he2 : 1 ≤ e 2 := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp he) (hcoeff e (by omega))
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    congr 2
    refine Finsupp.ext fun i ↦ ?_; fin_cases i <;> simp [he2]

/-- If `evalZ0 FX` and `evalZ0 FY` are coprime in `ℂ[x, y]` and `evalZ0 FY ≠ 0`, then
`X 2` is a non-zerodivisor modulo `(FX, FY)`: `X 2 * Q ∈ (FX, FY) → Q ∈ (FX, FY)`. -/
theorem mem_ideal_of_X2_mul_mem_ideal {FX FY Q : MvPolynomial (Fin 3) ℂ}
    (hFY0_ne : evalZ0 FY ≠ 0) (hcop0 : IsRelPrime (evalZ0 FX) (evalZ0 FY))
    (hmem : MvPolynomial.X 2 * Q ∈ Ideal.span ({FX, FY} : Set (MvPolynomial (Fin 3) ℂ))) :
    Q ∈ Ideal.span ({FX, FY} : Set (MvPolynomial (Fin 3) ℂ)) := by
  rw [Ideal.mem_span_pair] at hmem ⊢
  rcases hmem with ⟨A, B, hAB⟩
  have h0 := congr_arg evalZ0 hAB
  have hX2_0 : evalZ0 (MvPolynomial.X 2) = 0 := by simp [evalZ0]
  simp only [map_add, map_mul, hX2_0, zero_mul] at h0
  have hdvd : evalZ0 FY ∣ evalZ0 A :=
    dvd_of_dvd_mul_right_of_isRelPrime hFY0_ne hcop0.symm ⟨-evalZ0 B, by linear_combination h0⟩
  rcases hdvd with ⟨H, hH⟩
  let A' := A - liftXY H * FY
  let B' := B + liftXY H * FX
  have hA'0 : evalZ0 A' = 0 := by
    simp only [A', map_sub, map_mul, evalZ0_liftXY]
    rw [hH]; ring
  have hB'0 : evalZ0 B' = 0 := by
    have hmul : evalZ0 FY * evalZ0 B' = 0 := by
      simp only [B', map_add, map_mul, evalZ0_liftXY]
      linear_combination h0 - evalZ0 FX * hH
    exact (mul_eq_zero.mp hmul).resolve_left hFY0_ne
  obtain ⟨A₁, hA₁⟩ := (X2_dvd_iff_evalZ0_eq_zero A').mpr hA'0
  obtain ⟨B₁, hB₁⟩ := (X2_dvd_iff_evalZ0_eq_zero B').mpr hB'0
  refine ⟨A₁, B₁, ?_⟩
  apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (2 : Fin 3) :
    (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ≠ 0)
  have hA'B' : A' * FX + B' * FY = MvPolynomial.X 2 * Q := by
    dsimp only [A', B']
    linear_combination hAB
  rw [hA₁, hB₁] at hA'B'
  linear_combination hA'B'

/-- Iterated `X 2 ^ k` cancellation modulo `(FX, FY)`. -/
theorem mem_ideal_of_X2_pow_mul_mem_ideal {FX FY Q : MvPolynomial (Fin 3) ℂ}
    (hFY0_ne : evalZ0 FY ≠ 0) (hcop0 : IsRelPrime (evalZ0 FX) (evalZ0 FY)) :
    ∀ k : ℕ,
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ k * Q ∈
        Ideal.span ({FX, FY} : Set (MvPolynomial (Fin 3) ℂ)) →
      Q ∈ Ideal.span ({FX, FY} : Set (MvPolynomial (Fin 3) ℂ)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hmem
    rw [pow_succ', mul_assoc] at hmem
    exact ih (mem_ideal_of_X2_mul_mem_ideal hFY0_ne hcop0 hmem)

/-- If `FX, FY ∈ ℂ[X, Y, Z]` are homogeneous of degree `3` and their `Z = 0` specializations are
coprime (with `evalZ0 FY ≠ 0`), then `FX` and `FY` are coprime in `ℂ[X, Y, Z]`. -/
theorem isRelPrime_of_evalZ0 {FX FY : MvPolynomial (Fin 3) ℂ}
    (hFY_hom : FY.IsHomogeneous 3)
    (hFY0_ne : evalZ0 FY ≠ 0) (hcop0 : IsRelPrime (evalZ0 FX) (evalZ0 FY)) :
    IsRelPrime FX FY := by
  intro d hdX hdY
  have hFY_ne : FY ≠ 0 := fun h ↦ hFY0_ne (by rw [h, map_zero])
  have hd_ne : d ≠ 0 := fun h0 ↦ hFY_ne (by rcases hdY with ⟨q, hq⟩; rw [hq, h0, zero_mul])
  have hd0_unit : IsUnit (evalZ0 d) := hcop0 (map_dvd evalZ0 hdX) (map_dvd evalZ0 hdY)
  obtain ⟨k, hdk⟩ := isHomogeneous_of_dvd_homogeneous hFY_hom hFY_ne hdY
  by_cases hk0 : k = 0
  · subst hk0
    have hd_eq : d = MvPolynomial.C (d.coeff 0) := eq_C_of_isHomogeneous_zero hdk
    have hc_ne : d.coeff 0 ≠ 0 := fun h0 ↦ hd_ne (by rw [hd_eq, h0, map_zero])
    rw [hd_eq]
    exact (IsUnit.mk0 (d.coeff 0) hc_ne).map MvPolynomial.C
  · exfalso
    have hev_eq_all : ∀ p : MvPolynomial (Fin 3) ℂ,
        MvPolynomial.eval ![0, 0] (evalZ0 p) = MvPolynomial.eval (0 : Fin 3 → ℂ) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [evalZ0]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; fin_cases i <;> simp [evalZ0]
    have hev_eq := hev_eq_all d
    have h0 : MvPolynomial.eval (0 : Fin 3 → ℂ) d = 0 := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hdeg : Finsupp.weight (1 : Fin 3 → ℕ) e = k := hdk (MvPolynomial.mem_support_iff.mp he)
      have hex : ∃ i : Fin 3, 1 ≤ e i := by
        by_contra hall; push Not at hall
        have he0 : e = 0 := Finsupp.ext fun i ↦ Nat.lt_one_iff.mp (hall i)
        rw [he0, map_zero] at hdeg; exact hk0 hdeg.symm
      rcases hex with ⟨i, hi⟩
      have hprod : (∏ j : Fin 3, (0 : Fin 3 → ℂ) j ^ e j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (by omega))
      rw [hprod, mul_zero]
    rcases hd0_unit with ⟨u, hu⟩
    have h1 := congr_arg (MvPolynomial.eval ![0, 0])
      (show evalZ0 d * ↑(u⁻¹) = 1 by rw [← hu, Units.mul_inv])
    rw [map_mul, hev_eq, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1

/-- Homogenize a 2-variable polynomial `p ∈ ℂ[x, y]` to degree `N ≥ p.totalDegree` in `ℂ[X, Y, Z]`. -/
private noncomputable def homogLift (N : ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ e ∈ p.support,
    MvPolynomial.monomial
      (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (N - (e 0 + e 1)))
      (p.coeff e)

private lemma homogLift_isHomogeneous {N : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hN : ∀ e ∈ p.support, e 0 + e 1 ≤ N) :
    (homogLift N p).IsHomogeneous N := by
  unfold homogLift
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hle := hN e he
  intro d hd
  rw [MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with h
  · subst h
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Fin.reduceEq, ↓reduceIte]
    omega
  · exact absurd rfl hd

private lemma evalZ1_monomial (d : Fin 3 →₀ ℕ) (a : ℂ) :
    evalZ1 (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) a := by
  change (MvPolynomial.aeval
    ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1, 1])
    (MvPolynomial.monomial d a) = _
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]

private lemma evalZ1_homogLift (N : ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    evalZ1 (homogLift N p) = p := by
  unfold homogLift
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [evalZ1_monomial]
  congr 2
  refine Finsupp.ext fun i ↦ ?_
  fin_cases i <;> simp

private lemma eq_zero_of_isHomogeneous_of_evalZ1_eq_zero {D : ℕ} {Q : MvPolynomial (Fin 3) ℂ}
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
      · rw [evalZ1_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro d hd hne
        rw [evalZ1_monomial, MvPolynomial.coeff_monomial]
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
        rw [ite_eq_right hne']
      · intro hnot
        have hQ0 : Q.coeff e = 0 := MvPolynomial.notMem_support_iff.mp hnot
        simp [hQ0]
    exact hcoeff_evalZ1.symm
  · by_contra hne
    exact hdeg (hQ hne)

/-- If `MvPolynomial.X j ∈ (evalZ1 FX, evalZ1 FY, evalZ1 FZ)` in `ℂ[x, y]` for homogeneous degree-3
`FX, FY, FZ`, then `∃ k, X 2 ^ k * X j ∈ (FX, FY, FZ)` in `ℂ[X, Y, Z]`. -/
lemma X2_pow_mul_X_mem_ideal_of_evalZ1 {FX FY FZ : MvPolynomial (Fin 3) ℂ}
    (hFX : FX.IsHomogeneous 3) (hFY : FY.IsHomogeneous 3) (hFZ : FZ.IsHomogeneous 3)
    (j : Fin 2)
    (hmem : MvPolynomial.X j ∈
      Ideal.span ({evalZ1 FX, evalZ1 FY, evalZ1 FZ} : Set (MvPolynomial (Fin 2) ℂ))) :
    ∃ k : ℕ, (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ k * MvPolynomial.X j.castSucc ∈
      Ideal.span ({FX, FY, FZ} : Set (MvPolynomial (Fin 3) ℂ)) := by
  have hspan : Ideal.span ({evalZ1 FX, evalZ1 FY, evalZ1 FZ} : Set (MvPolynomial (Fin 2) ℂ)) =
      Ideal.span {evalZ1 FX} ⊔ Ideal.span {evalZ1 FY} ⊔ Ideal.span {evalZ1 FZ} := by
    simp [Ideal.span_insert, sup_assoc]
  rw [hspan] at hmem
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
  rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
  rcases Ideal.mem_span_singleton.mp hu₁ with ⟨a, rfl⟩
  rcases Ideal.mem_span_singleton.mp hu₂ with ⟨b, rfl⟩
  rcases Ideal.mem_span_singleton.mp hv with ⟨c, rfl⟩
  have hrel : a * evalZ1 FX + b * evalZ1 FY + c * evalZ1 FZ = MvPolynomial.X j := by
    linear_combination hu12 + huv
  let N := max a.totalDegree (max b.totalDegree c.totalDegree)
  have hle : ∀ p : MvPolynomial (Fin 2) ℂ, p.totalDegree ≤ N → ∀ e ∈ p.support, e 0 + e 1 ≤ N := by
    intro p hp e he
    have h1 : e.sum (fun _ k ↦ k) ≤ p.totalDegree := MvPolynomial.le_totalDegree he
    have h2 : e 0 + e 1 = e.sum (fun _ k ↦ k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  let A := homogLift N a
  let B := homogLift N b
  let C := homogLift N c
  have hA : A.IsHomogeneous N := homogLift_isHomogeneous (hle a (le_max_left _ _))
  have hB : B.IsHomogeneous N := homogLift_isHomogeneous (hle b (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hC : C.IsHomogeneous N := homogLift_isHomogeneous (hle c (le_trans (le_max_right _ _) (le_max_right _ _)))
  let Q : MvPolynomial (Fin 3) ℂ :=
    A * FX + B * FY + C * FZ - MvPolynomial.X 2 ^ (N + 2) * MvPolynomial.X j.castSucc
  have hQ_hom : Q.IsHomogeneous (N + 3) := by
    refine (((hA.mul hFX).add (hB.mul hFY)).add (hC.mul hFZ)).sub ?_
    simpa [show N + 2 + 1 = N + 3 by omega] using
      ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow (N + 2)).mul
        (MvPolynomial.isHomogeneous_X ℂ j.castSucc)
  have hQ0 : evalZ1 Q = 0 := by
    simp only [Q, A, B, C, map_sub, map_add, map_mul, map_pow, evalZ1_homogLift]
    have hXj : evalZ1 (MvPolynomial.X j.castSucc) = MvPolynomial.X j := by
      fin_cases j <;> simp [evalZ1]
    have hX2 : evalZ1 (MvPolynomial.X 2) = 1 := by simp [evalZ1]
    rw [hXj, hX2, one_pow, one_mul, hrel, sub_self]
  have hQ_eq : Q = 0 := eq_zero_of_isHomogeneous_of_evalZ1_eq_zero hQ_hom hQ0
  refine ⟨N + 2, ?_⟩
  have heq : MvPolynomial.X 2 ^ (N + 2) * MvPolynomial.X j.castSucc =
      A * FX + B * FY + C * FZ := by
    dsimp only [Q] at hQ_eq; linear_combination -hQ_eq
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Ideal.mul_mem_left _ A (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ B (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ C (Ideal.subset_span (by simp)))

/-! ## 4. Main Algebraic Theorem: 1-Nodal Quartic Syzygies Are Purely Koszul -/

/-- **1-Nodal Quartic Koszul Rigidity (Normalized Coordinates, Zero Custom Axioms)**:
Let `F ∈ ℂ[X, Y, Z]` be homogeneous of degree `4` such that:
1. `[0 : 0 : 1]` is the unique singular point of `F` in `ℂℙ²` (i.e., `V(F_X, F_Y, F_Z) = {[0:0:1]}`
   in the affine chart `Z = 1`),
2. `[0 : 0 : 1]` is an ordinary node with tangents `X = 0, Y = 0` (`evalZ1 F_X - y, evalZ1 F_Y - x ∈ (x, y)²`),
3. The line `Z = 0` is transverse (`evalZ0 F_Y ≠ 0` and `IsRelPrime (evalZ0 F_X) (evalZ0 F_Y)`).

Then every homogeneous degree-3 Jacobian syzygy `(P₁, P₂, P₃)` of `F` is a **pure Koszul syzygy**:
there exist constants `c, d, e : ℂ` such that
`P₁ = e F_Y - c F_Z`, `P₂ = -e F_X - d F_Z`, `P₃ = c F_X + d F_Y`. -/
theorem nodal_quartic_syzygy_koszul {F P₁ P₂ P₃ : MvPolynomial (Fin 3) ℂ}
    (hF_hom : F.IsHomogeneous 4)
    (hP₁_hom : P₁.IsHomogeneous 3) (_hP₂_hom : P₂.IsHomogeneous 3) (hP₃_hom : P₃.IsHomogeneous 3)
    (hsyz : IsJacobianSyzygy F P₁ P₂ P₃)
    (hV : ∀ q : Fin 2 → ℂ,
      MvPolynomial.eval q (evalZ1 (MvPolynomial.pderiv 0 F)) = 0 →
      MvPolynomial.eval q (evalZ1 (MvPolynomial.pderiv 1 F)) = 0 →
      MvPolynomial.eval q (evalZ1 (MvPolynomial.pderiv 2 F)) = 0 →
      q 0 = 0 ∧ q 1 = 0)
    (hfx_lin : evalZ1 (MvPolynomial.pderiv 0 F) - MvPolynomial.X 1 ∈
      (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) ^ 2)
    (hfy_lin : evalZ1 (MvPolynomial.pderiv 1 F) - MvPolynomial.X 0 ∈
      (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) ^ 2)
    (hFY0_ne : evalZ0 (MvPolynomial.pderiv 1 F) ≠ 0)
    (hcop0 : IsRelPrime (evalZ0 (MvPolynomial.pderiv 0 F)) (evalZ0 (MvPolynomial.pderiv 1 F))) :
    ∃ c d e : ℂ,
      P₁ = MvPolynomial.C e * MvPolynomial.pderiv 1 F - MvPolynomial.C c * MvPolynomial.pderiv 2 F ∧
      P₂ = -MvPolynomial.C e * MvPolynomial.pderiv 0 F - MvPolynomial.C d * MvPolynomial.pderiv 2 F ∧
      P₃ = MvPolynomial.C c * MvPolynomial.pderiv 0 F + MvPolynomial.C d * MvPolynomial.pderiv 1 F := by
  set FX := MvPolynomial.pderiv 0 F
  set FY := MvPolynomial.pderiv 1 F
  set FZ := MvPolynomial.pderiv 2 F
  have hpd_hom : ∀ i : Fin 3, (MvPolynomial.pderiv i F).IsHomogeneous 3 := fun i e he ↦ by
    rw [MvPolynomial.coeff_pderiv] at he
    have hne : F.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have hw := hF_hom hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hw ⊢
    simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw ⊢
    fin_cases i <;> simp at hw ⊢ <;> omega
  have hFX_hom : FX.IsHomogeneous 3 := hpd_hom 0
  have hFY_hom : FY.IsHomogeneous 3 := hpd_hom 1
  have hFZ_hom : FZ.IsHomogeneous 3 := hpd_hom 2
  have hFY_ne : FY ≠ 0 := fun h ↦ hFY0_ne (by rw [h, map_zero])
  have hcop : IsRelPrime FX FY := isRelPrime_of_evalZ0 hFY_hom hFY0_ne hcop0
  -- Step 1: `X 0, X 1 ∈ (evalZ1 FX, evalZ1 FY, evalZ1 FZ)` by Nullstellensatz + idempotent maximal ideal.
  obtain ⟨hX0_aff, hX1_aff⟩ := X0_X1_mem_ideal_of_simple_node hV hfx_lin hfy_lin
  -- Step 2: Homogenize to get `X 2 ^ k * X 0 ∈ (FX, FY, FZ)` and `X 2 ^ l * X 1 ∈ (FX, FY, FZ)`.
  obtain ⟨k₀, hk₀⟩ := X2_pow_mul_X_mem_ideal_of_evalZ1 hFX_hom hFY_hom hFZ_hom 0 hX0_aff
  obtain ⟨k₁, hk₁⟩ := X2_pow_mul_X_mem_ideal_of_evalZ1 hFX_hom hFY_hom hFZ_hom 1 hX1_aff
  -- Step 3: Multiply by `P₃` and use `P₃ * FZ = -(P₁ * FX + P₂ * FY)` to land in `(FX, FY)`.
  have hmul_P3 : ∀ (Q : MvPolynomial (Fin 3) ℂ),
      Q ∈ Ideal.span ({FX, FY, FZ} : Set (MvPolynomial (Fin 3) ℂ)) →
      Q * P₃ ∈ Ideal.span ({FX, FY} : Set (MvPolynomial (Fin 3) ℂ)) := by
    intro Q hQ
    have hspan : Ideal.span ({FX, FY, FZ} : Set (MvPolynomial (Fin 3) ℂ)) =
        Ideal.span {FX} ⊔ Ideal.span {FY} ⊔ Ideal.span {FZ} := by
      simp [Ideal.span_insert, sup_assoc]
    rw [hspan] at hQ
    rcases Submodule.mem_sup.mp hQ with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
    rcases Ideal.mem_span_singleton.mp hu₁ with ⟨a, rfl⟩
    rcases Ideal.mem_span_singleton.mp hu₂ with ⟨b, rfl⟩
    rcases Ideal.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [Ideal.mem_span_pair]
    refine ⟨a * P₃ - c * P₁, b * P₃ - c * P₂, ?_⟩
    unfold IsJacobianSyzygy at hsyz
    linear_combination (hu12 + huv) * P₃ - c * hsyz
  have hX0_mem : MvPolynomial.X 0 * P₃ ∈ Ideal.span ({FX, FY} : Set (MvPolynomial (Fin 3) ℂ)) :=
    mem_ideal_of_X2_pow_mul_mem_ideal hFY0_ne hcop0 k₀
      (by simpa [mul_assoc] using hmul_P3 _ hk₀)
  have hX1_mem : MvPolynomial.X 1 * P₃ ∈ Ideal.span ({FX, FY} : Set (MvPolynomial (Fin 3) ℂ)) :=
    mem_ideal_of_X2_pow_mul_mem_ideal hFY0_ne hcop0 k₁
      (by simpa [mul_assoc] using hmul_P3 _ hk₁)
  -- Step 4: `P₃ = C c * FX + C d * FY` by `mem_span_of_X0_X1_mul_mem_ideal`.
  obtain ⟨c, d, hP₃⟩ := mem_span_of_X0_X1_mul_mem_ideal hFX_hom hFY_hom hP₃_hom hFY_ne hcop hX0_mem hX1_mem
  -- Step 5: Substitute `P₃` into `hsyz` to obtain `(P₁ + c FZ) * FX = -(P₂ + d FZ) * FY`.
  have hrel : (P₁ + MvPolynomial.C c * FZ) * FX = -(P₂ + MvPolynomial.C d * FZ) * FY := by
    unfold IsJacobianSyzygy at hsyz
    linear_combination hsyz - hP₃ * FZ
  have hFY_dvd : FY ∣ (P₁ + MvPolynomial.C c * FZ) :=
    dvd_of_dvd_mul_right_of_isRelPrime hFY_ne hcop.symm ⟨-(P₂ + MvPolynomial.C d * FZ), by linear_combination hrel⟩
  rcases hFY_dvd with ⟨E, hE⟩
  have hP1c_hom : (P₁ + MvPolynomial.C c * FZ).IsHomogeneous 3 :=
    hP₁_hom.add (by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul hFZ_hom)
  have hE_const : ∃ e : ℂ, E = MvPolynomial.C e := by
    by_cases h0 : P₁ + MvPolynomial.C c * FZ = 0
    · refine ⟨0, ?_⟩
      have hE0 : E = 0 := (mul_eq_zero.mp (h0 ▸ hE).symm).resolve_left hFY_ne
      simp [hE0]
    · obtain ⟨k, hEk⟩ := isHomogeneous_of_dvd_homogeneous hP1c_hom h0
        ⟨FY, hE.trans (mul_comm _ _)⟩
      have hmul := hFY_hom.mul hEk
      obtain ⟨ex, hex⟩ := MvPolynomial.support_nonempty.mpr h0
      have hk0 : k = 0 := by
        have h1 := hP1c_hom (MvPolynomial.mem_support_iff.mp hex)
        have h2 := hmul (MvPolynomial.mem_support_iff.mp (hE ▸ hex))
        omega
      rw [hk0] at hEk
      exact ⟨E.coeff 0, eq_C_of_isHomogeneous_zero hEk⟩
  rcases hE_const with ⟨e, rfl⟩
  refine ⟨c, d, e, ?_, ?_, hP₃⟩
  · linear_combination hE
  · have hmul : (P₂ + MvPolynomial.C d * FZ + MvPolynomial.C e * FX) * FY = 0 := by
      linear_combination hrel - hE * FX
    have h0 := (mul_eq_zero.mp hmul).resolve_right hFY_ne
    linear_combination h0

/-- Every Koszul degree-3 syzygy of a homogeneous degree-4 polynomial `F` induces the rational
first-integral 1-form `L dF - 4 F dL` for `L = (-d) X + c Y + e Z`. -/
theorem formOfSyzygy_of_koszul_quartic {F P₁ P₂ P₃ : MvPolynomial (Fin 3) ℂ}
    (hF_hom : F.IsHomogeneous 4)
    {c d e : ℂ}
    (hP₁ : P₁ = MvPolynomial.C e * MvPolynomial.pderiv 1 F -
      MvPolynomial.C c * MvPolynomial.pderiv 2 F)
    (hP₂ : P₂ = -MvPolynomial.C e * MvPolynomial.pderiv 0 F -
      MvPolynomial.C d * MvPolynomial.pderiv 2 F)
    (hP₃ : P₃ = MvPolynomial.C c * MvPolynomial.pderiv 0 F +
      MvPolynomial.C d * MvPolynomial.pderiv 1 F) :
    let L : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.C d * MvPolynomial.X 0 +
      MvPolynomial.C (-c) * MvPolynomial.X 1 +
      MvPolynomial.C (-e) * MvPolynomial.X 2
    formOfSyzygy P₁ P₂ P₃ =
      (L * MvPolynomial.pderiv 0 F - ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F * MvPolynomial.C d,
       L * MvPolynomial.pderiv 1 F - ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F * MvPolynomial.C (-c),
       L * MvPolynomial.pderiv 2 F - ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F * MvPolynomial.C (-e)) := by
  intro L
  have heuler : MvPolynomial.X 0 * MvPolynomial.pderiv 0 F +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 F +
      MvPolynomial.X 2 * MvPolynomial.pderiv 2 F =
      ((4 : ℕ) : MvPolynomial (Fin 3) ℂ) * F := by
    simpa [Fin.sum_univ_three] using prop_5_1_euler_homogeneous F 4 hF_hom
  unfold formOfSyzygy
  rw [hP₁, hP₂, hP₃]
  dsimp only [L]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [map_neg]; linear_combination -MvPolynomial.C d * heuler
  · simp only [map_neg]; linear_combination MvPolynomial.C c * heuler
  · simp only [map_neg]; linear_combination MvPolynomial.C e * heuler

/-! ## 5. Formal Nodal-Branch Pencils (Dicriticality When `L` Is a Nodal Tangent) -/

/-- Recursive coefficient sequence `c_t : ℕ → ℂ` solving
`x * (x * u_t(x)) + g(x, x * u_t(x)) + t * x^4 = 0` where `g ∈ ℂ[x, y]` vanishes in total degree `< 3`. -/
noncomputable def nodalBranchCoeff (g : MvPolynomial (Fin 2) ℂ) (t : ℂ) : ℕ → ℂ :=
  fun n ↦ Nat.strongRecOn (motive := fun _ ↦ ℂ) n fun n ih ↦
    -(if n = 2 then t else 0) -
      ∑ e ∈ g.support,
        if _h : e 0 + e 1 ≤ n + 2 then
          g.coeff e *
            PowerSeries.coeff (n + 2 - (e 0 + e 1))
              ((PowerSeries.mk fun j ↦ if hj : j < n then ih j hj else 0) ^ e 1)
        else 0

/-- Formal power series `u_t(x) = ∑ n, nodalBranchCoeff g t n * x^n`. -/
noncomputable def nodalBranchSeries (g : MvPolynomial (Fin 2) ℂ) (t : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (nodalBranchCoeff g t)

private lemma nodalBranchCoeff_eq (g : MvPolynomial (Fin 2) ℂ) (t : ℂ) (n : ℕ) :
    nodalBranchCoeff g t n =
      -(if n = 2 then t else 0) -
        ∑ e ∈ g.support,
          if e 0 + e 1 ≤ n + 2 then
            g.coeff e *
              PowerSeries.coeff (n + 2 - (e 0 + e 1))
                ((PowerSeries.mk fun j ↦ if j < n then nodalBranchCoeff g t j else 0) ^ e 1)
          else 0 := by
  conv_lhs => unfold nodalBranchCoeff
  rw [Nat.strongRecOn, WellFounded.fix_eq]
  rfl

lemma nodalBranchCoeff_zero (g : MvPolynomial (Fin 2) ℂ)
    (hg : ∀ e ∈ g.support, 3 ≤ e 0 + e 1) (t : ℂ) :
    nodalBranchCoeff g t 0 = 0 := by
  rw [nodalBranchCoeff_eq]
  simp only [OfNat.zero_ne_ofNat, ↓reduceIte, neg_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have h3 := hg e he
  rw [ite_eq_right (by omega)]

lemma nodalBranchCoeff_one_indep (g : MvPolynomial (Fin 2) ℂ)
    (hg : ∀ e ∈ g.support, 3 ≤ e 0 + e 1) (t₁ t₂ : ℂ) :
    nodalBranchCoeff g t₁ 1 = nodalBranchCoeff g t₂ 1 := by
  rw [nodalBranchCoeff_eq, nodalBranchCoeff_eq]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with h
  · congr 3
    ext j
    simp only [PowerSeries.coeff_mk]
    split_ifs with hj
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [nodalBranchCoeff_zero g hg t₁, nodalBranchCoeff_zero g hg t₂]
    · rfl
  · rfl

/-- Distinct parameters `t₁ ≠ t₂` produce distinct formal branches `u_{t₁} ≠ u_{t₂}` (differing
already at the `x²` coefficient: `c_{t₁}(2) - c_{t₂}(2) = -(t₁ - t₂)`). -/
lemma nodalBranchSeries_injective (g : MvPolynomial (Fin 2) ℂ)
    (hg : ∀ e ∈ g.support, 3 ≤ e 0 + e 1) :
    Function.Injective (nodalBranchSeries g) := by
  intro t₁ t₂ hEq
  have h2 := congr_arg (PowerSeries.coeff 2) hEq
  simp only [nodalBranchSeries, PowerSeries.coeff_mk] at h2
  rw [nodalBranchCoeff_eq g t₁ 2, nodalBranchCoeff_eq g t₂ 2] at h2
  have hsum_eq :
      (∑ e ∈ g.support,
        if e 0 + e 1 ≤ 2 + 2 then
          g.coeff e * PowerSeries.coeff (2 + 2 - (e 0 + e 1))
            ((PowerSeries.mk fun j ↦ if j < 2 then nodalBranchCoeff g t₁ j else 0) ^ e 1)
        else 0) =
      (∑ e ∈ g.support,
        if e 0 + e 1 ≤ 2 + 2 then
          g.coeff e * PowerSeries.coeff (2 + 2 - (e 0 + e 1))
            ((PowerSeries.mk fun j ↦ if j < 2 then nodalBranchCoeff g t₂ j else 0) ^ e 1)
        else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with h
    · congr 3
      ext j
      simp only [PowerSeries.coeff_mk]
      split_ifs with hj
      · interval_cases j
        · rw [nodalBranchCoeff_zero g hg t₁, nodalBranchCoeff_zero g hg t₂]
        · exact nodalBranchCoeff_one_indep g hg t₁ t₂
      · rfl
    · rfl
  simp only [↓reduceIte, hsum_eq] at h2
  linear_combination -h2

/-- Truncation of a power series preserves `coeff k` of `u ^ d` for all `k < n`. -/
private lemma coeff_pow_trunc_eq {u v : PowerSeries ℂ} {n : ℕ}
    (h : ∀ j < n, PowerSeries.coeff j u = PowerSeries.coeff j v) :
    ∀ d k : ℕ, k < n → PowerSeries.coeff k (u ^ d) = PowerSeries.coeff k (v ^ d) := by
  intro d
  induction d with
  | zero => intro k _; simp
  | succ d ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

/-- The formal branch `y = x * nodalBranchSeries g t` solves `x * y + g(x, y) + t * x^4 = 0`. -/
lemma eval_nodalBranchSeries_eq_zero (g : MvPolynomial (Fin 2) ℂ)
    (hg : ∀ e ∈ g.support, 3 ≤ e 0 + e 1) (t : ℂ) :
    let u := nodalBranchSeries g t
    PowerSeries.X ^ 2 * u +
      (∑ e ∈ g.support,
        PowerSeries.C (g.coeff e) * PowerSeries.X ^ (e 0 + e 1) * u ^ e 1) +
      PowerSeries.C t * PowerSeries.X ^ 4 = 0 := by
  intro u
  ext m
  rw [map_zero, map_add, map_add, PowerSeries.coeff_X_pow_mul', map_sum,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hm2 : 2 ≤ m
  · rw [ite_eq_left hm2]
    set n := m - 2
    have hm_eq : m = n + 2 := by omega
    rw [hm_eq]
    have hu_n : PowerSeries.coeff n u = nodalBranchCoeff g t n := by
      simp [u, nodalBranchSeries]
    rw [hu_n, nodalBranchCoeff_eq g t n]
    have hsum :
        (∑ e ∈ g.support,
          PowerSeries.coeff (n + 2)
            (PowerSeries.C (g.coeff e) * PowerSeries.X ^ (e 0 + e 1) * u ^ e 1)) =
        ∑ e ∈ g.support,
          if e 0 + e 1 ≤ n + 2 then
            g.coeff e *
              PowerSeries.coeff (n + 2 - (e 0 + e 1))
                ((PowerSeries.mk fun j ↦ if j < n then nodalBranchCoeff g t j else 0) ^ e 1)
          else 0 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · congr 1
        have h3 := hg e he
        refine coeff_pow_trunc_eq (n := n) (fun j hj ↦ ?_) (e 1) (n + 2 - (e 0 + e 1)) (by omega)
        simp [u, nodalBranchSeries, hj]
      · rw [mul_zero]
    rw [hsum]
    by_cases hn2 : n = 2
    · rw [hn2]; simp
    · have hne4 : n + 2 ≠ 4 := by omega
      simp [hn2, hne4]
  · rw [ite_eq_right hm2]
    have hsum0 : (∑ e ∈ g.support,
        PowerSeries.coeff m (PowerSeries.C (g.coeff e) * PowerSeries.X ^ (e 0 + e 1) * u ^ e 1)) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have h3 := hg e he
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega),
        mul_zero]
    rw [hsum0, ite_eq_right (by omega : m ≠ 4)]
    simp

/-- Any formal power series `p ∈ ℂ[[x, y]]` with `p(0, 0) = 0` and `coeff (0, 1) p ≠ 0` is
irreducible. -/
private lemma irreducible_of_y_linear (p : MvPowerSeries (Fin 2) ℂ)
    (hp0 : MvPowerSeries.constantCoeff p = 0)
    (hp1 : MvPowerSeries.coeff (Finsupp.single 1 1) p ≠ 0) :
    Irreducible p := by
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · intro hu
    have := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
    exact this.ne_zero hp0
  · have hcc : MvPowerSeries.constantCoeff a * MvPowerSeries.constantCoeff b = 0 := by
      rw [← map_mul, ← hab, hp0]
    by_cases ha : MvPowerSeries.constantCoeff a = 0
    · by_cases hb : MvPowerSeries.constantCoeff b = 0
      · exfalso; apply hp1
        rw [hab, MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have h10 : x.1 0 = 0 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx; simp at this; omega
        have h20 : x.2 0 = 0 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx; simp at this; omega
        have h12 : x.1 1 + x.2 1 = 1 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx; simpa using this
        have hcases : x.1 1 = 0 ∨ x.2 1 = 0 := by omega
        rcases hcases with h1 | h2
        · have hx1 : x.1 = 0 := by ext i; fin_cases i <;> simp [h10, h1]
          rw [hx1, MvPowerSeries.coeff_zero_eq_constantCoeff, ha, zero_mul]
        · have hx2 : x.2 = 0 := by ext i; fin_cases i <;> simp [h20, h2]
          rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, hb, mul_zero]
      · right; exact (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hb)
    · left; exact (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr ha)

/-- Projection `ℂ[[x, y]] →+* ℂ[[x]]` sending `y ↦ 0` and `x ↦ x`. -/
private noncomputable def projX0 : MvPowerSeries (Fin 2) ℂ →+* PowerSeries ℂ where
  toFun f := PowerSeries.mk fun n ↦ MvPowerSeries.coeff (Finsupp.single 0 n) f
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · have hne : Finsupp.single (0 : Fin 2) n ≠ 0 := fun h ↦
        hn (by have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simpa using this)
      simp [hn, hne]
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_bij
      (fun x _ ↦ (x.1 0, x.2 0))
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_)
      (fun y hy ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      have h0 := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 0) hx
      simpa using h0
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      have hx1_1 : x₁.1 1 = 0 ∧ x₁.2 1 = 0 := by
        have h := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 1) hx₁
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
        omega
      have hx2_1 : x₂.1 1 = 0 ∧ x₂.2 1 = 0 := by
        have h := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 1) hx₂
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
        omega
      have hfst : x₁.1 0 = x₂.1 0 := congr_arg Prod.fst hEq
      have hsnd : x₁.2 0 = x₂.2 0 := congr_arg Prod.snd hEq
      exact Prod.ext
        (Finsupp.ext fun i ↦ by fin_cases i <;> simp [hfst, hx1_1.1, hx2_1.1])
        (Finsupp.ext fun i ↦ by fin_cases i <;> simp [hsnd, hx1_1.2, hx2_1.2])
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      refine ⟨(Finsupp.single 0 y.1, Finsupp.single 0 y.2), ?_, by simp⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i <;> simp [hy]
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hx1 : x.1 1 = 0 ∧ x.2 1 = 0 := by
        have h := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 1) hx
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
        omega
      have h1 : x.1 = Finsupp.single 0 (x.1 0) :=
        Finsupp.ext fun i ↦ by fin_cases i <;> simp [hx1.1]
      have h2 : x.2 = Finsupp.single 0 (x.2 0) :=
        Finsupp.ext fun i ↦ by fin_cases i <;> simp [hx1.2]
      rw [h1, h2]
      simp
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

private lemma projX0_embedX0 (φ : PowerSeries ℂ) : projX0 (embedX0 φ) = φ := by
  ext n; simp [projX0, coeff_embedX0]

private lemma projX0_C (c : ℂ) : projX0 (MvPowerSeries.C c) = PowerSeries.C c := by
  ext n
  simp only [projX0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst hn; simp
  · have hne : Finsupp.single (0 : Fin 2) n ≠ 0 := fun h ↦
      hn (by have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simpa using this)
    simp [hn, hne]

private lemma projX0_X0 : projX0 (MvPowerSeries.X 0) = PowerSeries.X := by
  ext n
  simp only [projX0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_X, coeff_X_eq]
  by_cases hn : n = 1
  · subst hn; simp
  · have hne : Finsupp.single (0 : Fin 2) n ≠ Finsupp.single 0 1 := fun h ↦
      hn (by have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simpa using this)
    simp [hn, hne]

private lemma subst_embedX0_of_X0 {Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (hΨ : MvPowerSeries.HasSubst Ψ) (hΨ0 : Ψ 0 = MvPowerSeries.X 0) (φ : PowerSeries ℂ) :
    MvPowerSeries.subst Ψ (embedX0 φ) = embedX0 φ := by
  ext e
  rw [MvPowerSeries.coeff_subst hΨ, coeff_embedX0]
  by_cases he1 : e 1 = 0
  · rw [ite_eq_left he1, finsum_eq_single _ (Finsupp.single 0 (e 0))]
    · rw [coeff_embedX0]
      simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        Finsupp.single_eq_same, smul_eq_mul]
      rw [fin2_finsupp_prod _ _ (fun _ ↦ pow_zero _)]
      simp only [Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pow_zero, mul_one, hΨ0, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
      have hfmt : Finsupp.single (0 : Fin 2) (e 0) = e :=
        Finsupp.ext fun j ↦ by fin_cases j <;> simp [he1]
      rw [hfmt]; simp
    · intro a ha
      by_cases ha1 : a 1 = 0
      · have ha0 : a 0 ≠ e 0 := fun h0 ↦ ha (Finsupp.ext fun j ↦ by fin_cases j <;> simp [h0, ha1])
        rw [fin2_finsupp_prod a _ (fun _ ↦ pow_zero _), ha1, pow_zero, mul_one]
        simp only [hΨ0, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
        have hne' : e ≠ Finsupp.single (0 : Fin 2) (a 0) := fun h ↦
          ha0 (by have := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h; simpa using this.symm)
        rw [ite_eq_right hne', smul_zero]
      · rw [coeff_embedX0, ite_eq_right ha1, zero_smul]
  · rw [ite_eq_right he1]
    refine finsum_eq_zero_of_forall_eq_zero fun a ↦ ?_
    by_cases ha1 : a 1 = 0
    · rw [fin2_finsupp_prod a _ (fun _ ↦ pow_zero _), ha1, pow_zero, mul_one]
      simp only [hΨ0, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
      have hne' : e ≠ Finsupp.single (0 : Fin 2) (a 0) := fun h ↦ he1 (by rw [h]; simp)
      rw [ite_eq_right hne', smul_zero]
    · rw [coeff_embedX0, ite_eq_right ha1, zero_smul]

private lemma hasSubst_evalCurve {φ : PowerSeries ℂ}
    (hφ0 : PowerSeries.constantCoeff φ = 0) :
    MvPowerSeries.HasSubst ![MvPowerSeries.X 0, embedX0 φ] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    fin_cases i
    · change MvPowerSeries.constantCoeff (MvPowerSeries.X 0) = 0; simp
    · change MvPowerSeries.constantCoeff (embedX0 φ) = 0
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_embedX0]
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hφ0]

private noncomputable def evalCurveHom {φ : PowerSeries ℂ}
    (hφ0 : PowerSeries.constantCoeff φ = 0) :
    MvPowerSeries (Fin 2) ℂ →+* PowerSeries ℂ :=
  projX0.comp (MvPowerSeries.substAlgHom (R := ℂ) (hasSubst_evalCurve hφ0)).toRingHom

private lemma evalCurveHom_apply {φ : PowerSeries ℂ}
    (hφ0 : PowerSeries.constantCoeff φ = 0) (h : MvPowerSeries (Fin 2) ℂ) :
    evalCurveHom hφ0 h = evalCurve h φ := by
  ext n
  simp [evalCurveHom, projX0, evalCurve]

private lemma evalCurveHom_C {φ : PowerSeries ℂ}
    (hφ0 : PowerSeries.constantCoeff φ = 0) (c : ℂ) :
    evalCurveHom hφ0 (MvPowerSeries.C c) = PowerSeries.C c := by
  simp only [evalCurveHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hC : MvPowerSeries.substAlgHom (R := ℂ) (hasSubst_evalCurve hφ0)
      (MvPowerSeries.C c) = MvPowerSeries.C c := AlgHom.commutes _ c
  rw [hC, projX0_C]

private lemma evalCurveHom_X0 {φ : PowerSeries ℂ}
    (hφ0 : PowerSeries.constantCoeff φ = 0) :
    evalCurveHom hφ0 (MvPowerSeries.X 0) = PowerSeries.X := by
  simp only [evalCurveHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.substAlgHom_X, Matrix.cons_val_zero, projX0_X0]

private lemma evalCurveHom_X1 {φ : PowerSeries ℂ}
    (hφ0 : PowerSeries.constantCoeff φ = 0) :
    evalCurveHom hφ0 (MvPowerSeries.X 1) = φ := by
  simp only [evalCurveHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.substAlgHom_X, Matrix.cons_val_one, Matrix.cons_val_zero, projX0_embedX0]

private lemma evalCurveHom_embedX0 {φ : PowerSeries ℂ}
    (hφ0 : PowerSeries.constantCoeff φ = 0) (ψ : PowerSeries ℂ) :
    evalCurveHom hφ0 (embedX0 ψ) = ψ := by
  simp only [evalCurveHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.substAlgHom_apply]
  rw [subst_embedX0_of_X0 (hasSubst_evalCurve hφ0) rfl ψ, projX0_embedX0]

/-- For any `φ ∈ ℂ[[x]]` with `φ(0) = 0` and any `h ∈ ℂ[[x, y]]`, if `evalCurve h φ = 0` then
`(X 1 - embedX0 φ) ∣ h`. -/
lemma X1_sub_embedX0_dvd_of_evalCurve_eq_zero {φ : PowerSeries ℂ}
    (hφ0 : PowerSeries.constantCoeff φ = 0) {h : MvPowerSeries (Fin 2) ℂ}
    (hev : evalCurve h φ = 0) :
    (MvPowerSeries.X 1 - embedX0 φ) ∣ h := by
  let Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![MvPowerSeries.X 0, MvPowerSeries.X 1 + embedX0 φ]
  let Ψinv : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![MvPowerSeries.X 0, MvPowerSeries.X 1 - embedX0 φ]
  let Ψ₀ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![MvPowerSeries.X 0, embedX0 φ]
  have hcc_emb : MvPowerSeries.constantCoeff (embedX0 φ) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_embedX0]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hφ0]
  have hΨ : MvPowerSeries.HasSubst Ψ := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    fin_cases i <;> simp [Ψ, hcc_emb]
  have hΨinv : MvPowerSeries.HasSubst Ψinv := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    fin_cases i <;> simp [Ψinv, hcc_emb]
  have hΨ₀ : MvPowerSeries.HasSubst Ψ₀ := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    fin_cases i <;> simp [Ψ₀, hcc_emb]
  -- Show `X 1 ∣ subst Ψ h`, i.e., `∀ n, coeff (single 0 n) (subst Ψ h) = 0`.
  have hX1_dvd : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) ∣ MvPowerSeries.subst Ψ h := by
    have hcoeff : ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.single 0 n) (MvPowerSeries.subst Ψ h) = 0 := by
      intro n
      have h1 : MvPowerSeries.coeff (Finsupp.single 0 n) (MvPowerSeries.subst Ψ h) =
          PowerSeries.coeff n (evalCurve h φ) := by
        rw [MvPowerSeries.coeff_subst hΨ]
        unfold evalCurve
        rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_subst hΨ₀]
        refine finsum_congr fun e ↦ ?_
        congr 1
        rw [fin2_finsupp_prod e _ (fun _ ↦ pow_zero _),
          fin2_finsupp_prod e _ (fun _ ↦ pow_zero _)]
        simp only [Ψ, Ψ₀, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hbin : (MvPowerSeries.X 1 + embedX0 φ) ^ e 1 =
            (embedX0 φ) ^ e 1 + MvPowerSeries.X 1 *
              (∑ j ∈ Finset.range (e 1),
                (MvPowerSeries.X 1 + embedX0 φ) ^ j * (embedX0 φ) ^ (e 1 - 1 - j)) := by
          induction (e 1) with
          | zero => simp
          | succ k ih =>
            have hsum_split :
                ∑ j ∈ Finset.range (k + 1),
                  (MvPowerSeries.X 1 + embedX0 φ) ^ j * embedX0 φ ^ (k - j) =
                (∑ j ∈ Finset.range k,
                  (MvPowerSeries.X 1 + embedX0 φ) ^ j * embedX0 φ ^ (k - 1 - j)) * embedX0 φ +
                (MvPowerSeries.X 1 + embedX0 φ) ^ k := by
              rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              rw [mul_assoc, ← pow_succ, show k - 1 - j + 1 = k - j by omega]
            simp only [Nat.add_sub_cancel]
            rw [pow_succ, pow_succ, hsum_split]
            linear_combination embedX0 φ * ih
        rw [hbin, mul_add, map_add]
        set S : MvPowerSeries (Fin 2) ℂ :=
          ∑ j ∈ Finset.range (e 1),
            (MvPowerSeries.X 1 + embedX0 φ) ^ j * embedX0 φ ^ (e 1 - 1 - j)
        have hzero : MvPowerSeries.coeff (Finsupp.single 0 n)
            (MvPowerSeries.X 0 ^ e 0 * (MvPowerSeries.X 1 * S)) = 0 := by
          rw [show MvPowerSeries.X 0 ^ e 0 * (MvPowerSeries.X 1 * S) =
            (MvPowerSeries.X 0 ^ e 0 * S) * MvPowerSeries.X 1 by ring, coeff_mul_X_eq]
          have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 n) := by
            intro h; have := h 1; simp at this
          rw [ite_eq_right hnot]
        rw [hzero, add_zero]
      rw [h1, hev, map_zero]
    let q0 : MvPowerSeries (Fin 2) ℂ :=
      fun e ↦ MvPowerSeries.coeff (e + Finsupp.single (1 : Fin 2) 1) (MvPowerSeries.subst Ψ h)
    refine ⟨q0, ?_⟩
    ext e
    rw [mul_comm, coeff_mul_X_eq]
    by_cases h1 : Finsupp.single (1 : Fin 2) 1 ≤ e
    · rw [ite_eq_left h1]
      have he_eq : e = (e - Finsupp.single (1 : Fin 2) 1) + Finsupp.single (1 : Fin 2) 1 := by
        refine Finsupp.ext fun i ↦ ?_
        fin_cases i
        · simp
        · have he1 : 1 ≤ e 1 := by simpa using h1 1
          simp; omega
      change MvPowerSeries.coeff e (MvPowerSeries.subst Ψ h) =
        MvPowerSeries.coeff ((e - Finsupp.single (1 : Fin 2) 1) + Finsupp.single (1 : Fin 2) 1)
          (MvPowerSeries.subst Ψ h)
      rw [← he_eq]
    · rw [ite_eq_right h1]
      have he1 : e 1 = 0 := by
        by_contra hne; apply h1; intro i; fin_cases i
        · simp
        · simp; omega
      have hfmt : e = Finsupp.single (0 : Fin 2) (e 0) :=
        Finsupp.ext fun i ↦ by fin_cases i <;> simp [he1]
      rw [hfmt]; exact hcoeff (e 0)
  rcases hX1_dvd with ⟨q, hq⟩
  refine ⟨MvPowerSeries.subst Ψinv q, ?_⟩
  have h1 := congr_arg (MvPowerSeries.substAlgHom (R := ℂ) hΨinv) hq
  rw [map_mul, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.substAlgHom_apply] at h1
  simp only [Ψinv, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hcomp : MvPowerSeries.subst Ψinv (MvPowerSeries.subst Ψ h) = h := by
    rw [MvPowerSeries.subst_comp_subst_apply hΨ hΨinv]
    have hid : (fun i : Fin 2 ↦ MvPowerSeries.subst Ψinv (Ψ i)) = MvPowerSeries.X := by
      funext i; fin_cases i
      · change MvPowerSeries.subst Ψinv (MvPowerSeries.X 0) = MvPowerSeries.X 0
        rw [MvPowerSeries.subst_X hΨinv]; rfl
      · change MvPowerSeries.subst Ψinv (MvPowerSeries.X 1 + embedX0 φ) = MvPowerSeries.X 1
        rw [← MvPowerSeries.substAlgHom_apply hΨinv, map_add, MvPowerSeries.substAlgHom_X,
          MvPowerSeries.substAlgHom_apply, subst_embedX0_of_X0 hΨinv rfl φ]
        change (MvPowerSeries.X 1 - embedX0 φ) + embedX0 φ = MvPowerSeries.X 1
        ring
    rw [hid]
    ext e
    rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp),
      finsum_eq_single _ e]
    · rw [fin2_finsupp_prod e _ (fun _ ↦ pow_zero _), MvPowerSeries.X_pow_eq,
        MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul,
        MvPowerSeries.coeff_monomial]
      have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e :=
        Finsupp.ext fun j ↦ by fin_cases j <;> simp
      rw [hfmt, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro d hd
      rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _), MvPowerSeries.X_pow_eq,
        MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul,
        MvPowerSeries.coeff_monomial]
      have hfmt : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d :=
        Finsupp.ext fun j ↦ by fin_cases j <;> simp
      rw [hfmt, ite_eq_right (Ne.symm hd), smul_zero]
  rwa [hcomp] at h1

private lemma mvPolyToPSAlgHom_X (i : Fin 2) :
    mvPolyToPSAlgHom (MvPolynomial.X i) = MvPowerSeries.X i := by
  ext e
  change (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.X i)
  rw [MvPolynomial.coeff_X, coeff_X_eq]
  simp [eq_comm]

private lemma mvPolyToPSAlgHom_C (c : ℂ) :
    mvPolyToPSAlgHom (MvPolynomial.C c) = MvPowerSeries.C c := by
  ext e
  change (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff e = MvPowerSeries.coeff e (MvPowerSeries.C c)
  rw [MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
  simp [eq_comm]

private lemma mvPolyToPSAlgHom_pderiv (i : Fin 2) (p : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPSAlgHom (MvPolynomial.pderiv i p) = psDeriv i (mvPolyToPSAlgHom p) := by
  ext e
  change (MvPolynomial.pderiv i p).coeff e = MvPowerSeries.coeff e (psDeriv i (mvPolyToPowerSeries p))
  rw [MvPolynomial.coeff_pderiv, coeff_psDeriv]
  push_cast
  rw [mul_comm]
  rfl

/-- **Nodal Tangent-Line Dicriticality (Zero Custom Axioms)**:
If `f₀ = x y + g(x, y) ∈ ℂ[x, y]` with `g` vanishing in total degree `< 3`, and
`A = x f₀_x - 4 f₀`, `B = x f₀_y` (the affine chart of `ω = X dF - 4 F dX` at the node `(0, 0)`),
then `(A, B)` is **dicritical** (`¬ IsNonDicriticalGerm A B`), witnessed by the infinite family
of distinct irreducible formal branches `p_t = y - x u_t(x)` (`t ∈ ℂ`) of `f₀ + t x^4 = 0`. -/
theorem nodal_tangent_line_dicritical (g : MvPolynomial (Fin 2) ℂ)
    (hg : ∀ e ∈ g.support, 3 ≤ e 0 + e 1) :
    let f₀ : MvPowerSeries (Fin 2) ℂ :=
      mvPolyToPowerSeries (MvPolynomial.X 0 * MvPolynomial.X 1 + g)
    let A : MvPowerSeries (Fin 2) ℂ := MvPowerSeries.X 0 * psDeriv 0 f₀ - 4 * f₀
    let B : MvPowerSeries (Fin 2) ℂ := MvPowerSeries.X 0 * psDeriv 1 f₀
    ¬ IsNonDicriticalGerm A B := by
  intro f₀ A B hnd
  let pOf : ℂ → MvPowerSeries (Fin 2) ℂ := fun t ↦
    MvPowerSeries.X 1 - embedX0 (PowerSeries.X * nodalBranchSeries g t)
  have hφ0 : ∀ t : ℂ, PowerSeries.constantCoeff (PowerSeries.X * nodalBranchSeries g t) = 0 := by
    intro t; simp
  have hmem : ∀ t : ℂ, Ideal.span {pOf t} ∈
      { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
        ∃ h : MvPowerSeries (Fin 2) ℂ,
          Irreducible h ∧
          MvPowerSeries.constantCoeff h = 0 ∧
          h ∣ (A * psDeriv 1 h - B * psDeriv 0 h) ∧
          I = Ideal.span {h} } := by
    intro t
    set u := nodalBranchSeries g t
    set φ := PowerSeries.X * u
    set pt := pOf t
    have hpt0 : MvPowerSeries.constantCoeff pt = 0 := by
      simp only [pt, pOf, map_sub, MvPowerSeries.constantCoeff_X,
        ← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_embedX0,
        Finsupp.zero_apply, ↓reduceIte, PowerSeries.coeff_zero_eq_constantCoeff,
        hφ0 t, sub_self]
    have hpt1 : MvPowerSeries.coeff (Finsupp.single 1 1) pt = 1 := by
      simp only [pt, pOf, map_sub, coeff_X_eq, coeff_embedX0]
      simp [Finsupp.single_eq_same]
    have hpt_irr : Irreducible pt :=
      irreducible_of_y_linear pt hpt0 (by rw [hpt1]; exact one_ne_zero)
    let ft : MvPowerSeries (Fin 2) ℂ := f₀ + MvPowerSeries.C t * MvPowerSeries.X 0 ^ 4
    let E := evalCurveHom (hφ0 t)
    have hE_pt : E pt = 0 := by
      simp only [E, pt, pOf, map_sub, evalCurveHom_X1, evalCurveHom_embedX0, sub_self]
    have hev_ft : evalCurve ft φ = 0 := by
      rw [← evalCurveHom_apply (hφ0 t)]
      have h1 : E ft =
          PowerSeries.X ^ 2 * u +
            (∑ e ∈ g.support, PowerSeries.C (g.coeff e) * PowerSeries.X ^ (e 0 + e 1) * u ^ e 1) +
            PowerSeries.C t * PowerSeries.X ^ 4 := by
        have hf0_eq : f₀ = MvPowerSeries.X 0 * MvPowerSeries.X 1 + mvPolyToPSAlgHom g := by
          change mvPolyToPSAlgHom (MvPolynomial.X 0 * MvPolynomial.X 1 + g) = _
          rw [map_add, map_mul, mvPolyToPSAlgHom_X, mvPolyToPSAlgHom_X]
        dsimp only [ft]
        rw [hf0_eq, map_add, map_add, map_mul, map_mul, map_pow,
          evalCurveHom_X0, evalCurveHom_X1, evalCurveHom_C]
        have hg_ev : E (mvPolyToPSAlgHom g) =
            ∑ e ∈ g.support, PowerSeries.C (g.coeff e) * PowerSeries.X ^ (e 0 + e 1) * u ^ e 1 := by
          conv_lhs => rw [g.as_sum]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [MvPolynomial.monomial_eq, map_mul, map_mul,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
            map_mul, map_pow, map_pow, mvPolyToPSAlgHom_X, mvPolyToPSAlgHom_X,
            mvPolyToPSAlgHom_C, map_mul, map_pow, map_pow,
            evalCurveHom_C, evalCurveHom_X0, evalCurveHom_X1]
          simp only [mul_pow, pow_add]
          ring
        rw [hg_ev]
        ring
      rw [h1]
      exact eval_nodalBranchSeries_eq_zero g hg t
    obtain ⟨qt, hft_eq⟩ := X1_sub_embedX0_dvd_of_evalCurve_eq_zero (hφ0 t) hev_ft
    have hft_inv : A * psDeriv 1 ft - B * psDeriv 0 ft = -4 * psDeriv 1 f₀ * ft := by
      have hd1 : psDeriv 1 ft = psDeriv 1 f₀ := by
        simp [ft, psDeriv_add, psDeriv_C_mul, psDeriv_pow, psDeriv_X]
      have hd0 : psDeriv 0 ft = psDeriv 0 f₀ + MvPowerSeries.C (4 * t) * MvPowerSeries.X 0 ^ 3 := by
        rw [show ft = f₀ + MvPowerSeries.C t * MvPowerSeries.X 0 ^ 4 from rfl,
          psDeriv_add, psDeriv_C_mul, psDeriv_pow, psDeriv_X]
        simp only [↓reduceIte, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
        ring
      rw [hd1, hd0]
      dsimp only [A, B, ft]
      have h4t : MvPowerSeries.C (4 * t) = (4 : MvPowerSeries (Fin 2) ℂ) * MvPowerSeries.C t := by
        rw [map_mul, map_ofNat]
      rw [h4t]
      ring
    have hprod_ev : evalCurve qt φ * evalCurve (A * psDeriv 1 pt - B * psDeriv 0 pt) φ = 0 := by
      have hrel : qt * (A * psDeriv 1 pt - B * psDeriv 0 pt) =
          pt * (-4 * psDeriv 1 f₀ * qt - A * psDeriv 1 qt + B * psDeriv 0 qt) := by
        have h1 : A * psDeriv 1 (pt * qt) - B * psDeriv 0 (pt * qt) = -4 * psDeriv 1 f₀ * (pt * qt) := by
          rw [← hft_eq]; exact hft_inv
        rw [psDeriv_mul, psDeriv_mul] at h1
        linear_combination h1
      have hev_rel := congr_arg E hrel
      simp only [map_mul, hE_pt, zero_mul] at hev_rel
      simpa only [E, evalCurveHom_apply] using hev_rel
    have hqt_ne : evalCurve qt φ ≠ 0 := by
      have hd1_eq : psDeriv 1 ft = qt + pt * psDeriv 1 qt := by
        rw [hft_eq, psDeriv_mul]
        have hpd1_pt : psDeriv 1 pt = 1 := by
          dsimp only [pt, pOf]
          rw [psDeriv_sub, psDeriv_X, ite_eq_left rfl]
          have hpd1_emb : psDeriv 1 (embedX0 φ) = 0 := by
            ext e
            rw [coeff_psDeriv, coeff_embedX0, MvPowerSeries.coeff_zero]
            have hne : ((e + Finsupp.single (1 : Fin 2) 1) : Fin 2 →₀ ℕ) 1 ≠ 0 := by simp
            rw [ite_eq_right hne, mul_zero]
          rw [hpd1_emb, sub_zero]
        rw [hpd1_pt, one_mul, add_comm]
      have hev_d1 : E (psDeriv 1 ft) = E qt := by
        have h1 := congr_arg E hd1_eq
        simp only [map_add, map_mul, hE_pt, zero_mul, add_zero] at h1
        exact h1
      intro h0
      have hEqt : E qt = 0 := by simpa only [E, evalCurveHom_apply] using h0
      rw [hEqt] at hev_d1
      have hc1 := congr_arg (PowerSeries.coeff 1) hev_d1
      rw [map_zero] at hc1
      have hpd1_ft : psDeriv 1 ft = MvPowerSeries.X 0 + mvPolyToPSAlgHom (MvPolynomial.pderiv 1 g) := by
        have hf0_eq : f₀ = MvPowerSeries.X 0 * MvPowerSeries.X 1 + mvPolyToPSAlgHom g := by
          change mvPolyToPSAlgHom (MvPolynomial.X 0 * MvPolynomial.X 1 + g) = _
          rw [map_add, map_mul, mvPolyToPSAlgHom_X, mvPolyToPSAlgHom_X]
        dsimp only [ft]
        rw [hf0_eq, psDeriv_add, psDeriv_add, psDeriv_mul, psDeriv_X, psDeriv_X,
          psDeriv_C_mul, psDeriv_pow, psDeriv_X, ← mvPolyToPSAlgHom_pderiv]
        simp
      rw [hpd1_ft, map_add, evalCurveHom_X0, map_add, PowerSeries.coeff_X, ite_eq_left rfl] at hc1
      have hg1_coeff1 : PowerSeries.coeff 1 (E (mvPolyToPSAlgHom (MvPolynomial.pderiv 1 g))) = 0 := by
        conv_lhs => rw [(MvPolynomial.pderiv 1 g).as_sum]
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have he_ge2 : 2 ≤ e 0 + e 1 := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
          have hne : g.coeff (e + Finsupp.single 1 1) ≠ 0 := fun h ↦ he (by rw [h, zero_mul])
          have h3 := hg (e + Finsupp.single 1 1) (MvPolynomial.mem_support_iff.mpr hne)
          simp at h3; omega
        have hterm : E (mvPolyToPSAlgHom
            (MvPolynomial.monomial e ((MvPolynomial.pderiv 1 g).coeff e))) =
            PowerSeries.C ((MvPolynomial.pderiv 1 g).coeff e) *
              (PowerSeries.X ^ (e 0 + e 1) * u ^ e 1) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two, map_mul, map_mul, map_mul, map_mul,
            map_pow, map_pow, map_pow, map_pow,
            mvPolyToPSAlgHom_C, mvPolyToPSAlgHom_X, mvPolyToPSAlgHom_X,
            evalCurveHom_C, evalCurveHom_X0, evalCurveHom_X1]
          simp only [mul_pow]
          rw [pow_add]; ring
        rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by omega), mul_zero]
      rw [hg1_coeff1, add_zero] at hc1
      exact one_ne_zero hc1
    have hinv_ev : evalCurve (A * psDeriv 1 pt - B * psDeriv 0 pt) φ = 0 :=
      (mul_eq_zero.mp hprod_ev).resolve_left hqt_ne
    exact ⟨pt, hpt_irr, hpt0, X1_sub_embedX0_dvd_of_evalCurve_eq_zero (hφ0 t) hinv_ev, rfl⟩
  have hinj : Function.Injective (fun t : ℂ ↦ Ideal.span {pOf t}) := by
    intro t₁ t₂ hEq
    obtain ⟨w, hw⟩ := Ideal.span_singleton_le_span_singleton.mp hEq.le
    have h1 := congr_arg (evalCurveHom (hφ0 t₂)) hw
    simp only [pOf, map_mul, map_sub, evalCurveHom_X1, evalCurveHom_embedX0,
      sub_self, zero_mul] at h1
    have hX_mul : PowerSeries.X * (nodalBranchSeries g t₂ - nodalBranchSeries g t₁) = 0 := by
      linear_combination h1
    have hu_eq : nodalBranchSeries g t₂ = nodalBranchSeries g t₁ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hX_mul).resolve_left PowerSeries.X_ne_zero)
    exact (nodalBranchSeries_injective g hg hu_eq).symm
  have hinf : (Set.range (fun t : ℂ ↦ Ideal.span {pOf t})).Infinite :=
    Set.infinite_range_of_injective hinj
  exact hinf (hnd.subset (Set.range_subset_iff.mpr hmem))

end LogarithmicRigidity
