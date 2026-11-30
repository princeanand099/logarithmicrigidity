/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Valuation.ValuationSubring
import LogarithmicRigidity.Section3AlgebraicCore

/-!
# Section 3 Valuation Core: Constant Residues and Logarithmic Form Assembly

This module provides two foundational, zero-axiom algebraic pillars for Theorem 1.1(1):
1. `isLogarithmic_of_constant_residues`: once each irreducible component `F_i` of a reduced
   degree-`(m + 2)` invariant curve `F = ∏ i, F_i` has a constant Poincaré residue `lam i : ℂ`
   (`F_i i ∣ (ω.comp s - C (lam i) * Fhat i * pderiv s (F_i i))` for all `s : Fin 3`),
   the saturated degree-`m` foliation `ω` is logarithmic on `F` (`ω.IsLogarithmic k F_i d_i`).
2. `exists_eq_algebraMap_of_isIntegral_poly_and_inv`: in any field extension `K / ℂ` with
   a transcendental element `x : K`, any `r : K` that is integral over both `ℂ[x]` and `ℂ[x⁻¹]`
   must lie in `ℂ`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-- If every irreducible homogeneous factor `F_i i` of a squarefree degree-`(m + 2)` curve
`F = ∏ i, F_i i` has a constant Poincaré residue `lam i : ℂ` with respect to a saturated
degree-`m` foliation `ω`, then `ω.IsLogarithmic k F_i d_i`. -/
theorem isLogarithmic_of_constant_residues {m : ℕ} (ω : HomogOneForm m) (hsat : ω.IsSaturated)
    (F : MvPolynomial (Fin 3) ℂ) (hF_hom : F.IsHomogeneous (m + 2))
    (hF_ne : F ≠ 0) (hF_sqf : Squarefree F)
    (k : ℕ) (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_prod : F = ∏ i : Fin k, F_i i)
    (lam : Fin k → ℂ)
    (hres : ∀ (i : Fin k) (s : Fin 3),
      F_i i ∣ (ω.comp s -
        C (lam i) * (∏ j ∈ Finset.univ.erase i, F_i j) * pderiv s (F_i i))) :
    ω.IsLogarithmic k F_i d_i := by
  classical
  let Fhat : Fin k → MvPolynomial (Fin 3) ℂ := fun i ↦ ∏ j ∈ Finset.univ.erase i, F_i j
  have hF_split : ∀ i : Fin k, F = F_i i * Fhat i := fun i ↦ by
    rw [h_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hFhat_ndvd : ∀ i : Fin k, ¬ (F_i i ∣ Fhat i) := by
    intro i hd
    rcases hd with ⟨q, hq⟩
    have hsq : F_i i * F_i i ∣ F := ⟨q, by rw [hF_split i, hq]; ring⟩
    exact (h_irred i).not_isUnit (hF_sqf (F_i i) hsq)
  have hnot_assoc : ∀ i j : Fin k, i ≠ j → ¬ Associated (F_i i) (F_i j) := by
    intro i j hij hass
    have hdvd : F_i i ∣ F_i j := hass.dvd
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    exact hFhat_ndvd i (dvd_trans hdvd (Finset.dvd_prod_of_mem F_i hmem))
  have hsum_deg : ∑ i : Fin k, d_i i = m + 2 := by
    have hhom_prod : (∏ i : Fin k, F_i i).IsHomogeneous (∑ i : Fin k, d_i i) := by
      have : ∀ (s : Finset (Fin k)),
          (∏ i ∈ s, F_i i).IsHomogeneous (∑ i ∈ s, d_i i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [isHomogeneous_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact (h_hom a).mul ih
      exact this Finset.univ
    rw [← h_prod] at hhom_prod
    exact hhom_prod.inj_right hF_hom hF_ne
  have hFhat_hom : ∀ i : Fin k, (Fhat i).IsHomogeneous (m + 2 - d_i i) := by
    intro i
    have h : ∀ (s : Finset (Fin k)),
        (∏ j ∈ s, F_i j).IsHomogeneous (∑ j ∈ s, d_i j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [isHomogeneous_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (h_hom a).mul ih
    have h1 := h (Finset.univ.erase i)
    have hsum_e : ∑ j ∈ Finset.univ.erase i, d_i j = m + 2 - d_i i := by
      have := Finset.add_sum_erase Finset.univ d_i (Finset.mem_univ i)
      omega
    rwa [hsum_e] at h1
  have hcomp_eq : ∀ s : Fin 3,
      ω.comp s = ∑ i : Fin k, C (lam i) * Fhat i * pderiv s (F_i i) := by
    intro s
    set R := ω.comp s - ∑ i : Fin k, C (lam i) * Fhat i * pderiv s (F_i i)
    have hFi_dvd_R : ∀ i : Fin k, F_i i ∣ R := by
      intro i
      have hsplit : ∑ j : Fin k, C (lam j) * Fhat j * pderiv s (F_i j) =
          C (lam i) * Fhat i * pderiv s (F_i i) +
            ∑ j ∈ Finset.univ.erase i, C (lam j) * Fhat j * pderiv s (F_i j) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hR_eq : R = (ω.comp s - C (lam i) * Fhat i * pderiv s (F_i i)) -
          ∑ j ∈ Finset.univ.erase i, C (lam j) * Fhat j * pderiv s (F_i j) := by
        dsimp only [R]; rw [hsplit]; ring
      rw [hR_eq]
      refine dvd_sub (hres i s) (Finset.dvd_sum fun j hj ↦ ?_)
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hFi_dvd_Fhatj : F_i i ∣ Fhat j :=
        Finset.dvd_prod_of_mem F_i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hFi_dvd_Fhatj _) _
    have hF_dvd_R : F ∣ R := by
      rw [h_prod]
      have hprod_dvd : ∀ (S : Finset (Fin k)),
          (∀ i ∈ S, F_i i ∣ R) → (∏ i ∈ S, F_i i) ∣ R := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a S ha ih =>
          intro hS
          rw [Finset.prod_insert ha]
          have ha_dvd : F_i a ∣ R := hS a (Finset.mem_insert_self a S)
          have hS_dvd : (∏ i ∈ S, F_i i) ∣ R := ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
          have hprime : Prime (F_i a) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (h_irred a)
          rcases hS_dvd with ⟨q, hq⟩
          have ha_not_prod : ¬ (F_i a ∣ ∏ i ∈ S, F_i i) := by
            intro hd
            obtain ⟨b, hb, hab⟩ := hprime.dvd_finset_prod_iff _ |>.mp hd
            exact hnot_assoc a b (fun h ↦ ha (h ▸ hb))
              ((h_irred b).dvd_iff_associated (h_irred a).not_isUnit |>.mp hab)
          have ha_dvd_q : F_i a ∣ q :=
            (hprime.dvd_or_dvd (hq ▸ ha_dvd)).resolve_left ha_not_prod
          rcases ha_dvd_q with ⟨q', hq'⟩
          exact ⟨q', by rw [hq, hq']; ring⟩
      exact hprod_dvd Finset.univ fun i _ ↦ hFi_dvd_R i
    have hR_hom : R.IsHomogeneous (m + 1) := by
      refine (ω.comp_isHomogeneous s).sub (IsHomogeneous.sum _ _ _ fun i _ ↦ ?_)
      have hpd_hom : (pderiv s (F_i i)).IsHomogeneous (d_i i - 1) := by
        intro e he
        have hne : (pderiv s (F_i i)).coeff e ≠ 0 := he
        rw [coeff_pderiv] at hne
        have hne' : (F_i i).coeff (e + Finsupp.single s 1) ≠ 0 := right_ne_zero_of_mul hne
        have hwt := h_hom i hne'
        rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)] at hwt
        have hpos := h_deg_pos i
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hwt
        omega
      have hmul := ((isHomogeneous_C _ (lam i)).mul (hFhat_hom i)).mul hpd_hom
      have hdeg_eq : 0 + (m + 2 - d_i i) + (d_i i - 1) = m + 1 := by
        have hle : d_i i ≤ m + 2 := by
          have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d_i j)) (Finset.mem_univ i)
          omega
        have hpos := h_deg_pos i
        omega
      rwa [hdeg_eq] at hmul
    have hR0 : R = 0 := by
      rcases hF_dvd_R with ⟨w, hw⟩
      by_contra hR_ne
      have hw_ne : w ≠ 0 := fun h0 ↦ hR_ne (by rw [hw, h0, mul_zero])
      have hex : ∃ e ∈ w.support, True := by
        rcases Finset.nonempty_iff_ne_empty.mpr (support_nonempty.mpr hw_ne) with ⟨e, he⟩
        exact ⟨e, he, trivial⟩
      set n₀ := Finsupp.weight 1 (Classical.choose hex)
      have hw_hom_ne : homogeneousComponent n₀ w ≠ 0 := by
        intro h0
        have he := (Classical.choose_spec hex).1
        have h1 := congr_arg (coeff (Classical.choose hex)) h0
        rw [coeff_homogeneousComponent, coeff_zero] at h1; simp only [↓reduceIte] at h1
        exact mem_support_iff.mp he h1
      have hcomp := congr_arg (homogeneousComponent (m + 2 + n₀)) hw
      have hL : homogeneousComponent (m + 2 + n₀) R = 0 := by
        ext e
        rw [coeff_homogeneousComponent, coeff_zero]
        split_ifs with he
        · by_contra hne
          have := hR_hom hne
          omega
        · rfl
      have hR' : homogeneousComponent (m + 2 + n₀) (F * w) = F * homogeneousComponent n₀ w := by
        ext e
        rw [coeff_homogeneousComponent]
        split_ifs with hwt
        · rw [coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [coeff_homogeneousComponent]
          by_cases hx1 : x.1 ∈ F.support
          · have hx_wt : Finsupp.weight 1 x.1 + Finsupp.weight 1 x.2 = (m + 2) + n₀ := by
              rw [← map_add, hx]; exact hwt
            have hx1_wt : Finsupp.weight 1 x.1 = m + 2 := hF_hom (mem_support_iff.mp hx1)
            rw [if_pos (by omega : Finsupp.weight 1 x.2 = n₀)]
          · rw [notMem_support_iff.mp hx1, zero_mul, zero_mul]
        · symm; rw [coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [coeff_homogeneousComponent]
          split_ifs with hx2
          · by_cases hx1 : x.1 ∈ F.support
            · exfalso; apply hwt
              have hx1_wt : Finsupp.weight 1 x.1 = m + 2 := hF_hom (mem_support_iff.mp hx1)
              rw [← hx, map_add, hx1_wt, hx2]
            · rw [notMem_support_iff.mp hx1, zero_mul]
          · rw [mul_zero]
      rw [hL, hR'] at hcomp
      exact mul_ne_zero hF_ne hw_hom_ne hcomp.symm
    exact sub_eq_zero.mp hR0
  refine ⟨lam, ?_, ?_, hcomp_eq 0, hcomp_eq 1, hcomp_eq 2⟩
  · intro i hlam0
    have hdvd_s : ∀ s : Fin 3, F_i i ∣ ω.comp s := by
      intro s
      rw [hcomp_eq s]
      refine Finset.dvd_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; rw [hlam0, map_zero, zero_mul, zero_mul]; exact dvd_zero _
      · have hFi_dvd_Fhatj : F_i i ∣ Fhat j :=
          Finset.dvd_prod_of_mem F_i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hFi_dvd_Fhatj _) _
    exact (h_irred i).not_isUnit (hsat (F_i i) (hdvd_s 0) (hdvd_s 1) (hdvd_s 2))
  · have heul : C (∑ i : Fin k, lam i * (d_i i : ℂ)) * F = 0 := by
      have h0 := ω.euler
      change X 0 * ω.comp 0 + X 1 * ω.comp 1 + X 2 * ω.comp 2 = 0 at h0
      rw [hcomp_eq 0, hcomp_eq 1, hcomp_eq 2] at h0
      have hsum : X 0 * (∑ i : Fin k, C (lam i) * Fhat i * pderiv 0 (F_i i)) +
          X 1 * (∑ i : Fin k, C (lam i) * Fhat i * pderiv 1 (F_i i)) +
          X 2 * (∑ i : Fin k, C (lam i) * Fhat i * pderiv 2 (F_i i)) =
          ∑ i : Fin k, C (lam i) * Fhat i * (∑ s : Fin 3, X s * pderiv s (F_i i)) := by
        simp only [Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum] at h0
      have hF_sum : ∑ i : Fin k, C (lam i) * Fhat i * (∑ s : Fin 3, X s * pderiv s (F_i i)) =
          C (∑ i : Fin k, lam i * (d_i i : ℂ)) * F := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [prop_5_1_euler_homogeneous (F_i i) (d_i i) (h_hom i), map_mul, C_eq_coe_nat,
          hF_split i]
        ring
      rwa [hF_sum] at h0
    have hC0 : C (∑ i : Fin k, lam i * (d_i i : ℂ)) = 0 :=
      (mul_eq_zero.mp heul).resolve_right hF_ne
    exact C_injective _ _ (by rwa [map_zero])

/-! ## Pure Algebraic Constant-Function Theorem via `ℂ[x] ∩ ℂ[x⁻¹] = ℂ` -/

/-- If `x : K` is transcendental over `ℂ` in a field extension `K / ℂ`, then any element
`c : K` belonging to both `ℂ[x]` and `ℂ[x⁻¹]` lies in `ℂ`. -/
lemma mem_complex_of_mem_poly_and_inv {K : Type*} [Field K] [Algebra ℂ K]
    {x : K} (hx : Function.Injective (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] K))
    {c : K} (hp : ∃ p : Polynomial ℂ, Polynomial.aeval x p = c)
    (hq : ∃ q : Polynomial ℂ, Polynomial.aeval x⁻¹ q = c) :
    ∃ λ : ℂ, algebraMap ℂ K λ = c := by
  rcases hp with ⟨p, hp⟩
  rcases hq with ⟨q, hq⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 : Polynomial.aeval x (Polynomial.X : Polynomial ℂ) =
        Polynomial.aeval x (0 : Polynomial ℂ) := by simp [h0]
    exact Polynomial.X_ne_zero (hx h1)
  set N := q.natDegree
  let qRev : Polynomial ℂ :=
    ∑ j ∈ Finset.range (N + 1), Polynomial.C (q.coeff j) * Polynomial.X ^ (N - j)
  have hqRev_eval : Polynomial.aeval x qRev = x ^ N * Polynomial.aeval x⁻¹ q := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self N)]
    simp only [qRev, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Algebra.smul_def, inv_pow]
    have hpow : x ^ (N - j) * x ^ j = x ^ N := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hxpow : x ^ j ≠ 0 := pow_ne_zero j hx0
    calc algebraMap ℂ K (q.coeff j) * x ^ (N - j)
        = algebraMap ℂ K (q.coeff j) * (x ^ (N - j) * x ^ j) * (x ^ j)⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hxpow, mul_one]
      _ = x ^ N * (algebraMap ℂ K (q.coeff j) * (x ^ j)⁻¹) := by rw [hpow]; ring
  have heq_poly : Polynomial.X ^ N * p = qRev := by
    apply hx
    rw [map_mul, map_pow, Polynomial.aeval_X, hp, hqRev_eval, hq]
  have hdeg_qRev : qRev.natDegree ≤ N := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le N, fun j hj ↦ ?_⟩
    rw [Finset.mem_range] at hj
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    omega
  by_cases hp0 : p = 0
  · refine ⟨0, by rw [← hp, hp0, map_zero, map_zero]⟩
  · have hdeg_mul : (Polynomial.X ^ N * p).natDegree = N + p.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero N Polynomial.X_ne_zero) hp0,
        Polynomial.natDegree_X_pow]
    have hp_deg0 : p.natDegree = 0 := by rw [heq_poly] at hdeg_mul; omega
    refine ⟨p.coeff 0, ?_⟩
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp_deg0
    rw [← hp, hpC, Polynomial.aeval_C]

/-- If `x : K` is transcendental over `ℂ` in a field extension `K / ℂ`, and `r : K` is
integral over both `ℂ[x]` and `ℂ[x⁻¹]` (in particular, if `r` lies in every valuation subring
of `K` containing `ℂ`), then `r ∈ ℂ`. -/
theorem exists_eq_algebraMap_of_isIntegral_poly_and_inv {K : Type*} [Field K] [Algebra ℂ K]
    {x : K} (hx : Function.Injective (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] K))
    {r : K}
    (hpos : ∃ P : Polynomial (Polynomial ℂ), P.Monic ∧
      Polynomial.eval₂ ((Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] K).toRingHom) r P = 0)
    (hneg : ∃ Q : Polynomial (Polynomial ℂ), Q.Monic ∧
      Polynomial.eval₂ ((Polynomial.aeval x⁻¹ : Polynomial ℂ →ₐ[ℂ] K).toRingHom) r Q = 0) :
    ∃ λ : ℂ, algebraMap ℂ K λ = r := by
  classical
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 : Polynomial.aeval x (Polynomial.X : Polynomial ℂ) =
        Polynomial.aeval x (0 : Polynomial ℂ) := by simp [h0]
    exact Polynomial.X_ne_zero (hx h1)
  have hxinv_inj : Function.Injective (Polynomial.aeval x⁻¹ : Polynomial ℂ →ₐ[ℂ] K) := by
    intro p q hpq
    by_contra hne
    have hsub : Polynomial.aeval x⁻¹ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    set d := (p - q).natDegree
    let rev : Polynomial ℂ :=
      ∑ j ∈ Finset.range (d + 1), Polynomial.C ((p - q).coeff j) * Polynomial.X ^ (d - j)
    have hrev_eval : Polynomial.aeval x rev = x ^ d * Polynomial.aeval x⁻¹ (p - q) := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d)]
      simp only [rev, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [Algebra.smul_def, inv_pow]
      have hpow : x ^ (d - j) * x ^ j = x ^ d := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hxpow : x ^ j ≠ 0 := pow_ne_zero j hx0
      calc algebraMap ℂ K ((p - q).coeff j) * x ^ (d - j)
          = algebraMap ℂ K ((p - q).coeff j) * (x ^ (d - j) * x ^ j) * (x ^ j)⁻¹ := by
            rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hxpow, mul_one]
        _ = x ^ d * (algebraMap ℂ K ((p - q).coeff j) * (x ^ j)⁻¹) := by rw [hpow]; ring
    rw [hsub, mul_zero] at hrev_eval
    have hrev0 : rev = 0 := hx (by rw [hrev_eval, map_zero])
    have hc0 := congr_arg (fun f : Polynomial ℂ ↦ f.coeff 0) hrev0
    simp only [rev, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hc0
    rw [Finset.sum_eq_single d (fun b hb hbd ↦ by
        rw [Finset.mem_range] at hb
        have : 0 ≠ d - b := by omega
        simp [this])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot)] at hc0
    simp only [Nat.sub_self, ↓reduceIte, mul_one] at hc0
    exact (Polynomial.leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne)) hc0
  -- Work inside the subfield E = ℂ(x) ⊆ K.
  let E : IntermediateField ℂ K := IntermediateField.adjoin ℂ {x}
  have hxE : x ∈ E := IntermediateField.subset_adjoin ℂ {x} (Set.mem_singleton x)
  have hxinvE : x⁻¹ ∈ E := inv_mem hxE
  -- Both `ℂ[x]` and `ℂ[x⁻¹]` sit inside `E` as integrally closed subrings with fraction field `E`.
  let φpos : Polynomial ℂ →+* E :=
    (Polynomial.aeval (⟨x, hxE⟩ : E) : Polynomial ℂ →ₐ[ℂ] E).toRingHom
  let φneg : Polynomial ℂ →+* E :=
    (Polynomial.aeval (⟨x⁻¹, hxinvE⟩ : E) : Polynomial ℂ →ₐ[ℂ] E).toRingHom
  have hφpos_comp : ∀ p : Polynomial ℂ, ((φpos p : E) : K) = Polynomial.aeval x p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, IntermediateField.coe_add, ha, hb]
    | monomial n a =>
      simp only [φpos, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
        IntermediateField.coe_mul, IntermediateField.coe_pow]
      rfl
  have hφneg_comp : ∀ q : Polynomial ℂ, ((φneg q : E) : K) = Polynomial.aeval x⁻¹ q := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, IntermediateField.coe_add, ha, hb]
    | monomial n a =>
      simp only [φneg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
        IntermediateField.coe_mul, IntermediateField.coe_pow]
      rfl
  have hφpos_inj : Function.Injective φpos := fun a b hab ↦
    hx (by rw [← hφpos_comp, ← hφpos_comp, hab])
  have hφneg_inj : Function.Injective φneg := fun a b hab ↦
    hxinv_inj (by rw [← hφneg_comp, ← hφneg_comp, hab])
  -- Show `r` is integral over `E`, so `μ = minpoly E r` is monic and irreducible over `E`.
  rcases hpos with ⟨P, hP_monic, hP_eval⟩
  rcases hneg with ⟨Q, hQ_monic, hQ_eval⟩
  have hr_int_E : IsIntegral E r := by
    refine ⟨P.map φpos, hP_monic.map φpos, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hP_eval using 1
    congr 1; ext p
    exact hφpos_comp p
  set μ : Polynomial E := minpoly E r
  have hμ_monic : μ.Monic := minpoly.monic hr_int_E
  have hμ_eval : Polynomial.aeval r μ = 0 := minpoly.aeval E r
  -- `μ` divides `P.map φpos` in `Polynomial E`, and `μ` divides `Q.map φneg` in `Polynomial E`.
  have hμ_dvd_P : μ ∣ P.map φpos := by
    refine minpoly.dvd E r ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    convert hP_eval using 1
    congr 1; ext p
    exact hφpos_comp p
  have hμ_dvd_Q : μ ∣ Q.map φneg := by
    refine minpoly.dvd E r ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    convert hQ_eval using 1
    congr 1; ext q
    exact hφneg_comp q
  -- Every coefficient of `μ` lies in `φpos.range` and `φneg.range` (Gauss's lemma over UFD `ℂ[T]`).
  -- Specifically, `φpos` makes `E` the fraction field of `Polynomial ℂ`, and `Polynomial ℂ` is
  -- integrally closed (being a UFD / PID).
  have hμ_in_pos : ∀ n : ℕ, ∃ p : Polynomial ℂ, φpos p = μ.coeff n := by
    -- Factor `P.map φpos = μ * μ'` in `E[Y]`, clear denominators from `μ` and `μ'` using
    -- `IsFractionRing` of `φpos.range ⊆ E`...
    let Apos : Subring E := φpos.range
    have hE_frac : ∀ z : E, ∃ a b : Polynomial ℂ, b ≠ 0 ∧ z * φpos b = φpos a := by
      intro z
      -- Every element of `E = ℂ(x)` is a ratio of two polynomials in `x`.
      have hz := z.2
      change z.1 ∈ IntermediateField.adjoin ℂ ({x} : Set K) at hz
      have hmem : z.1 ∈ (Subfield.closure (Set.range (algebraMap ℂ K) ∪ {x})) := by
        simpa [IntermediateField.adjoin_eq_closure_union] using hz
      -- Induct on `Subfield.closure`!
      induction hmem using Subfield.closure_induction with
      | mem y hy =>
        rcases hy with ⟨c, rfl⟩ | rfl
        · refine ⟨Polynomial.C c, 1, one_ne_zero, ?_⟩
          apply Subtype.ext; simp [hφpos_comp]
        · refine ⟨Polynomial.X, 1, one_ne_zero, ?_⟩
          apply Subtype.ext; simp [hφpos_comp]
      | zero => exact ⟨0, 1, one_ne_zero, by apply Subtype.ext; simp [hφpos_comp]⟩
      | one => exact ⟨1, 1, one_ne_zero, by apply Subtype.ext; simp [hφpos_comp]⟩
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨a₁, b₁, hb₁, h₁⟩
        rcases ih₂ with ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        apply Subtype.ext
        have h₁' := congr_arg Subtype.val h₁
        have h₂' := congr_arg Subtype.val h₂
        simp only [IntermediateField.coe_mul, map_mul, map_add, hφpos_comp] at h₁' h₂' ⊢
        linear_combination Polynomial.aeval x b₂ * h₁' + Polynomial.aeval x b₁ * h₂'
      | neg y _ ih =>
        rcases ih with ⟨a, b, hb, h⟩
        refine ⟨-a, b, hb, ?_⟩
        apply Subtype.ext
        have h' := congr_arg Subtype.val h
        simp only [IntermediateField.coe_mul, map_neg, hφpos_comp] at h' ⊢
        linear_combination -h'
      | mul y₁ y₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨a₁, b₁, hb₁, h₁⟩
        rcases ih₂ with ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        apply Subtype.ext
        have h₁' := congr_arg Subtype.val h₁
        have h₂' := congr_arg Subtype.val h₂
        simp only [IntermediateField.coe_mul, map_mul, hφpos_comp] at h₁' h₂' ⊢
        calc y₁ * y₂ * (Polynomial.aeval x b₁ * Polynomial.aeval x b₂)
            = (y₁ * Polynomial.aeval x b₁) * (y₂ * Polynomial.aeval x b₂) := by ring
          _ = Polynomial.aeval x a₁ * Polynomial.aeval x a₂ := by rw [h₁', h₂']
      | inv y _ ih =>
        rcases ih with ⟨a, b, hb, h⟩
        by_cases ha : a = 0
        · subst ha
          have hy0 : y = 0 := by
            have h' := congr_arg Subtype.val h
            simp only [IntermediateField.coe_mul, map_zero, hφpos_comp] at h'
            exact (mul_eq_zero.mp h').resolve_right (fun hb0 ↦ hb (hx (by rw [hb0, map_zero])))
          refine ⟨0, 1, one_ne_zero, ?_⟩
          apply Subtype.ext; simp [hy0, hφpos_comp]
        · refine ⟨b, a, ha, ?_⟩
          apply Subtype.ext
          have h' := congr_arg Subtype.val h
          simp only [IntermediateField.coe_mul, hφpos_comp] at h' ⊢
          have hy0 : y ≠ 0 := fun h0 ↦ ha (hx (by rw [← h', h0, zero_mul, map_zero]))
          have ha0 : Polynomial.aeval x a ≠ 0 := fun h0 ↦ ha (hx (by rw [h0, map_zero]))
          field_simp [hy0]
          linear_combination h'.symm
    letI : Algebra (Polynomial ℂ) E := φpos.toAlgebra
    haveI : IsFractionRing (Polynomial ℂ) E := by
      refine IsFractionRing.of_field (R := Polynomial ℂ) (K := E) ?_ ?_
      · exact hφpos_inj
      · intro z
        rcases hE_frac z with ⟨a, b, hb, hab⟩
        exact ⟨a, ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩, by
          change z * φpos b = φpos a; exact hab⟩
    have hμ_int : ∃ μ₀ : Polynomial (Polynomial ℂ), μ₀.Monic ∧ μ₀.map φpos = μ := by
      haveI : Algebra (Polynomial ℂ) K := (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] K).toRingHom.toAlgebra
      haveI : IsScalarTower (Polynomial ℂ) E K :=
        IsScalarTower.of_algebraMap_eq fun p ↦ (hφpos_comp p).symm
      have hr_int_pos : IsIntegral (Polynomial ℂ) r := ⟨P, hP_monic, hP_eval⟩
      refine ⟨minpoly (Polynomial ℂ) r, minpoly.monic hr_int_pos, ?_⟩
      exact (minpoly.isIntegrallyClosed_eq_field_fractions' E hr_int_pos).symm
    rcases hμ_int with ⟨μ₀, _, hμ₀⟩
    intro n
    exact ⟨μ₀.coeff n, by rw [← hμ₀, Polynomial.coeff_map]⟩
  have hμ_in_neg : ∀ n : ℕ, ∃ q : Polynomial ℂ, φneg q = μ.coeff n := by
    have hE_frac : ∀ z : E, ∃ a b : Polynomial ℂ, b ≠ 0 ∧ z * φneg b = φneg a := by
      intro z
      have hz := z.2
      change z.1 ∈ IntermediateField.adjoin ℂ ({x} : Set K) at hz
      have hmem : z.1 ∈ (Subfield.closure (Set.range (algebraMap ℂ K) ∪ {x})) := by
        simpa [IntermediateField.adjoin_eq_closure_union] using hz
      induction hmem using Subfield.closure_induction with
      | mem y hy =>
        rcases hy with ⟨c, rfl⟩ | rfl
        · refine ⟨Polynomial.C c, 1, one_ne_zero, ?_⟩
          apply Subtype.ext; simp [hφneg_comp]
        · refine ⟨1, Polynomial.X, Polynomial.X_ne_zero, ?_⟩
          apply Subtype.ext
          simp only [IntermediateField.coe_mul, hφneg_comp, map_one, Polynomial.aeval_X]
          exact mul_inv_cancel₀ hx0
      | zero => exact ⟨0, 1, one_ne_zero, by apply Subtype.ext; simp [hφneg_comp]⟩
      | one => exact ⟨1, 1, one_ne_zero, by apply Subtype.ext; simp [hφneg_comp]⟩
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨a₁, b₁, hb₁, h₁⟩
        rcases ih₂ with ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        apply Subtype.ext
        have h₁' := congr_arg Subtype.val h₁
        have h₂' := congr_arg Subtype.val h₂
        simp only [IntermediateField.coe_mul, map_mul, map_add, hφneg_comp] at h₁' h₂' ⊢
        linear_combination Polynomial.aeval x⁻¹ b₂ * h₁' + Polynomial.aeval x⁻¹ b₁ * h₂'
      | neg y _ ih =>
        rcases ih with ⟨a, b, hb, h⟩
        refine ⟨-a, b, hb, ?_⟩
        apply Subtype.ext
        have h' := congr_arg Subtype.val h
        simp only [IntermediateField.coe_mul, map_neg, hφneg_comp] at h' ⊢
        linear_combination -h'
      | mul y₁ y₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨a₁, b₁, hb₁, h₁⟩
        rcases ih₂ with ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        apply Subtype.ext
        have h₁' := congr_arg Subtype.val h₁
        have h₂' := congr_arg Subtype.val h₂
        simp only [IntermediateField.coe_mul, map_mul, hφneg_comp] at h₁' h₂' ⊢
        calc y₁ * y₂ * (Polynomial.aeval x⁻¹ b₁ * Polynomial.aeval x⁻¹ b₂)
            = (y₁ * Polynomial.aeval x⁻¹ b₁) * (y₂ * Polynomial.aeval x⁻¹ b₂) := by ring
          _ = Polynomial.aeval x⁻¹ a₁ * Polynomial.aeval x⁻¹ a₂ := by rw [h₁', h₂']
      | inv y _ ih =>
        rcases ih with ⟨a, b, hb, h⟩
        by_cases ha : a = 0
        · subst ha
          have hy0 : y = 0 := by
            have h' := congr_arg Subtype.val h
            simp only [IntermediateField.coe_mul, map_zero, hφneg_comp] at h'
            exact (mul_eq_zero.mp h').resolve_right (fun hb0 ↦ hb (hxinv_inj (by rw [hb0, map_zero])))
          refine ⟨0, 1, one_ne_zero, ?_⟩
          apply Subtype.ext; simp [hy0, hφneg_comp]
        · refine ⟨b, a, ha, ?_⟩
          apply Subtype.ext
          have h' := congr_arg Subtype.val h
          simp only [IntermediateField.coe_mul, hφneg_comp] at h' ⊢
          have hy0 : y ≠ 0 := fun h0 ↦ ha (hxinv_inj (by rw [← h', h0, zero_mul, map_zero]))
          field_simp [hy0]
          linear_combination h'.symm
    letI : Algebra (Polynomial ℂ) E := φneg.toAlgebra
    haveI : IsFractionRing (Polynomial ℂ) E := by
      refine IsFractionRing.of_field (R := Polynomial ℂ) (K := E) ?_ ?_
      · exact hφneg_inj
      · intro z
        rcases hE_frac z with ⟨a, b, hb, hab⟩
        exact ⟨a, ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩, by
          change z * φneg b = φneg a; exact hab⟩
    have hμ_int : ∃ μ₀ : Polynomial (Polynomial ℂ), μ₀.Monic ∧ μ₀.map φneg = μ := by
      haveI : Algebra (Polynomial ℂ) K :=
        (Polynomial.aeval x⁻¹ : Polynomial ℂ →ₐ[ℂ] K).toRingHom.toAlgebra
      haveI : IsScalarTower (Polynomial ℂ) E K :=
        IsScalarTower.of_algebraMap_eq fun q ↦ (hφneg_comp q).symm
      have hr_int_neg : IsIntegral (Polynomial ℂ) r := ⟨Q, hQ_monic, hQ_eval⟩
      refine ⟨minpoly (Polynomial ℂ) r, minpoly.monic hr_int_neg, ?_⟩
      exact (minpoly.isIntegrallyClosed_eq_field_fractions' E hr_int_neg).symm
    rcases hμ_int with ⟨μ₀, _, hμ₀⟩
    intro n
    exact ⟨μ₀.coeff n, by rw [← hμ₀, Polynomial.coeff_map]⟩
  -- Every coefficient of `μ` lies in `ℂ`, so `μ = μℂ.map (algebraMap ℂ E)` for a monic `μℂ ∈ ℂ[T]`.
  have hμ_in_C : ∀ n : ℕ, ∃ c : ℂ, algebraMap ℂ E c = μ.coeff n := by
    intro n
    obtain ⟨p, hp⟩ := hμ_in_pos n
    obtain ⟨q, hq⟩ := hμ_in_neg n
    obtain ⟨c, hc⟩ := mem_complex_of_mem_poly_and_inv hx
      ⟨p, by rw [← hφpos_comp, hp]⟩ ⟨q, by rw [← hφneg_comp, hq]⟩
    exact ⟨c, Subtype.ext hc⟩
  choose cOf hcOf using hμ_in_C
  let μC : Polynomial ℂ :=
    ∑ n ∈ Finset.range (μ.natDegree + 1), Polynomial.C (cOf n) * Polynomial.X ^ n
  have hμC_map : μC.map (algebraMap ℂ E) = μ := by
    ext n
    simp only [μC, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hn : n ≤ μ.natDegree
    · rw [Finset.sum_eq_single n (fun b _ hbn ↦ by simp [Ne.symm hbn])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
      simp [hcOf n]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        rw [Finset.mem_range] at hb
        have : n ≠ b := by omega
        simp [this]]
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hμC_deg : 0 < μC.natDegree := by
    have hpos_deg : 0 < μ.natDegree := minpoly.natDegree_pos hr_int_E
    have hdeg_eq : μC.natDegree = μ.natDegree := by
      rw [← hμC_map, Polynomial.natDegree_map_eq_of_injective (algebraMap ℂ E).injective]
    omega
  have hμC_eval : Polynomial.aeval r μC = 0 := by
    have h1 : Polynomial.aeval r (μC.map (algebraMap ℂ E)) = Polynomial.aeval r μC := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [← h1, hμC_map]
    exact hμ_eval
  -- Since `ℂ` is algebraically closed, `μC` splits into linear factors over `ℂ`.
  have hsplits := IsAlgClosed.splits μC
  have hμC_ne : μC ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hμC_deg; omega
  have hfac := Polynomial.eq_prod_roots_of_splits hsplits
  have hprod0 := congr_arg (Polynomial.aeval r) hfac
  rw [hμC_eval, map_mul, Polynomial.aeval_C, map_multiset_prod] at hprod0
  have hlc_ne : algebraMap ℂ K μC.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hμC_ne)
  have hmp0 : (Multiset.map (Polynomial.aeval r)
      (Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a) μC.roots)).prod = 0 :=
    (mul_eq_zero.mp hprod0.symm).resolve_left hlc_ne
  obtain ⟨q, hq_mem, hq0⟩ := Multiset.prod_eq_zero_iff.mp hmp0
  obtain ⟨f, hf_mem, rfl⟩ := Multiset.mem_map.mp hq_mem
  obtain ⟨λ, _, rfl⟩ := Multiset.mem_map.mp hf_mem
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hq0
  exact ⟨λ, hq0.symm⟩

end LogarithmicRigidity
