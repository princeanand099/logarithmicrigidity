/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Analysis.Complex.Polynomial.Basic
import LogarithmicRigidity.Section3ResidueValuation
import LogarithmicRigidity.Section3ValuationCore
import LogarithmicRigidity.Section3Part2Full

/-!
# Section 3 Full Proof: Carnicer Rigidity & Theorem 1.1 (Zero Custom Axioms)

This module completes the unconditional, zero-custom-axiom proof of **Theorem 1.1**
(`theorem_1_1_logarithmic_rigidity`):

1. `valuationSubring_complex_residue_field`: every proper valuation subring `V` containing `ℂ`
   on an algebraic extension `K / ℂ(u)` has complex residue field
   (`∀ z ∈ V, ∃ c : ℂ, InMaxIdeal V (z - algebraMap ℂ K c)`).
2. `squarefree_mvPolyToPowerSeries`: if `f ∈ ℂ[x, y]` is squarefree and `¬ X 0 ∣ f`, then
   `mvPolyToPowerSeries f` is squarefree in `ℂ[[x, y]]`.
3. `constant_residue_of_nonDicritical`: for each irreducible factor `G` of a reduced
   non-dicritical invariant curve `F = G * H` of degree `m + 2`, the Poincaré residue `ρ ∈ K(G)`
   lies in every valuation subring `V ⊇ ℂ` (via `residue_mem_valuationSubring` at the projective
   center `p ∈ {F = 0}`), hence is integral over both `ℂ[u]` and `ℂ[u⁻¹]`
   (`iInf_valuationSubring_superset`), hence constant (`exists_eq_algebraMap_of_isIntegral_poly_and_inv`).
4. `theorem_1_1_logarithmic_rigidity`: combines `isLogarithmic_of_constant_residues` with
   `theorem_1_1_part2_ge_three`.
-/

namespace LogarithmicRigidity

open MvPowerSeries

lemma prime_mvPoly_X {n : ℕ} (i : Fin n) :
    Prime (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) := by
  let φ : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (MvPolynomial.aeval (R := ℂ)
      (fun j : Fin n ↦ if j = i then (0 : MvPolynomial (Fin n) ℂ) else MvPolynomial.X j)).toRingHom
  have hker : ∀ p : MvPolynomial (Fin n) ℂ, MvPolynomial.X i ∣ p ↔ φ p = 0 := by
    intro p
    constructor
    · rintro ⟨q, rfl⟩; simp [φ]
    · intro h0
      have hzero : ∀ e : Fin n →₀ ℕ, e i = 0 → p.coeff e = 0 := by
        intro e hei
        have hc := congr_arg (fun q ↦ q.coeff e) h0
        rw [MvPolynomial.coeff_zero] at hc
        have hφ_c : (φ p).coeff e = p.coeff e := by
          conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single e]
          · dsimp only [φ]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
            have hprod : (e.prod fun j k ↦ (if j = i then (0 : MvPolynomial (Fin n) ℂ) else MvPolynomial.X j) ^ k) =
                MvPolynomial.monomial e 1 := by
              rw [Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hji : j ≠ i := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hj hei
              simp [hji]
            rw [hprod, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
              MvPolynomial.coeff_monomial, if_pos rfl]
          · intro d hd hne
            dsimp only [φ]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
            by_cases hdi : d i = 0
            · have hprod : (d.prod fun j k ↦ (if j = i then (0 : MvPolynomial (Fin n) ℂ) else MvPolynomial.X j) ^ k) =
                  MvPolynomial.monomial d 1 := by
                rw [Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
                refine Finset.prod_congr rfl fun j hj ↦ ?_
                have hji : j ≠ i := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hj hdi
                simp [hji]
              rw [hprod, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
                MvPolynomial.coeff_monomial, if_neg hne]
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
          · rw [MvPolynomial.coeff_monomial, if_pos rfl]
          · intro b hb hne
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro heq; apply hne
            have hbi : 1 ≤ b i := Nat.pos_of_ne_zero (fun h0 ↦ MvPolynomial.mem_support_iff.mp hb (hzero b h0))
            ext j
            have hj := congr_arg (fun d : Fin n →₀ ℕ ↦ d j) heq
            by_cases hji : j = i
            · subst hji; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj; omega
            · simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hji), tsub_zero] at hj; exact hj
          · intro hnot; exact absurd hmem hnot
        · rw [MvPolynomial.notMem_support_iff.mp hmem]; symm
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          have hbi : 1 ≤ b i := Nat.pos_of_ne_zero (fun h0 ↦ MvPolynomial.mem_support_iff.mp hb (hzero b h0))
          have hbe : b = e := by
            ext j
            have hj := congr_arg (fun d : Fin n →₀ ℕ ↦ d j) heq
            by_cases hji : j = i
            · subst hji; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj; omega
            · simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hji), tsub_zero] at hj; exact hj
          exact hmem (hbe ▸ hb)
      · exact hzero e (by by_contra hne; exact hle (Finsupp.mem_support_iff.mpr hne))
  refine ⟨MvPolynomial.X_ne_zero i, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 := (hker 1).mp (hu.dvd)
    rw [map_one] at h1; exact one_ne_zero h1
  · have h0 := (hker (a * b)).mp hab
    rw [map_mul] at h0
    exact (mul_eq_zero.mp h0).imp (hker a).mpr (hker b).mpr


/-! ## 1. Complex Residue Field on Function Fields of Curves -/

private lemma inMaxIdeal_of_mul_inMaxIdeal {K : Type*} [Field K] {V : ValuationSubring K}
    {a b : K} (ha : a ∈ V) (hb : b ∈ V) (hab : InMaxIdeal V (a * b)) :
    InMaxIdeal V a ∨ InMaxIdeal V b := by
  by_contra hnor; push Not at hnor
  have ha_inv : a⁻¹ ∈ V := by
    by_contra hnot
    exact hnor.1 ⟨ha, fun _ ↦ hnot⟩
  have hb_inv : b⁻¹ ∈ V := by
    by_contra hnot
    exact hnor.2 ⟨hb, fun _ ↦ hnot⟩
  have hab_inv : (a * b)⁻¹ ∈ V := by rw [mul_inv_rev]; exact V.toSubring.mul_mem hb_inv ha_inv
  have ha0 : a ≠ 0 := fun h0 ↦ hnor.1 (by rw [h0]; exact inMaxIdeal_zero V)
  have hb0 : b ≠ 0 := fun h0 ↦ hnor.2 (by rw [h0]; exact inMaxIdeal_zero V)
  exact hab.2 (mul_ne_zero ha0 hb0) hab_inv

private lemma exists_inMaxIdeal_sub_of_poly_inMaxIdeal {K : Type*} [Field K] [Algebra ℂ K]
    {V : ValuationSubring K} (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {z : K} (hz : z ∈ V) :
    ∀ n : ℕ, ∀ q : Polynomial ℂ, q ≠ 0 → q.natDegree ≤ n →
      InMaxIdeal V (Polynomial.aeval z q) →
      ∃ c : ℂ, InMaxIdeal V (z - algebraMap ℂ K c) := by
  intro n
  induction n with
  | zero =>
    intro q hq0 hdeg hmax
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hc0 : q.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [hqC, h, map_zero])
    rw [hqC, Polynomial.aeval_C] at hmax
    exact absurd hmax (not_inMaxIdeal_algebraMap hC hc0)
  | succ n ih =>
    intro q hq0 hdeg hmax
    by_cases hd0 : q.natDegree = 0
    · exact ih q hq0 (by omega) hmax
    · have hdeg_pos : 0 < q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (ne_of_gt hdeg_pos)
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq₁0 : q₁ ≠ 0 := fun h ↦ hq0 (by rw [hq₁, h, mul_zero])
      have hdeg₁ : q₁.natDegree ≤ n := by
        have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq₁0
        rw [← hq₁, Polynomial.natDegree_X_sub_C] at h1; omega
      rw [hq₁, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hmax
      have hmem1 : z - algebraMap ℂ K r ∈ V := V.sub_mem hz (hC r)
      have hmem2 : Polynomial.aeval z q₁ ∈ V := by
        rw [Polynomial.aeval_eq_sum_range]
        refine V.sum_mem fun i _ ↦ ?_
        rw [Algebra.smul_def]
        exact V.toSubring.mul_mem (hC _) (V.toSubring.pow_mem hz i)
      rcases inMaxIdeal_of_mul_inMaxIdeal hmem1 hmem2 hmax with h1 | h2
      · exact ⟨r, h1⟩
      · exact ih q₁ hq₁0 hdeg₁ h2

/-- Every proper valuation subring `V ⊇ ℂ` of a field extension `K / ℂ` algebraic over a
transcendental element `u : K` has complex residue field. -/
theorem valuationSubring_complex_residue_field {K : Type*} [Field K] [Algebra ℂ K]
    {V : ValuationSubring K}
    (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    (hV_ne : V ≠ ⊤)
    {u : K} (hu_inj : Function.Injective (Polynomial.aeval u : Polynomial ℂ →ₐ[ℂ] K))
    (hK_alg : ∀ z : K, ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧
      Polynomial.eval₂ (Polynomial.aeval u : Polynomial ℂ →ₐ[ℂ] K).toRingHom z P = 0) :
    ∀ z ∈ V, ∃ c : ℂ, InMaxIdeal V (z - algebraMap ℂ K c) := by
  classical
  have hu0 : u ≠ 0 := fun h0 ↦
    Polynomial.X_ne_zero (hu_inj (by simp [h0]))
  -- Choose `t ∈ {u, u⁻¹}` lying in `V`, still transcendental, over which `K` is algebraic.
  have hex_t : ∃ (t : K) (c₀ : ℂ), t ∈ V ∧ InMaxIdeal V (t - algebraMap ℂ K c₀) ∧
      Function.Injective (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K) ∧
      ∀ z : K, ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧
        Polynomial.eval₂ (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K).toRingHom z P = 0 := by
    by_cases huV : u ∈ V
    · -- Show `∃ c₀ : ℂ, InMaxIdeal V (u - c₀)`; otherwise `ℂ(u) ⊆ V`, forcing `V = ⊤`!
      have hc₀ : ∃ c₀ : ℂ, InMaxIdeal V (u - algebraMap ℂ K c₀) := by
        by_contra hno; push Not at hno
        -- Every nonzero `p ∈ ℂ[T]` has `(aeval u p)⁻¹ ∈ V` by induction on `p.natDegree`.
        have hpoly_inv : ∀ n : ℕ, ∀ p : Polynomial ℂ, p ≠ 0 → p.natDegree ≤ n →
            (Polynomial.aeval u p)⁻¹ ∈ V := by
          intro n
          induction n with
          | zero =>
            intro p hp0 hdeg
            have hpC : p = Polynomial.C (p.coeff 0) :=
              Polynomial.eq_C_of_natDegree_eq_zero (by omega)
            have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hpC, h, map_zero])
            rw [hpC, Polynomial.aeval_C, ← map_inv₀]; exact hC _
          | succ n ih =>
            intro p hp0 hdeg
            by_cases hd0 : p.natDegree = 0
            · exact ih p hp0 (by omega)
            · have hdeg_pos : 0 < p.degree :=
                Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
              obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (ne_of_gt hdeg_pos)
              obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr
              have hp₁0 : p₁ ≠ 0 := fun h ↦ hp0 (by rw [hp₁, h, mul_zero])
              have hdeg₁ : p₁.natDegree ≤ n := by
                have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hp₁0
                rw [← hp₁, Polynomial.natDegree_X_sub_C] at h1; omega
              rw [hp₁, map_mul, mul_inv_rev]
              refine V.toSubring.mul_mem (ih p₁ hp₁0 hdeg₁) ?_
              rw [Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C]
              have hmem : u - algebraMap ℂ K r ∈ V := V.sub_mem huV (hC r)
              have hnu : ¬ InMaxIdeal V (u - algebraMap ℂ K r) := hno r
              by_contra hnot
              exact hnu ⟨hmem, fun _ ↦ hnot⟩
        -- Now prove `∀ w : K, w ∈ V`, contradicting `V ≠ ⊤`.
        apply hV_ne
        ext w; simp only [ValuationSubring.mem_top, iff_true]
        by_contra hwV
        have hwinv : InMaxIdeal V w⁻¹ := inMaxIdeal_inv_of_not_mem hwV
        have hw0 : w ≠ 0 := fun h0 ↦ hwV (by rw [h0]; exact V.toSubring.zero_mem)
        obtain ⟨P, hP0, hPw⟩ := hK_alg w
        set d := P.natDegree
        have hlc0 : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
        have hlc_ne : Polynomial.aeval u (P.coeff d) ≠ 0 := fun h0 ↦
          hlc0 (hu_inj (by rw [h0, map_zero]))
        have hlc_inv : (Polynomial.aeval u (P.coeff d))⁻¹ ∈ V :=
          hpoly_inv (P.coeff d).natDegree (P.coeff d) hlc0 le_rfl
        have hsum : ∑ i ∈ Finset.range (d + 1),
            Polynomial.aeval u (P.coeff i) * w ^ i = 0 := by
          rw [Polynomial.eval₂_eq_sum_range] at hPw; exact hPw
        -- Multiply by `(aeval u (P.coeff d))⁻¹ * (w⁻¹)^d` to get `1 ∈ m_V`!
        have h1 : (1 : K) = -(∑ i ∈ Finset.range d,
            (Polynomial.aeval u (P.coeff d))⁻¹ * Polynomial.aeval u (P.coeff i) *
              (w⁻¹) ^ (d - i)) := by
          rw [Finset.sum_range_succ] at hsum
          have hmul := congr_arg (fun t ↦ (Polynomial.aeval u (P.coeff d))⁻¹ * (w⁻¹) ^ d * t) hsum
          simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
          have htop : (Polynomial.aeval u (P.coeff d))⁻¹ * (w⁻¹) ^ d *
              (Polynomial.aeval u (P.coeff d) * w ^ d) = 1 := by
            rw [inv_pow]; field_simp [hlc_ne, pow_ne_zero d hw0]
          have hlow : ∑ i ∈ Finset.range d,
              (Polynomial.aeval u (P.coeff d))⁻¹ * (w⁻¹) ^ d *
                (Polynomial.aeval u (P.coeff i) * w ^ i) =
              ∑ i ∈ Finset.range d,
                (Polynomial.aeval u (P.coeff d))⁻¹ * Polynomial.aeval u (P.coeff i) *
                  (w⁻¹) ^ (d - i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            have hpow : (w⁻¹) ^ d * w ^ i = (w⁻¹) ^ (d - i) := by
              rw [inv_pow, inv_pow]
              have h2 : w ^ d = w ^ (d - i) * w ^ i := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [h2]; field_simp [pow_ne_zero (d - i) hw0, pow_ne_zero i hw0]
            calc _ = (Polynomial.aeval u (P.coeff d))⁻¹ * Polynomial.aeval u (P.coeff i) *
                  ((w⁻¹) ^ d * w ^ i) := by ring
              _ = _ := by rw [hpow]
          rw [htop, hlow] at hmul
          linear_combination hmul
        have h1_max : InMaxIdeal V (1 : K) := by
          rw [h1]
          refine inMaxIdeal_neg (inMaxIdeal_sum _ _ fun i hi ↦ ?_)
          rw [Finset.mem_range] at hi
          have haev : Polynomial.aeval u (P.coeff i) ∈ V := by
            rw [Polynomial.aeval_eq_sum_range]
            refine V.sum_mem fun j _ ↦ ?_
            rw [Algebra.smul_def]; exact V.toSubring.mul_mem (hC _) (V.toSubring.pow_mem huV j)
          exact inMaxIdeal_mul_left (V.toSubring.mul_mem hlc_inv haev) (inMaxIdeal_pow hwinv (by omega))
        exact not_inMaxIdeal_algebraMap hC (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using h1_max)
      obtain ⟨c₀, hc₀⟩ := hc₀
      exact ⟨u, c₀, huV, hc₀, hu_inj, hK_alg⟩
    · -- `u ∉ V`: take `t = u⁻¹`, `c₀ = 0`!
      have huinv_max : InMaxIdeal V u⁻¹ := inMaxIdeal_inv_of_not_mem huV
      have huinv_inj : Function.Injective (Polynomial.aeval u⁻¹ : Polynomial ℂ →ₐ[ℂ] K) := by
        intro p q hpq
        by_contra hne
        have hsub : Polynomial.aeval u⁻¹ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        set d := (p - q).natDegree
        let rev : Polynomial ℂ :=
          ∑ j ∈ Finset.range (d + 1), Polynomial.C ((p - q).coeff j) * Polynomial.X ^ (d - j)
        have hrev_ev : Polynomial.aeval u rev = u ^ d * Polynomial.aeval u⁻¹ (p - q) := by
          rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d)]
          simp only [rev, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [Algebra.smul_def, inv_pow]
          have h2 : u ^ d = u ^ (d - j) * u ^ j := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h2]; field_simp [pow_ne_zero j hu0]
        rw [hsub, mul_zero] at hrev_ev
        have hrev0 : rev = 0 := hu_inj (by rw [hrev_ev, map_zero])
        have hc0 : rev.coeff 0 = (p - q).coeff d := by
          simp only [rev, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single d]
          · simp
          · intro j hj hne'
            rw [Finset.mem_range] at hj
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
        rw [hrev0, Polynomial.coeff_zero] at hc0
        exact Polynomial.leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne) hc0.symm
      refine ⟨u⁻¹, 0, huinv_max.1, by simpa using huinv_max, huinv_inj, fun z ↦ ?_⟩
      obtain ⟨P, hP0, hPz⟩ := hK_alg z
      -- Clear powers of `u` by multiplying by `t ^ N` where `N = max_i (P.coeff i).natDegree`.
      set N : ℕ := Finset.sup (Finset.range (P.natDegree + 1)) (fun i ↦ (P.coeff i).natDegree)
      let revCoeff : Polynomial ℂ → Polynomial ℂ := fun p ↦
        ∑ j ∈ Finset.range (N + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (N - j)
      let Q : Polynomial (Polynomial ℂ) :=
        ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (revCoeff (P.coeff i)) * Polynomial.X ^ i
      have hrev_ev : ∀ i ∈ Finset.range (P.natDegree + 1),
          Polynomial.aeval u⁻¹ (revCoeff (P.coeff i)) =
            (u⁻¹) ^ N * Polynomial.aeval u (P.coeff i) := by
        intro i hi
        have hle : (P.coeff i).natDegree ≤ N := Finset.le_sup (f := fun i ↦ (P.coeff i).natDegree) hi
        rw [Polynomial.aeval_eq_sum_range' (by omega : (P.coeff i).natDegree < N + 1)]
        simp only [revCoeff, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [Algebra.smul_def, inv_pow, inv_pow]
        have h2 : u ^ N = u ^ (N - j) * u ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [h2]; field_simp [pow_ne_zero j hu0, pow_ne_zero (N - j) hu0]
      have hQ_ne : Q ≠ 0 := by
        intro h0
        have hc := congr_arg (fun R : Polynomial (Polynomial ℂ) ↦ R.coeff P.natDegree) h0
        rw [Polynomial.coeff_zero] at hc
        have hQc : Q.coeff P.natDegree = revCoeff (P.coeff P.natDegree) := by
          dsimp only [Q]; rw [Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single P.natDegree]
          · simp
          · intro b _ hne
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
        rw [hQc] at hc
        have hev := hrev_ev P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))
        rw [hc, map_zero] at hev
        have hlc0 : Polynomial.aeval u (P.coeff P.natDegree) = 0 :=
          (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero N (inv_ne_zero hu0))
        exact Polynomial.leadingCoeff_ne_zero.mpr hP0
          (hu_inj (by rw [Polynomial.leadingCoeff, hlc0, map_zero]))
      have hQ_ev : Polynomial.eval₂ (Polynomial.aeval u⁻¹ : Polynomial ℂ →ₐ[ℂ] K).toRingHom z Q = 0 := by
        dsimp only [Q]
        rw [Polynomial.eval₂_finsetSum]
        have h1 : ∑ i ∈ Finset.range (P.natDegree + 1),
            Polynomial.eval₂ (Polynomial.aeval u⁻¹ : Polynomial ℂ →ₐ[ℂ] K).toRingHom z
              (Polynomial.C (revCoeff (P.coeff i)) * Polynomial.X ^ i) =
            (u⁻¹) ^ N * Polynomial.eval₂ (Polynomial.aeval u : Polynomial ℂ →ₐ[ℂ] K).toRingHom z P := by
          rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
          change Polynomial.aeval u⁻¹ (revCoeff (P.coeff i)) * z ^ i =
            (u⁻¹) ^ N * (Polynomial.aeval u (P.coeff i) * z ^ i)
          rw [hrev_ev i hi]; ring
        rw [h1, hPz, mul_zero]
      exact ⟨Q, hQ_ne, hQ_ev⟩
  obtain ⟨t, c₀, htV, ht_max, ht_inj, ht_alg⟩ := hex_t
  -- Now for any `z ∈ V`, clear `(X - C c₀)` factors from its algebraic relation over `ℂ[t]`.
  intro z hzV
  obtain ⟨P, hP0, hPz⟩ := ht_alg z
  have hS_ne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
  let k : ℕ := P.support.inf' hS_ne (fun i ↦ (P.coeff i).rootMultiplicity c₀)
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne
    (fun i ↦ (P.coeff i).rootMultiplicity c₀)
  have hdvd_k : ∀ i : ℕ, (Polynomial.X - Polynomial.C c₀) ^ k ∣ P.coeff i := by
    intro i
    by_cases hi : i ∈ P.support
    · have hle : k ≤ (P.coeff i).rootMultiplicity c₀ := Finset.inf'_le _ hi
      exact (Polynomial.le_rootMultiplicity_iff (Polynomial.mem_support_iff.mp hi)).mp hle
    · rw [Polynomial.notMem_support_iff.mp hi]; exact dvd_zero _
  choose cQ hcQ using hdvd_k
  let Q : Polynomial (Polynomial ℂ) :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (cQ i) * Polynomial.X ^ i
  have hQ_coeff : ∀ i, Q.coeff i = if i ≤ P.natDegree then cQ i else 0 := by
    intro i; dsimp only [Q]; rw [Polynomial.finsetSum_coeff]
    by_cases hi : i ≤ P.natDegree
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_eq_single i]
      · simp
      · intro b _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finset.mem_range] at hb
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  have hQ_ev : Polynomial.eval₂ (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K).toRingHom z Q = 0 := by
    have hmul : (t - algebraMap ℂ K c₀) ^ k *
        Polynomial.eval₂ (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K).toRingHom z Q = 0 := by
      rw [← hPz]
      conv_rhs => rw [Polynomial.eval₂_eq_sum_range]
      dsimp only [Q]
      rw [Polynomial.eval₂_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      change (t - algebraMap ℂ K c₀) ^ k * (Polynomial.aeval t (cQ i) * z ^ i) =
        Polynomial.aeval t (P.coeff i) * z ^ i
      rw [hcQ i, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; ring
    have hne : t - algebraMap ℂ K c₀ ≠ 0 := fun h0 ↦
      Polynomial.X_sub_C_ne_zero c₀ (ht_inj (by simpa using h0))
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k hne)
  -- Evaluate coefficients at `c₀` to get a nonzero polynomial `q ∈ ℂ[Z]` with `q(z) ∈ m_V`.
  let q : Polynomial ℂ := Q.map (Polynomial.evalRingHom c₀)
  have hq_ne : q ≠ 0 := by
    intro h0
    have hci := congr_arg (fun p : Polynomial ℂ ↦ p.coeff i₀) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, hQ_coeff i₀,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Polynomial.le_natDegree_of_mem_supp i₀ hi₀_mem) h)] at hci
    change (cQ i₀).eval c₀ = 0 at hci
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hci
    have hdvd_succ : (Polynomial.X - Polynomial.C c₀) ^ (k + 1) ∣ P.coeff i₀ := by
      refine ⟨r, ?_⟩
      rw [hcQ i₀, hr, pow_succ]; ring
    have hle := (Polynomial.le_rootMultiplicity_iff
      (Polynomial.mem_support_iff.mp hi₀_mem)).mpr hdvd_succ
    omega
  have hq_max : InMaxIdeal V (Polynomial.aeval z q) := by
    have hdiff : Polynomial.aeval z q =
        Polynomial.aeval z q -
          Polynomial.eval₂ (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K).toRingHom z Q := by
      rw [hQ_ev, sub_zero]
    rw [hdiff]
    have hsum : Polynomial.aeval z q -
        Polynomial.eval₂ (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K).toRingHom z Q =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          (algebraMap ℂ K ((cQ i).eval c₀) - Polynomial.aeval t (cQ i)) * z ^ i := by
      have hq_sum : q = ∑ i ∈ Finset.range (P.natDegree + 1),
          Polynomial.C ((cQ i).eval c₀) * Polynomial.X ^ i := by
        dsimp only [q, Q]; rw [Polynomial.map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.map_mul, Polynomial.map_pow]
      rw [hq_sum, map_sum]
      dsimp only [Q]; rw [Polynomial.eval₂_finsetSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      change algebraMap ℂ K ((cQ i).eval c₀) * z ^ i - Polynomial.aeval t (cQ i) * z ^ i = _
      ring
    rw [hsum]
    refine inMaxIdeal_sum _ _ fun i _ ↦ inMaxIdeal_mul_right ?_ (V.toSubring.pow_mem hzV i)
    -- `cQ i - C ((cQ i).eval c₀)` is divisible by `X - C c₀`!
    have hroot : (cQ i - Polynomial.C ((cQ i).eval c₀)).IsRoot c₀ := by simp
    obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have heq : algebraMap ℂ K ((cQ i).eval c₀) - Polynomial.aeval t (cQ i) =
        -(Polynomial.aeval t (cQ i - Polynomial.C ((cQ i).eval c₀))) := by
      rw [map_sub, Polynomial.aeval_C]; ring
    rw [heq, hs, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    refine inMaxIdeal_neg (inMaxIdeal_mul_right ht_max ?_)
    rw [Polynomial.aeval_eq_sum_range]
    refine V.sum_mem fun j _ ↦ ?_
    rw [Algebra.smul_def]; exact V.toSubring.mul_mem (hC _) (V.toSubring.pow_mem htV j)
  exact exists_inMaxIdeal_sub_of_poly_inMaxIdeal hC hzV q.natDegree q hq_ne le_rfl hq_max


/-! ## 2. Squarefreeness Transfer from `ℂ[x, y]` to `ℂ[[x, y]]` -/

lemma exists_univariate_X0_comb_of_coprime {f g : MvPolynomial (Fin 2) ℂ}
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
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have hq : MvPolynomial.aeval ![Polynomial.C (Polynomial.X : Polynomial ℂ), (Polynomial.X : Polynomial (Polynomial ℂ))]
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) q) = Polynomial.C q := by
        induction q using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | monomial m c =>
          simp only [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, map_mul, map_pow,
            MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
            MvPolynomial.algebraMap_eq]
          rw [show (algebraMap ℂ (Polynomial (Polynomial ℂ))) c = Polynomial.C (Polynomial.C c) from rfl,
            ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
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
    classical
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


lemma squarefree_mvPolyToPowerSeries_of_not_dvd_X0 {f : MvPolynomial (Fin 2) ℂ}
    (hf0 : f ≠ 0) (hsq : Squarefree f)
    (hndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f)) :
    Squarefree (mvPolyToPowerSeries f) := by
  classical
  -- Split `f = g₁ * g₂` where every irreducible factor of `g₁` has `pderiv 1 = 0`
  -- (hence is a unit in `ℂ[[x, y]]` since `¬ X 0 ∣ f`) and every irreducible factor of `g₂`
  -- has `pderiv 1 ≠ 0` (hence `g₂` and `pderiv 1 g₂` are coprime in `ℂ[x, y]`).
  have hsplit : ∀ (h : MvPolynomial (Fin 2) ℂ),
      h ≠ 0 → Squarefree h →
      ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries h) →
      ∃ (g₁ g₂ : MvPolynomial (Fin 2) ℂ),
        h = g₁ * g₂ ∧ IsUnit (mvPolyToPowerSeries g₁) ∧
        g₂ ≠ 0 ∧ Squarefree g₂ ∧
        (∀ p : MvPolynomial (Fin 2) ℂ, p ∣ g₂ → p ∣ MvPolynomial.pderiv 1 g₂ → IsUnit p) := by
    intro h
    induction h using WfDvdMonoid.induction_on_irreducible with
    | zero => intro hh0; exact absurd rfl hh0
    | unit u hu =>
      intro _ _ _
      refine ⟨u, 1, (mul_one u).symm, hu.map mvPolyToPSAlgHom.toRingHom, one_ne_zero,
        squarefree_one, fun p hp _ ↦ isUnit_of_dvd_one hp⟩
    | mul q p hq0 hp_irr ih =>
      intro hh0 hsq_h hnd_h
      have hq : p * q = p * q := rfl
      have hp0 : p ≠ 0 := hp_irr.ne_zero
      have hsq_q : Squarefree q := hsq_h.squarefree_of_dvd ⟨p, mul_comm p q⟩
      have hnd_q : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries q) := fun hd ↦ by
        apply hnd_h
        rw [show mvPolyToPowerSeries (p * q) =
          mvPolyToPowerSeries p * mvPolyToPowerSeries q from map_mul mvPolyToPSAlgHom p q]
        exact dvd_mul_of_dvd_right hd _
      obtain ⟨g₁, g₂, hq_eq, hg₁_u, hg₂0, hsq_g₂, hcop_g₂⟩ := ih hq0 hsq_q hnd_q
      by_cases hpd : MvPolynomial.pderiv 1 p = 0
      · -- `p` depends only on `X 0`, and `¬ X 0 ∣ p`, so `p.coeff 0 ≠ 0`, hence `mvPolyToPowerSeries p` is a unit!
        have hp_cc : p.coeff 0 ≠ 0 := by
          intro hc0
          have h0 : ∀ e : Fin 2 →₀ ℕ, e 1 ≠ 0 → p.coeff e = 0 := by
            intro e he1
            have h1 := congr_arg (fun r : MvPolynomial (Fin 2) ℂ ↦
              r.coeff (e - Finsupp.single 1 1)) hpd
            rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at h1
            have hadd : e - Finsupp.single (1 : Fin 2) 1 + Finsupp.single 1 1 = e := by
              ext i; fin_cases i <;> simp <;> omega
            have hsub : (((e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 : ℕ) : ℂ) + 1 = (e 1 : ℂ) := by
              have hnat : ((e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) + 1 = e 1 := by
                rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
              exact_mod_cast hnat
            rw [hadd, hsub] at h1
            simp only [Finsupp.coe_zero, Pi.zero_apply] at h1
            exact (mul_eq_zero.mp h1).resolve_right (Nat.cast_ne_zero.mpr he1)
          have hX0_p : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries p := by
            rw [X0_dvd_iff]; intro j
            rcases j with _ | j
            · rw [show evalU0 (mvPolyToPowerSeries p) 0 = p.coeff (Finsupp.single 1 0) from rfl, Finsupp.single_zero]; exact hc0
            · exact h0 (Finsupp.single 1 (j + 1)) (by simp)
          apply hnd_h
          rw [hq, show mvPolyToPowerSeries (p * q) =
            mvPolyToPowerSeries p * mvPolyToPowerSeries q from map_mul mvPolyToPSAlgHom p q]
          exact dvd_mul_of_dvd_left hX0_p _
        have hp_u : IsUnit (mvPolyToPowerSeries p) :=
          (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hp_cc)
        refine ⟨p * g₁, g₂, by rw [hq, hq_eq]; ring, ?_, hg₂0, hsq_g₂, hcop_g₂⟩
        rw [show mvPolyToPowerSeries (p * g₁) =
          mvPolyToPowerSeries p * mvPolyToPowerSeries g₁ from map_mul mvPolyToPSAlgHom p g₁]
        exact hp_u.mul hg₁_u
      · -- `pderiv 1 p ≠ 0`: put `p` into `g₂`!
        have hp_nd_g₂ : ¬ (p ∣ g₂) := by
          intro hd
          have hsq_p : p * p ∣ p * q := by
            rcases hd with ⟨r, hr⟩
            exact ⟨g₁ * r, by rw [hq, hq_eq, hr]; ring⟩
          exact hp_irr.not_isUnit (hsq_h p hsq_p)
        have hcop_pg₂ : ∀ r, r ∣ p * g₂ → r ∣ MvPolynomial.pderiv 1 (p * g₂) → IsUnit r := by
          intro r hr1 hr2
          by_contra hnu
          have hr0 : r ≠ 0 := fun h0 ↦ mul_ne_zero hp0 hg₂0 (zero_dvd_iff.mp (h0 ▸ hr1))
          obtain ⟨t, ht_irr, ht_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr0
          have ht_prime : Prime t := UniqueFactorizationMonoid.irreducible_iff_prime.mp ht_irr
          have ht1 : t ∣ p * g₂ := dvd_trans ht_dvd hr1
          have ht2 : t ∣ MvPolynomial.pderiv 1 (p * g₂) := dvd_trans ht_dvd hr2
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at ht2
          rcases ht_prime.dvd_or_dvd ht1 with htp | htg₂
          · -- `t ∣ p` → `t` and `p` are associated!
            have hass : Associated t p := by
              rcases htp with ⟨u, hu⟩
              exact ⟨(hp_irr.isUnit_or_isUnit hu).resolve_left ht_irr.not_isUnit |>.unit, hu.symm⟩
            have hp_dvd_sum : p ∣ p * MvPolynomial.pderiv 1 g₂ + g₂ * MvPolynomial.pderiv 1 p :=
              dvd_trans hass.symm.dvd ht2
            have hp_dvd_prod : p ∣ g₂ * MvPolynomial.pderiv 1 p :=
              (dvd_add_right (dvd_mul_right p _)).mp hp_dvd_sum
            have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
            rcases hp_prime.dvd_or_dvd hp_dvd_prod with hpg | hppd
            · exact hp_nd_g₂ hpg
            · -- `p ∣ pderiv 1 p` with `pderiv 1 p ≠ 0`: impossible by `X 1`-degree (`mv2ToPolyY`)!
              have h1 := congr_arg mv2ToPolyY (hppd.choose_spec)
              rw [map_mul, mv2ToPolyY_pderiv1] at h1
              have hne : (mv2ToPolyY p).derivative ≠ 0 := fun h0 ↦
                hpd (mv2ToPolyY_injective (by rw [mv2ToPolyY_pderiv1, h0, map_zero]))
              have hq_ne : mv2ToPolyY hppd.choose ≠ 0 := fun h0 ↦ hne (by rw [h1, h0, mul_zero])
              have hp_ne : mv2ToPolyY p ≠ 0 := fun h0 ↦ hp0 (mv2ToPolyY_injective (by rw [h0, map_zero]))
              have hdeg_mul := Polynomial.natDegree_mul hp_ne hq_ne
              rw [← h1] at hdeg_mul
              have hdeg_lt : (mv2ToPolyY p).derivative.natDegree < (mv2ToPolyY p).natDegree := by
                have hpos : 1 ≤ (mv2ToPolyY p).natDegree := by
                  by_contra h0
                  have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : (mv2ToPolyY p).natDegree = 0)
                  rw [hC, Polynomial.derivative_C] at hne; exact hne rfl
                exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le _) (by omega)
              omega
          · -- `t ∣ g₂`: since `¬ p ∣ g₂`, `¬ t ∣ p`, so `t ∣ pderiv 1 g₂`, contradicting `hcop_g₂`!
            have ht_nd_p : ¬ (t ∣ p) := by
              intro htp
              rcases htp with ⟨u, hu⟩
              have hu' : IsUnit u := (hp_irr.isUnit_or_isUnit hu).resolve_left ht_irr.not_isUnit
              have hass : Associated t p := ⟨hu'.unit, hu.symm⟩
              exact hp_nd_g₂ (dvd_trans hass.symm.dvd htg₂)
            have ht_dvd_prod : t ∣ p * MvPolynomial.pderiv 1 g₂ :=
              (dvd_add_left (dvd_mul_of_dvd_left htg₂ _)).mp ht2
            have ht_pd : t ∣ MvPolynomial.pderiv 1 g₂ :=
              (ht_prime.dvd_or_dvd ht_dvd_prod).resolve_left ht_nd_p
            exact ht_irr.not_isUnit (hcop_g₂ t htg₂ ht_pd)
        refine ⟨g₁, p * g₂, by rw [hq, hq_eq]; ring, hg₁_u, mul_ne_zero hp0 hg₂0,
          hsq_h.squarefree_of_dvd ⟨g₁, by rw [hq, hq_eq]; ring⟩, hcop_pg₂⟩
  obtain ⟨g₁, g₂, hf_eq, hg₁_u, hg₂0, _, hcop_g₂⟩ := hsplit f hf0 hsq hndX0
  -- Now prove `Squarefree (mvPolyToPowerSeries f)`.
  intro q hq_sq
  by_contra hq_nu
  have hq_sq_g₂ : q * q ∣ mvPolyToPowerSeries g₂ := by
    rw [hf_eq, show mvPolyToPowerSeries (g₁ * g₂) =
      mvPolyToPowerSeries g₁ * mvPolyToPowerSeries g₂ from map_mul mvPolyToPSAlgHom g₁ g₂] at hq_sq
    rcases hg₁_u with ⟨u₁, hu₁⟩
    rcases hq_sq with ⟨r, hr⟩
    refine ⟨(↑(u₁⁻¹) : MvPowerSeries (Fin 2) ℂ) * r, ?_⟩
    have h1 := congr_arg ((↑(u₁⁻¹) : MvPowerSeries (Fin 2) ℂ) * ·) hr
    rw [← hu₁, ← mul_assoc, Units.inv_mul, one_mul] at h1
    linear_combination h1
  have hq_g₂ : q ∣ mvPolyToPowerSeries g₂ := dvd_trans (dvd_mul_right q q) hq_sq_g₂
  have hq_pd : q ∣ mvPolyToPowerSeries (MvPolynomial.pderiv 1 g₂) := by
    rcases hq_sq_g₂ with ⟨r, hr⟩
    rw [← psDeriv_mvPolyToPowerSeries, hr, psDeriv_mul, psDeriv_mul]
    exact ⟨q * psDeriv 1 r + (psDeriv 1 q * r + psDeriv 1 q * r), by ring⟩
  by_cases hpd0 : MvPolynomial.pderiv 1 g₂ = 0
  · -- If `pderiv 1 g₂ = 0`, then `g₂` is a unit (by `hcop_g₂ g₂`), so `q` is a unit!
    have hg₂_u : IsUnit g₂ := hcop_g₂ g₂ dvd_rfl (by rw [hpd0]; exact dvd_zero _)
    exact hq_nu (isUnit_of_dvd_unit hq_g₂ (hg₂_u.map mvPolyToPSAlgHom.toRingHom))
  · obtain ⟨u, v, R, hR0, hbez⟩ := exists_univariate_X0_comb_of_coprime hg₂0 hpd0 hcop_g₂
    have hq_R : q ∣ mvPolyToPowerSeries (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) R) := by
      rw [← hbez, show mvPolyToPowerSeries (u * g₂ + v * MvPolynomial.pderiv 1 g₂) =
        mvPolyToPowerSeries u * mvPolyToPowerSeries g₂ +
        mvPolyToPowerSeries v * mvPolyToPowerSeries (MvPolynomial.pderiv 1 g₂) from by
          show mvPolyToPSAlgHom (u * g₂ + v * MvPolynomial.pderiv 1 g₂) =
            mvPolyToPSAlgHom u * mvPolyToPSAlgHom g₂ +
            mvPolyToPSAlgHom v * mvPolyToPSAlgHom (MvPolynomial.pderiv 1 g₂)
          rw [map_add, map_mul, map_mul]]
      exact dvd_add (dvd_mul_of_dvd_right hq_g₂ _) (dvd_mul_of_dvd_right hq_pd _)
    -- `mvPolyToPowerSeries (aeval (X 0) R) = embedX0 (R : PowerSeries ℂ)`!
    -- Factor out `X 0 ^ k` where `k = sInf { n | R.coeff n ≠ 0 }`!
    have hne_R : { n : ℕ | R.coeff n ≠ 0 }.Nonempty := by
      refine ⟨R.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hR0⟩
    set k := sInf { n : ℕ | R.coeff n ≠ 0 }
    have hk_ne : R.coeff k ≠ 0 := Nat.sInf_mem hne_R
    have hR_eq : mvPolyToPowerSeries (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) R) =
        X 0 ^ k * embedX0 (PowerSeries.mk fun n ↦ R.coeff (n + k)) := by
      ext e
      rw [coeff_X0_pow_mul']
      have haev_c : (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) R).coeff e =
          if e 1 = 0 then R.coeff (e 0) else 0 := by
        rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
        by_cases he1 : e 1 = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he1 h)]
          by_cases he0 : e 0 ≤ R.natDegree
          · rw [Finset.sum_eq_single (e 0)]
            · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
              have hfmt : Finsupp.single (0 : Fin 2) (e 0) = e := by ext i; fin_cases i <;> simp [he1]
              rw [hfmt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
            · intro i _ hne
              rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
                MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
              have hne' : Finsupp.single (0 : Fin 2) i ≠ e := fun h ↦
                hne (by have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 0) h; simpa using this)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
            have hne' : Finsupp.single (0 : Fin 2) i ≠ e := fun h ↦ by
              have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 0) h; simp at this; omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he1)]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          have hne' : Finsupp.single (0 : Fin 2) i ≠ e := fun h ↦
            he1 (by have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 1) h; simpa using this.symm)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
      change (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) R).coeff e = _
      rw [haev_c]
      by_cases hle : k ≤ e 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), coeff_embedX0]
        by_cases he1 : e 1 = 0
        · simp only [he1, ↓reduceIte, Finsupp.tsub_apply,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Nat.sub_zero, Finsupp.single_eq_same, PowerSeries.coeff_mk, Nat.sub_add_cancel hle]
        · simp [he1, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
        by_cases he1 : e 1 = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he1 h)]
          by_contra hc
          exact hle (Nat.sInf_le hc)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he1)]
    have huR : IsUnit (embedX0 (PowerSeries.mk fun n ↦ R.coeff (n + k))) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, coeff_embedX0]
      simpa using isUnit_iff_ne_zero.mpr hk_ne
    rw [hR_eq] at hq_R
    have hq_Xk : q ∣ X 0 ^ k := by
      rcases huR with ⟨uR, huR_eq⟩
      rcases hq_R with ⟨r, hr⟩
      refine ⟨r * (↑(uR⁻¹) : MvPowerSeries (Fin 2) ℂ), ?_⟩
      have h1 := congr_arg (· * (↑(uR⁻¹) : MvPowerSeries (Fin 2) ℂ)) hr
      rw [← huR_eq, mul_assoc, Units.mul_inv, mul_one] at h1
      linear_combination h1
    -- Since `q` is a non-unit dividing `X 0 ^ k`, `X 0 ∣ q`!
    -- Indeed, `sliceX q 0` divides `sliceX (X 0 ^ k) 0`: if `k = 0` then `q ∣ 1` (unit);
    -- if `k ≥ 1` then `X 0 ∣ X 0 ^ k`, so `X 0` divides `q * r` and wait:
    -- `q ∣ X 0 ^ k` with `¬ IsUnit q` → `∃ p, Prime p ∧ p ∣ q` → `p ∣ X 0 ^ k` → `p ∣ X 0` → `X 0 ∣ p ∣ q`!
    have hq0 : q ≠ 0 := fun h0 ↦ by
      have h1 := zero_dvd_iff.mp (h0 ▸ hq_Xk)
      have h2 := congr_arg (coeff (Finsupp.single (0 : Fin 2) k)) h1
      rw [X_pow_eq, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_zero] at h2
      exact one_ne_zero h2
    have hq_cc : constantCoeff q = 0 := by
      by_contra hne
      exact hq_nu ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hne))
    obtain ⟨p, hp_prime, _, hp_dvd⟩ := exists_prime_dvd_of_nonunit q hq0 hq_cc
    have hp_X0 : p ∣ (X 0 : MvPowerSeries (Fin 2) ℂ) :=
      hp_prime.dvd_of_dvd_pow (dvd_trans hp_dvd hq_Xk)
    have hX0_irr : Irreducible (X 0 : MvPowerSeries (Fin 2) ℂ) := by
      refine ⟨fun hu ↦ (one_ne_zero (α := ℂ)) (by
          have := isUnit_iff_ne_zero.mp (hu.map constantCoeff); simp at this),
        fun a b hab ↦ ?_⟩
      by_contra hnor; push Not at hnor
      have ha0 : constantCoeff a = 0 := by
        by_contra hne
        exact hnor.1 ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hne))
      have hb0 : constantCoeff b = 0 := by
        by_contra hne
        exact hnor.2 ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hne))
      have hc := congr_arg (coeff (Finsupp.single (0 : Fin 2) 1)) hab
      rw [coeff_X_eq, coeff_mul] at hc
      have hsum0 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 2) 1),
          coeff x.1 a * coeff x.2 b = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx0 : x.1 0 + x.2 0 = 1 := by
          have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 0) hx; simpa using this
        have hx1 : x.1 1 + x.2 1 = 0 := by
          have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 1) hx; simpa using this
        by_cases h1 : x.1 0 = 0
        · have hx1_0 : x.1 = 0 := by ext i; fin_cases i <;> simp [h1] <;> omega
          rw [hx1_0, coeff_zero_eq_constantCoeff, ha0, zero_mul]
        · have hx2_0 : x.2 = 0 := by ext i; fin_cases i <;> simp <;> omega
          rw [hx2_0, coeff_zero_eq_constantCoeff, hb0, mul_zero]
      rw [hsum0] at hc; simp at hc
    rcases hp_X0 with ⟨uX, huX⟩
    have huX_u : IsUnit uX := (hX0_irr.isUnit_or_isUnit huX).resolve_left hp_prime.not_isUnit
    have hX0_p : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ p := by
      rcases huX_u with ⟨uX', rfl⟩
      exact ⟨(↑(uX'⁻¹) : MvPowerSeries (Fin 2) ℂ), by rw [huX, mul_assoc, Units.mul_inv, mul_one]⟩
    have hX0_f : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f := by
      rw [hf_eq, show mvPolyToPowerSeries (g₁ * g₂) =
        mvPolyToPowerSeries g₁ * mvPolyToPowerSeries g₂ from map_mul mvPolyToPSAlgHom g₁ g₂]
      exact dvd_mul_of_dvd_right (dvd_trans hX0_p (dvd_trans hp_dvd hq_g₂)) _
    exact hndX0 hX0_f


/-! ## 3. Regular-Point Non-Dicriticality and Chart Matrix Construction -/

private lemma psDeriv1D_pow (φ : PowerSeries ℂ) (n : ℕ) :
    psDeriv1D (φ ^ n) = PowerSeries.C (n : ℂ) * φ ^ (n - 1) * psDeriv1D φ := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : PowerSeries ℂ) = PowerSeries.C 1 from (map_one PowerSeries.C).symm,
      psDeriv1D_C, Nat.cast_zero, map_zero, zero_mul, zero_mul]
  | succ k ih =>
    rw [pow_succ, psDeriv1D_mul, ih]
    rcases k with _ | k
    · simp [pow_zero, Nat.cast_one]
    · have hpow : φ ^ k * φ = φ ^ (k + 1) := (pow_succ φ k).symm
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      linear_combination (PowerSeries.C ((k : ℂ) + 1) * psDeriv1D φ) * hpow

private lemma bridge_evalCurve_C (a : ℂ) {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (C a) φ = PowerSeries.C a := by
  have h1 : (C a : MvPowerSeries (Fin 2) ℂ) = embedX0 (PowerSeries.C a) := by
    ext e; rw [coeff_embedX0, coeff_C]
    by_cases he : e = 0
    · subst he; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he)]
      by_cases he1 : e 1 = 0
      · simp only [he1, ↓reduceIte, PowerSeries.coeff_C]
        have he0 : e 0 ≠ 0 := fun h0 ↦ he (by ext i; fin_cases i <;> simp [h0, he1])
        simp [he0]
      · simp [he1]
  rw [h1, evalCurve_embedX0 _ _ hφ]

private lemma bridge_evalCurve_X0 {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (X 0) φ = PowerSeries.X := by
  have h1 : (X 0 : MvPowerSeries (Fin 2) ℂ) = embedX0 PowerSeries.X := by
    ext e; rw [coeff_embedX0, coeff_X]
    by_cases he1 : e 1 = 0
    · simp only [he1, ↓reduceIte, PowerSeries.coeff_X]
      by_cases h1 : e = Finsupp.single 0 1
      · subst h1; simp
      · have h2 : e 0 ≠ 1 := fun h0 ↦ h1 (by ext i; fin_cases i <;> simp [he1, h0])
        simp [h1, h2]
    · simp only [he1, ↓reduceIte]
      have hne : e ≠ Finsupp.single 0 1 := fun h ↦ he1 (by rw [h]; simp)
      simp [hne]
  rw [h1, evalCurve_embedX0 _ _ hφ]

private lemma bridge_evalCurve_pow (f : MvPowerSeries (Fin 2) ℂ) (k : ℕ) {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    evalCurve (f ^ k) φ = (evalCurve f φ) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one C, bridge_evalCurve_C _ hφ, map_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, evalCurve_mul _ _ hφ, ih]

private lemma coeff_pow_eq_zero_of_cc_zero {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    ∀ (k j : ℕ), j < k → PowerSeries.coeff j (φ ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hφ, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_evalCurve_eq_zero_of_order {g : MvPowerSeries (Fin 2) ℂ} {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) {N : ℕ}
    (hg : ∀ d : Fin 2 →₀ ℕ, totalDeg d < N → coeff d g = 0)
    {n : ℕ} (hn : n < N) :
    PowerSeries.coeff n (evalCurve g φ) = 0 := by
  rw [coeff_evalCurve, coeff_subst (hasSubst_curve hφ)]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  by_cases hd : totalDeg d < N
  · rw [hg d hd, zero_smul]
  · rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have hcoeff : coeff (Finsupp.single (0 : Fin 2) n)
        ((X 0 : MvPowerSeries (Fin 2) ℂ) ^ d 0 * embedX0 φ ^ d 1) = 0 := by
      rw [← embedX0_X, ← embedX0_pow, ← embedX0_pow, ← embedX0_mul, coeff_embedX0]
      simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
        Finsupp.single_eq_same, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp1 : p.1 < d 0
      · rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]
      · have hp2 : p.2 < d 1 := by unfold totalDeg at hd; omega
        rw [coeff_pow_eq_zero_of_cc_zero hφ (d 1) p.2 hp2, mul_zero]
    rw [hcoeff, mul_zero]

private lemma psDeriv1D_evalCurve (g : MvPowerSeries (Fin 2) ℂ) {φ : PowerSeries ℂ}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    psDeriv1D (evalCurve g φ) =
      evalCurve (psDeriv 0 g) φ + evalCurve (psDeriv 1 g) φ * psDeriv1D φ := by
  ext n
  set N := n + 2
  let S : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  let g_lo : MvPowerSeries (Fin 2) ℂ :=
    ∑ p ∈ S, C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) * X 0 ^ p.1 * X 1 ^ p.2
  let g_hi : MvPowerSeries (Fin 2) ℂ := g - g_lo
  have hg_hi : ∀ d : Fin 2 →₀ ℕ, totalDeg d < N → coeff d g_hi = 0 := by
    intro d hd
    have hd0 : d 0 ∈ Finset.range N := Finset.mem_range.mpr (by unfold totalDeg at hd; omega)
    have hd1 : d 1 ∈ Finset.range N := Finset.mem_range.mpr (by unfold totalDeg at hd; omega)
    have hlo : coeff d g_lo = coeff d g := by
      simp only [g_lo, map_sum]
      rw [Finset.sum_eq_single (d 0, d 1)]
      · rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
        have hfmt : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d := by
          ext i; fin_cases i <;> simp
        rw [hfmt]; simp
      · intro p _ hne
        rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
        have hne' : d ≠ Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 := by
          intro hEq; apply hne
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
          simp at h0 h1; exact Prod.ext h0.symm h1.symm
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_product.mpr ⟨hd0, hd1⟩) hnot
    simp [g_hi, hlo]
  have hsplit : g = g_lo + g_hi := (add_sub_cancel g_lo g).symm
  have hsum_ev : ∀ (T : Finset (ℕ × ℕ)) (F : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ),
      evalCurve (∑ p ∈ T, F p) φ = ∑ p ∈ T, evalCurve (F p) φ := fun T F ↦ by
    induction T using Finset.cons_induction with
    | empty =>
      ext k; rw [Finset.sum_empty, Finset.sum_empty, coeff_evalCurve,
        ← substAlgHom_apply (hasSubst_curve hφ), map_zero, map_zero, map_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, evalCurve_add _ _ hφ, ih]
  have hsum_pd1 : ∀ (T : Finset (ℕ × ℕ)) (F : ℕ × ℕ → PowerSeries ℂ),
      psDeriv1D (∑ p ∈ T, F p) = ∑ p ∈ T, psDeriv1D (F p) := fun T F ↦ by
    induction T using Finset.cons_induction with
    | empty => ext k; simp [coeff_psDeriv1D]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, psDeriv1D_add, ih]
  have hsum_pd : ∀ (j : Fin 2) (T : Finset (ℕ × ℕ)) (F : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ),
      psDeriv j (∑ p ∈ T, F p) = ∑ p ∈ T, psDeriv j (F p) := fun j T F ↦ by
    induction T using Finset.cons_induction with
    | empty => simp [psDeriv_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, psDeriv_add, ih]
  have hlo_eq : psDeriv1D (evalCurve g_lo φ) =
      evalCurve (psDeriv 0 g_lo) φ + evalCurve (psDeriv 1 g_lo) φ * psDeriv1D φ := by
    dsimp only [g_lo]
    rw [hsum_ev, hsum_pd1, hsum_pd, hsum_pd, hsum_ev, hsum_ev, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [evalCurve_mul _ _ hφ, evalCurve_mul _ _ hφ, bridge_evalCurve_C _ hφ,
      bridge_evalCurve_pow _ _ hφ, bridge_evalCurve_pow _ _ hφ, bridge_evalCurve_X0 hφ, evalCurve_X1 φ hφ]
    rw [psDeriv1D_mul, psDeriv1D_mul, psDeriv1D_C, psDeriv1D_pow, psDeriv1D_X, psDeriv1D_pow]
    have hpd0 : psDeriv 0 (C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) *
        X 0 ^ p.1 * X 1 ^ p.2) =
        C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) *
          (C (p.1 : ℂ) * X 0 ^ (p.1 - 1)) * X 1 ^ p.2 := by
      rw [psDeriv_mul, psDeriv_mul, psDeriv_C, psDeriv_pow,
        show psDeriv (0 : Fin 2) (X 0) = 1 by simp [psDeriv_X],
        psDeriv_pow, psDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    have hpd1 : psDeriv 1 (C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) *
        X 0 ^ p.1 * X 1 ^ p.2) =
        C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) * X 0 ^ p.1 *
          (C (p.2 : ℂ) * X 1 ^ (p.2 - 1)) := by
      rw [psDeriv_mul, psDeriv_mul, psDeriv_C, psDeriv_pow,
        psDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), psDeriv_pow,
        show psDeriv (1 : Fin 2) (X 1) = 1 by simp [psDeriv_X]]
      ring
    rw [hpd0, hpd1]
    simp only [evalCurve_mul _ _ hφ, bridge_evalCurve_C _ hφ, bridge_evalCurve_pow _ _ hφ,
      bridge_evalCurve_X0 hφ, evalCurve_X1 φ hφ]
    ring
  have hhi_lhs : PowerSeries.coeff n (psDeriv1D (evalCurve g_hi φ)) = 0 := by
    rw [coeff_psDeriv1D, coeff_evalCurve_eq_zero_of_order hφ hg_hi (by omega), mul_zero]
  have hhi_rhs0 : PowerSeries.coeff n (evalCurve (psDeriv 0 g_hi) φ) = 0 := by
    refine coeff_evalCurve_eq_zero_of_order hφ (N := n + 1) (fun d hd ↦ ?_) (by omega)
    rw [coeff_psDeriv, hg_hi _ (by unfold totalDeg at hd ⊢; simp; omega), mul_zero]
  have hhi_rhs1 : PowerSeries.coeff n (evalCurve (psDeriv 1 g_hi) φ * psDeriv1D φ) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h0 : PowerSeries.coeff p.1 (evalCurve (psDeriv 1 g_hi) φ) = 0 := by
      refine coeff_evalCurve_eq_zero_of_order hφ (N := n + 1) (fun d hd ↦ ?_) (by omega)
      rw [coeff_psDeriv, hg_hi _ (by unfold totalDeg at hd ⊢; simp; omega), mul_zero]
    rw [h0, zero_mul]
  conv_lhs => rw [hsplit, evalCurve_add _ _ hφ, psDeriv1D_add, map_add, hhi_lhs, add_zero]
  conv_rhs =>
    rw [hsplit, psDeriv_add, psDeriv_add, evalCurve_add _ _ hφ, evalCurve_add _ _ hφ, add_mul]
    rw [show evalCurve (psDeriv 0 g_lo) φ + evalCurve (psDeriv 0 g_hi) φ +
        (evalCurve (psDeriv 1 g_lo) φ * psDeriv1D φ +
          evalCurve (psDeriv 1 g_hi) φ * psDeriv1D φ) =
        (evalCurve (psDeriv 0 g_lo) φ + evalCurve (psDeriv 1 g_lo) φ * psDeriv1D φ) +
        (evalCurve (psDeriv 0 g_hi) φ + evalCurve (psDeriv 1 g_hi) φ * psDeriv1D φ) by ring]
    rw [map_add, map_add, map_add, hhi_rhs0, hhi_rhs1, add_zero, add_zero]
  rw [hlo_eq, map_add]

lemma exists_invertible_matrix_col2 (p : Fin 3 → ℂ) (hp : p ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.det ≠ 0 ∧ ∀ i : Fin 3, M i 2 = p i := by
  have hex : ∃ i : Fin 3, p i ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  fin_cases i₀
  · refine ⟨!![0, 0, p 0; 1, 0, p 1; 0, 1, p 2], ?_, fun i ↦ by fin_cases i <;> rfl⟩
    rw [Matrix.det_fin_three]; simpa using hi₀
  · refine ⟨!![1, 0, p 0; 0, 0, p 1; 0, 1, p 2], ?_, fun i ↦ by fin_cases i <;> rfl⟩
    rw [Matrix.det_fin_three]; simpa using hi₀
  · refine ⟨!![1, 0, p 0; 0, 1, p 1; 0, 0, p 2], ?_, fun i ↦ by fin_cases i <;> rfl⟩
    rw [Matrix.det_fin_three]; simpa using hi₀

/-- At any projective point `p ≠ 0` on a non-dicritical invariant curve `F = 0` of `ω`
(whether singular or regular for `ω`), there exists an invertible chart matrix `M` with
column 2 equal to `p` whose local foliation germ `(ω.chartA M, ω.chartB M)` is non-dicritical. -/
lemma exists_nonDicritical_chart_at {m : ℕ} (ω : HomogOneForm m)
    {F : MvPolynomial (Fin 3) ℂ} (hnd : ω.IsNonDicriticalCurve F)
    {p : Fin 3 → ℂ} (hp : p ≠ 0) (hFp : MvPolynomial.eval p F = 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
      M.det ≠ 0 ∧ (∀ i : Fin 3, M i 2 = p i) ∧
      IsNonDicriticalGerm (ω.chartA M) (ω.chartB M) := by
  by_cases hsing : ω.IsSingularAt p
  · obtain ⟨M, hMdet, hMcol, hgerm⟩ := hnd.2.2.2 p hFp hsing
    exact ⟨M, hMdet.ne_zero, hMcol, hgerm⟩
  · obtain ⟨M, hMdet, hMcol⟩ := exists_invertible_matrix_col2 p hp
    refine ⟨M, hMdet, hMcol, isNonDicriticalGerm_of_constantCoeff_ne_zero ?_⟩
    by_contra hboth; push Not at hboth
    -- Compute `constantCoeff (ω.chartA M)` and `constantCoeff (ω.chartB M)`.
    have hcc_eval : ∀ P : MvPolynomial (Fin 2) ℂ,
        constantCoeff (mvPolyToPowerSeries P) = MvPolynomial.eval ![0, 0] P := fun P ↦ by
      rw [← coeff_zero_eq_constantCoeff]
      change P.coeff 0 = MvPolynomial.eval ![0, 0] P
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      have h00 : (0 : Fin 2 → ℂ) = ![0, 0] := by funext i; fin_cases i <;> rfl
      rw [h00]
    have hcs_00 : (fun i : Fin 3 ↦ MvPolynomial.eval ![0, 0] (chartLinearSubst M i)) = p := by
      funext i; simp [chartLinearSubst, hMcol i]
    have hA0 : M 0 0 * MvPolynomial.eval p ω.A + M 1 0 * MvPolynomial.eval p ω.B +
        M 2 0 * MvPolynomial.eval p ω.C = 0 := by
      have h1 := hboth.1
      unfold HomogOneForm.chartA at h1
      rw [hcc_eval] at h1
      simpa only [map_add, map_mul, MvPolynomial.eval_C, mvEval_aeval_eq, hcs_00] using h1
    have hB0 : M 0 1 * MvPolynomial.eval p ω.A + M 1 1 * MvPolynomial.eval p ω.B +
        M 2 1 * MvPolynomial.eval p ω.C = 0 := by
      have h1 := hboth.2
      unfold HomogOneForm.chartB at h1
      rw [hcc_eval] at h1
      simpa only [map_add, map_mul, MvPolynomial.eval_C, mvEval_aeval_eq, hcs_00] using h1
    have hC0 : M 0 2 * MvPolynomial.eval p ω.A + M 1 2 * MvPolynomial.eval p ω.B +
        M 2 2 * MvPolynomial.eval p ω.C = 0 := by
      have heul := congr_arg (MvPolynomial.eval p) ω.euler
      simp only [map_add, map_mul, MvPolynomial.eval_X, map_zero] at heul
      simpa only [hMcol] using heul
    -- Hence `Mᵀ *ᵥ ![eval p ω.A, eval p ω.B, eval p ω.C] = 0`, contradicting `M.det ≠ 0` and `¬ hsing`.
    let v : Fin 3 → ℂ := ![MvPolynomial.eval p ω.A, MvPolynomial.eval p ω.B, MvPolynomial.eval p ω.C]
    have hMv : Matrix.mulVec M.transpose v = 0 := by
      funext j; fin_cases j
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v] using hA0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v] using hB0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v] using hC0
    have hdetT : IsUnit M.transpose.det := by
      rw [Matrix.det_transpose, isUnit_iff_ne_zero]; exact hMdet
    have hv0 : v = 0 := by
      have h1 := congr_arg (Matrix.mulVec M.transpose⁻¹) hMv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    apply hsing
    refine ⟨hp, ?_, ?_, ?_⟩
    · exact congr_fun hv0 0
    · exact congr_fun hv0 1
    · exact congr_fun hv0 2


/-! ## 4. Algebraic Function Field & Integrality Bridge -/

private lemma exists_valuationSubring_of_proper_ideal {K : Type*} [Field K]
    (R : Subring K) (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ V : ValuationSubring K, R ≤ V.toSubring ∧ ∀ x : R, x ∈ I → (x : K) ≠ 0 → (x : K)⁻¹ ∉ V := by
  classical
  let Valid : Subring K × Set K → Prop := fun p ↦
    R ≤ p.1 ∧ p.2 ⊆ (p.1 : Set K) ∧ (0 : K) ∈ p.2 ∧ (1 : K) ∉ p.2 ∧
    (∀ a b, a ∈ p.2 → b ∈ p.2 → a + b ∈ p.2) ∧
    (∀ a b, a ∈ p.1 → b ∈ p.2 → a * b ∈ p.2) ∧
    (∀ x : R, x ∈ I → (x : K) ∈ p.2)
  let S : Set (Subring K × Set K) := { p | Valid p }
  have hbase : (R, Subtype.val '' (I : Set R)) ∈ S := by
    refine ⟨le_rfl, ?_, ⟨0, I.zero_mem, rfl⟩, ?_, ?_, ?_, fun x hx ↦ ⟨x, hx, rfl⟩⟩
    · rintro _ ⟨x, _, rfl⟩; exact x.2
    · rintro ⟨x, hx, hx1⟩
      have hx_eq : x = 1 := Subtype.ext hx1
      exact hI (Ideal.eq_top_of_isUnit_mem I (hx_eq ▸ hx) isUnit_one)
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem ha hb, rfl⟩
    · rintro a _ ha ⟨b, hb, rfl⟩; exact ⟨⟨a, ha⟩ * b, I.mul_mem_left ⟨a, ha⟩ hb, rfl⟩
  have hzorn : ∃ m, Maximal (· ∈ S) m := by
    refine zorn_le₀ S fun C hCS hC ↦ ?_
    rcases C.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨(R, Subtype.val '' (I : Set R)), hbase, fun _ h ↦ h.elim⟩
    · have hdir : DirectedOn (· ≤ ·) C := hC.directedOn
      let Bsup : Subring K := {
        carrier := ⋃ p ∈ C, (p.1 : Set K)
        mul_mem' := by
          rintro a b ha hb
          rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
          rcases Set.mem_iUnion₂.mp hb with ⟨q, hq, hbq⟩
          obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
          exact Set.mem_iUnion₂.mpr ⟨r, hr, r.1.mul_mem (hpr.1 hap) (hqr.1 hbq)⟩
        one_mem' := Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.1.one_mem⟩
        add_mem' := by
          rintro a b ha hb
          rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
          rcases Set.mem_iUnion₂.mp hb with ⟨q, hq, hbq⟩
          obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
          exact Set.mem_iUnion₂.mpr ⟨r, hr, r.1.add_mem (hpr.1 hap) (hqr.1 hbq)⟩
        zero_mem' := Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.1.zero_mem⟩
        neg_mem' := by
          rintro a ha
          rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
          exact Set.mem_iUnion₂.mpr ⟨p, hp, p.1.neg_mem hap⟩
      }
      let Msup : Set K := ⋃ p ∈ C, p.2
      have hsup_mem : (Bsup, Msup) ∈ S := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; exact Set.mem_iUnion₂.mpr ⟨p₀, hp₀, (hCS hp₀).1 hx⟩
        · intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
          exact Set.mem_iUnion₂.mpr ⟨p, hp, (hCS hp).2.1 hxp⟩
        · exact Set.mem_iUnion₂.mpr ⟨p₀, hp₀, (hCS hp₀).2.2.1⟩
        · intro h1
          rcases Set.mem_iUnion₂.mp h1 with ⟨p, hp, h1p⟩
          exact (hCS hp).2.2.2.1 h1p
        · intro a b ha hb
          rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
          rcases Set.mem_iUnion₂.mp hb with ⟨q, hq, hbq⟩
          obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
          exact Set.mem_iUnion₂.mpr ⟨r, hr, (hCS hr).2.2.2.2.1 _ _ (hpr.2 hap) (hqr.2 hbq)⟩
        · intro a b ha hb
          rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
          rcases Set.mem_iUnion₂.mp hb with ⟨q, hq, hbq⟩
          obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
          exact Set.mem_iUnion₂.mpr ⟨r, hr, (hCS hr).2.2.2.2.2.1 _ _ (hpr.1 hap) (hqr.2 hbq)⟩
        · intro x hx
          exact Set.mem_iUnion₂.mpr ⟨p₀, hp₀, (hCS hp₀).2.2.2.2.2.2 x hx⟩
      refine ⟨(Bsup, Msup), hsup_mem, fun p hp ↦ ⟨?_, ?_⟩⟩
      · intro x hx; exact Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩
      · intro x hx; exact Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩
  obtain ⟨⟨V₀, M₀⟩, hV₀, hmax⟩ := hzorn
  rcases hV₀ with ⟨hRV₀, hM₀_sub, h0M₀, h1M₀, hM₀_add, hM₀_mul, hIM₀⟩
  have hM₀_neg : ∀ a, a ∈ M₀ → -a ∈ M₀ := fun a ha ↦ by
    simpa using hM₀_mul (-1) a (V₀.neg_mem V₀.one_mem) ha
  have hM₀_sub_op : ∀ a b, a ∈ M₀ → b ∈ M₀ → a - b ∈ M₀ := fun a b ha hb ↦ by
    rw [sub_eq_add_neg]; exact hM₀_add a (-b) ha (hM₀_neg b hb)
  have hrel_of_notMem : ∀ y : K, y ∉ V₀ →
      ∃ (k : ℕ) (f : ℕ → K), (∀ i ≤ k, f i ∈ M₀) ∧
        (1 : K) = ∑ i ∈ Finset.range (k + 1), f i * y ^ i := by
    intro y hy
    let B' : Subring K := Subring.closure ((V₀ : Set K) ∪ {y})
    let M' : Set K := { z : K | ∃ (k : ℕ) (f : ℕ → K), (∀ i ≤ k, f i ∈ M₀) ∧
      z = ∑ i ∈ Finset.range (k + 1), f i * y ^ i }
    have hV₀_le : V₀ ≤ B' := fun a ha ↦ Subring.subset_closure (Or.inl ha)
    have hy_mem : y ∈ B' := Subring.subset_closure (Or.inr rfl)
    have hM₀_le : M₀ ⊆ M' := fun a ha ↦ ⟨0, fun _ ↦ a, fun _ _ ↦ ha, by simp⟩
    have hM'_sub : M' ⊆ (B' : Set K) := by
      rintro _ ⟨k, f, hf, rfl⟩
      exact B'.sum_mem fun i hi ↦
        B'.mul_mem (hV₀_le (hM₀_sub (hf i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))))
          (B'.pow_mem hy_mem i)
    have hM'_add : ∀ a b, a ∈ M' → b ∈ M' → a + b ∈ M' := by
      rintro _ _ ⟨k₁, f₁, hf₁, rfl⟩ ⟨k₂, f₂, hf₂, rfl⟩
      let k := max k₁ k₂
      let g : ℕ → K := fun i ↦ (if i ≤ k₁ then f₁ i else 0) + (if i ≤ k₂ then f₂ i else 0)
      refine ⟨k, g, fun i _ ↦ ?_, ?_⟩
      · refine hM₀_add _ _ ?_ ?_
        · split_ifs with h1; exact hf₁ i h1; exact h0M₀
        · split_ifs with h2; exact hf₂ i h2; exact h0M₀
      · simp only [g, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left k₁ k₂)))]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : i ≤ k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp [hi']
          · intro i _ hni
            have : ¬ i ≤ k₁ := fun h ↦ hni (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
            simp [this]
        · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right k₁ k₂)))]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : i ≤ k₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp [hi']
          · intro i _ hni
            have : ¬ i ≤ k₂ := fun h ↦ hni (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
            simp [this]
    have hM'_neg : ∀ a, a ∈ M' → -a ∈ M' := by
      rintro _ ⟨k, f, hf, rfl⟩
      refine ⟨k, fun i ↦ -f i, fun i hi ↦ hM₀_neg _ (hf i hi), ?_⟩
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hM'_mul : ∀ a b, a ∈ B' → b ∈ M' → a * b ∈ M' := by
      intro a b ha
      refine Subring.closure_induction (p := fun x _ ↦ ∀ c ∈ M', x * c ∈ M')
        ?_ ?_ ?_ ?_ ?_ ?_ ha b
      · rintro x (hx | rfl) _ ⟨k, f, hf, rfl⟩
        · refine ⟨k, fun i ↦ x * f i, fun i hi ↦ hM₀_mul x _ hx (hf i hi), ?_⟩
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        · refine ⟨k + 1, fun i ↦ if i = 0 then 0 else f (i - 1), fun i hi ↦ ?_, ?_⟩
          · dsimp only; split_ifs with h0; exact h0M₀; exact hf (i - 1) (by omega)
          · conv_rhs => rw [Finset.sum_range_succ']
            simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
      · intro _ _; simpa using hM₀_le h0M₀
      · intro c hc; simpa using hc
      · intro x y _ _ ihx ihy c hc; rw [add_mul]; exact hM'_add _ _ (ihx c hc) (ihy c hc)
      · intro x _ ihx c hc; rw [neg_mul]; exact hM'_neg _ (ihx c hc)
      · intro x y _ _ ihx ihy c hc; rw [mul_assoc]; exact ihx _ (ihy c hc)
    by_contra h1_not
    have hvalid' : (B', M') ∈ S :=
      ⟨le_trans hRV₀ hV₀_le, hM'_sub, hM₀_le h0M₀, h1_not, hM'_add, hM'_mul,
        fun x hx ↦ hM₀_le (hIM₀ x hx)⟩
    have hle_back : (B', M') ≤ (V₀, M₀) := hmax hvalid' ⟨hV₀_le, hM₀_le⟩
    exact hy (hle_back.1 hy_mem)
  have hval : ∀ x : K, x ∈ V₀ ∨ x⁻¹ ∈ V₀ := by
    intro x
    by_contra hnor; push Not at hnor
    have hx0 : x ≠ 0 := fun h0 ↦ hnor.1 (h0 ▸ V₀.zero_mem)
    have hcontra : ∀ (z : K), z ≠ 0 →
        ∀ (k l : ℕ), k ≤ l →
        (∃ f : ℕ → K, (∀ i ≤ k, f i ∈ M₀) ∧ (1 : K) = ∑ i ∈ Finset.range (k + 1), f i * z ^ i) →
        (∃ g : ℕ → K, (∀ j ≤ l, g j ∈ M₀) ∧ (1 : K) = ∑ j ∈ Finset.range (l + 1), g j * (z⁻¹) ^ j) →
        False := by
      suffices ∀ (n : ℕ) (z : K), z ≠ 0 → ∀ (k l : ℕ), k ≤ l → k + l ≤ n →
          (∃ f : ℕ → K, (∀ i ≤ k, f i ∈ M₀) ∧ (1 : K) = ∑ i ∈ Finset.range (k + 1), f i * z ^ i) →
          (∃ g : ℕ → K, (∀ j ≤ l, g j ∈ M₀) ∧ (1 : K) = ∑ j ∈ Finset.range (l + 1), g j * (z⁻¹) ^ j) →
          False by
        intro z hz k l hkl hf hg; exact this (k + l) z hz k l hkl le_rfl hf hg
      intro n
      induction n with
      | zero =>
        intro z _ k l _ hkl0 _ ⟨g, hg, hgeq⟩
        have hl : l = 0 := by omega
        subst hl
        simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one] at hgeq
        exact h1M₀ (hgeq ▸ hg 0 le_rfl)
      | succ n ih =>
        intro z hz k l hkl hln ⟨f, hf, hfeq⟩ ⟨g, hg, hgeq⟩
        by_cases hl0 : l = 0
        · subst hl0
          simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one] at hgeq
          exact h1M₀ (hgeq ▸ hg 0 le_rfl)
        · by_cases hk0 : k = 0
          · subst hk0
            simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one] at hfeq
            exact h1M₀ (hfeq ▸ hf 0 le_rfl)
          · have hf_split : 1 - f 0 = ∑ i ∈ Finset.range k, f (i + 1) * z ^ (i + 1) := by
              rw [hfeq, Finset.sum_range_succ']; simp
            have hg_split : g l * (z⁻¹) ^ l =
                (1 - g 0) - ∑ j ∈ Finset.range (l - 1), g (j + 1) * (z⁻¹) ^ (j + 1) := by
              have h1 : l + 1 = (l - 1 + 1) + 1 := by omega
              rw [h1, Finset.sum_range_succ, Finset.sum_range_succ'] at hgeq
              simp only [pow_zero, mul_one, show l - 1 + 1 = l by omega] at hgeq
              linear_combination -hgeq
            have hprod : (1 - f 0) * (g l * (z⁻¹) ^ l) =
                ∑ i ∈ Finset.range k, (f (i + 1) * g l) * (z⁻¹) ^ (l - (i + 1)) := by
              rw [hf_split, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi' : i + 1 ≤ l := by rw [Finset.mem_range] at hi; omega
              have hpow_cancel : z ^ (i + 1) * (z⁻¹) ^ l = (z⁻¹) ^ (l - (i + 1)) := by
                calc z ^ (i + 1) * (z⁻¹) ^ l
                    = z ^ (i + 1) * ((z⁻¹) ^ (i + 1) * (z⁻¹) ^ (l - (i + 1))) := by
                        rw [← pow_add, Nat.add_sub_cancel' hi']
                  _ = (z * z⁻¹) ^ (i + 1) * (z⁻¹) ^ (l - (i + 1)) := by
                        rw [← mul_assoc, ← mul_pow]
                  _ = (z⁻¹) ^ (l - (i + 1)) := by
                        rw [mul_inv_cancel₀ hz, one_pow, one_mul]
              calc f (i + 1) * z ^ (i + 1) * (g l * (z⁻¹) ^ l)
                  = (f (i + 1) * g l) * (z ^ (i + 1) * (z⁻¹) ^ l) := by ring
                _ = (f (i + 1) * g l) * (z⁻¹) ^ (l - (i + 1)) := by rw [hpow_cancel]
            let g' : ℕ → K := fun r ↦
              (if r = 0 then f 0 + g 0 - f 0 * g 0 else (1 - f 0) * g r) +
              (if l - r ∈ Finset.Icc 1 k then f (l - r) * g l else 0)
            have hg'_mem : ∀ r ≤ l - 1, g' r ∈ M₀ := by
              intro r hr
              refine hM₀_add _ _ ?_ ?_
              · split_ifs with hr0
                · exact hM₀_sub_op _ _ (hM₀_add _ _ (hf 0 (Nat.zero_le _)) (hg 0 (Nat.zero_le _)))
                    (hM₀_mul _ _ (hM₀_sub (hf 0 (Nat.zero_le _))) (hg 0 (Nat.zero_le _)))
                · exact hM₀_mul _ _ (V₀.sub_mem V₀.one_mem (hM₀_sub (hf 0 (Nat.zero_le _))))
                    (hg r (by omega))
              · split_ifs with hmem
                · rw [Finset.mem_Icc] at hmem
                  exact hM₀_mul _ _ (hM₀_sub (hf (l - r) hmem.2)) (hg l le_rfl)
                · exact h0M₀
            have hg'_eq : (1 : K) = ∑ r ∈ Finset.range (l - 1 + 1), g' r * (z⁻¹) ^ r := by
              simp only [g', add_mul, Finset.sum_add_distrib]
              have hpart1 : ∑ r ∈ Finset.range (l - 1 + 1),
                  (if r = 0 then f 0 + g 0 - f 0 * g 0 else (1 - f 0) * g r) * (z⁻¹) ^ r =
                  (f 0 + g 0 - f 0 * g 0) +
                  ∑ j ∈ Finset.range (l - 1), (1 - f 0) * g (j + 1) * (z⁻¹) ^ (j + 1) := by
                rw [Finset.sum_range_succ']
                simp only [pow_zero, mul_one, Nat.succ_ne_zero, ↓reduceIte]
                ring
              have hpart2 : ∑ r ∈ Finset.range (l - 1 + 1),
                  (if l - r ∈ Finset.Icc 1 k then f (l - r) * g l else 0) * (z⁻¹) ^ r =
                  ∑ i ∈ Finset.range k, (f (i + 1) * g l) * (z⁻¹) ^ (l - (i + 1)) := by
                have hbij : ∑ i ∈ Finset.range k, (f (i + 1) * g l) * (z⁻¹) ^ (l - (i + 1)) =
                    ∑ r ∈ (Finset.range (l - 1 + 1)).filter (fun r ↦ l - r ∈ Finset.Icc 1 k),
                      (f (l - r) * g l) * (z⁻¹) ^ r := by
                  refine Finset.sum_nbij (fun i ↦ l - (i + 1)) ?_ ?_ ?_ ?_
                  · intro i hi
                    rw [Finset.mem_range] at hi
                    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
                    exact ⟨by omega, by omega, by omega⟩
                  · intro i₁ hi₁ i₂ hi₂ heq
                    simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
                    dsimp only at heq; omega
                  · intro r hr
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hr
                    exact ⟨l - r - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
                  · intro i hi
                    rw [Finset.mem_range] at hi
                    have : l - (l - (i + 1)) = i + 1 := by omega
                    rw [this]
                rw [hbij, Finset.sum_filter]
                refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
              rw [hpart1, hpart2, ← hprod, hg_split]
              have hring : (1 - f 0) * ((1 - g 0) - ∑ j ∈ Finset.range (l - 1), g (j + 1) * (z⁻¹) ^ (j + 1)) =
                  (1 - f 0) * (1 - g 0) - ∑ j ∈ Finset.range (l - 1), (1 - f 0) * (g (j + 1) * (z⁻¹) ^ (j + 1)) := by
                rw [mul_sub, Finset.mul_sum]
              rw [hring]
              have hsum_eq : ∑ j ∈ Finset.range (l - 1), (1 - f 0) * g (j + 1) * (z⁻¹) ^ (j + 1) =
                  ∑ j ∈ Finset.range (l - 1), (1 - f 0) * (g (j + 1) * (z⁻¹) ^ (j + 1)) :=
                Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hsum_eq]; ring
            by_cases hkl' : k ≤ l - 1
            · exact ih z hz k (l - 1) hkl' (by omega) ⟨f, hf, hfeq⟩ ⟨g', hg'_mem, hg'_eq⟩
            · have hfeq' : (1 : K) = ∑ i ∈ Finset.range (k + 1), f i * ((z⁻¹)⁻¹) ^ i := by
                simpa [inv_inv] using hfeq
              exact ih z⁻¹ (inv_ne_zero hz) (l - 1) k (by omega) (by omega)
                ⟨g', hg'_mem, hg'_eq⟩ ⟨f, hf, hfeq'⟩
    obtain ⟨k, f, hf, hfeq⟩ := hrel_of_notMem x hnor.1
    obtain ⟨l, g, hg, hgeq⟩ := hrel_of_notMem x⁻¹ hnor.2
    by_cases hkl : k ≤ l
    · exact hcontra x hx0 k l hkl ⟨f, hf, hfeq⟩ ⟨g, hg, hgeq⟩
    · exact hcontra x⁻¹ (inv_ne_zero hx0) l k (by omega)
        ⟨g, hg, hgeq⟩ ⟨f, hf, by simpa [inv_inv] using hfeq⟩
  refine ⟨{ toSubring := V₀, mem_or_inv_mem' := hval }, hRV₀, ?_⟩
  intro x hx hx0 hinv
  exact h1M₀ (by
    have h1 := hM₀_mul (x : K)⁻¹ (x : K) hinv (hIM₀ x hx)
    rwa [inv_mul_cancel₀ hx0] at h1)

lemma monic_poly_of_forall_valuationSubring {K : Type*} [Field K] [Algebra ℂ K]
    {t r : K}
    (hr : ∀ V : ValuationSubring K, (∀ c : ℂ, algebraMap ℂ K c ∈ V) → r ∈ V) :
    ∃ P : Polynomial (Polynomial ℂ), P.Monic ∧
      Polynomial.eval₂ ((Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K).toRingHom) r P = 0 := by
  classical
  let s : Set K := Set.range (algebraMap ℂ K) ∪ {t}
  have hr_int : r ∈ (integralClosure (Subring.closure s) K).toSubring := by
    by_cases hr0 : r = 0
    · subst hr0; exact (integralClosure (Subring.closure s) K).zero_mem
    · let A : Subring K := Subring.closure s
      let R : Subring K := Subring.closure ((A : Set K) ∪ {r⁻¹})
      have hAR : A ≤ R := fun x hx ↦ Subring.subset_closure (Or.inl hx)
      have hrinv_R : r⁻¹ ∈ R := Subring.subset_closure (Or.inr rfl)
      let I : Ideal R := Ideal.span {(⟨r⁻¹, hrinv_R⟩ : R)}
      have hI_top : I = ⊤ := by
        by_contra hI_ne
        obtain ⟨V, hRV, hI_ninv⟩ := exists_valuationSubring_of_proper_ideal R I hI_ne
        have hCV : ∀ c : ℂ, algebraMap ℂ K c ∈ V := fun c ↦
          hRV (hAR (Subring.subset_closure (Or.inl ⟨c, rfl⟩)))
        have hrV : r ∈ V := hr V hCV
        have hr_not : (r⁻¹)⁻¹ ∉ V :=
          hI_ninv ⟨r⁻¹, hrinv_R⟩ (Ideal.subset_span rfl) (inv_ne_zero hr0)
        rw [inv_inv] at hr_not
        exact hr_not hrV
      have h1I : (1 : R) ∈ I := hI_top.symm ▸ Submodule.mem_top
      rw [Ideal.mem_span_singleton] at h1I
      rcases h1I with ⟨w, hw⟩
      have hR_le : R ≤ (Polynomial.eval₂RingHom (Subring.subtype A) r⁻¹).range := by
        rw [Subring.closure_le]
        rintro x (hx | rfl)
        · exact ⟨Polynomial.C ⟨x, hx⟩, by simp⟩
        · exact ⟨Polynomial.X, by simp⟩
      obtain ⟨q, hq⟩ := hR_le w.2
      let N : ℕ := q.natDegree + 1
      let P₀ : Polynomial A :=
        Polynomial.X ^ N - ∑ i ∈ Finset.range N, Polynomial.C (q.coeff i) * Polynomial.X ^ (N - 1 - i)
      have hP₀_monic : P₀.Monic := by
        refine Polynomial.monic_X_pow_sub ?_
        calc (∑ i ∈ Finset.range N, Polynomial.C (q.coeff i) * Polynomial.X ^ (N - 1 - i)).degree
            ≤ (Finset.range N).sup (fun i ↦ (Polynomial.C (q.coeff i) * Polynomial.X ^ (N - 1 - i)).degree) :=
              Polynomial.degree_sum_le _ _
          _ ≤ ((N - 1 : ℕ) : WithBot ℕ) := by
              refine Finset.sup_le fun i _ ↦ ?_
              calc (Polynomial.C (q.coeff i) * Polynomial.X ^ (N - 1 - i)).degree
                  ≤ (Polynomial.C (q.coeff i)).degree + (Polynomial.X ^ (N - 1 - i)).degree :=
                    Polynomial.degree_mul_le _ _
                _ ≤ 0 + (N - 1 - i : ℕ) := add_le_add Polynomial.degree_C_le (by simp)
                _ = ((N - 1 - i : ℕ) : WithBot ℕ) := zero_add _
                _ ≤ ((N - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast (show N - 1 - i ≤ N - 1 by omega)
          _ < (N : WithBot ℕ) := by exact_mod_cast (show N - 1 < N by omega)
      have hP₀_eval : Polynomial.eval₂ (Subring.subtype A) r P₀ = 0 := by
        have hw1 : (1 : K) = r⁻¹ * Polynomial.eval₂ (Subring.subtype A) r⁻¹ q := by
          have h : (1 : K) = r⁻¹ * (w : K) := congr_arg Subtype.val hw
          rw [← hq] at h
          exact h
        rw [Polynomial.eval₂_eq_sum_range] at hw1
        dsimp only [P₀]
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
        have hmul := congr_arg (r ^ N * ·) hw1
        rw [mul_one, ← mul_assoc, Finset.mul_sum] at hmul
        have hN_eq : r ^ N * r⁻¹ = r ^ (N - 1) := by
          have : N = (N - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_assoc, mul_inv_cancel₀ hr0, mul_one]
        rw [hN_eq] at hmul
        have hsum_eq : ∑ i ∈ Finset.range N,
            Polynomial.eval₂ (Subring.subtype A) r (Polynomial.C (q.coeff i) * Polynomial.X ^ (N - 1 - i)) =
            ∑ i ∈ Finset.range N, r ^ (N - 1) * ((q.coeff i : K) * (r⁻¹) ^ i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
          change (q.coeff i : K) * r ^ (N - 1 - i) = r ^ (N - 1) * ((q.coeff i : K) * (r⁻¹) ^ i)
          have hpow : r ^ (N - 1) * (r⁻¹) ^ i = r ^ (N - 1 - i) := by
            have hsplit : N - 1 = (N - 1 - i) + i := by omega
            conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0, one_pow, mul_one]
          rw [← hpow]; ring
        have hmul' : r ^ N = ∑ i ∈ Finset.range N, r ^ (N - 1) * ((q.coeff i : K) * (r⁻¹) ^ i) := hmul
        rw [hsum_eq, ← hmul', sub_self]
      exact ⟨P₀, hP₀_monic, hP₀_eval⟩
  obtain ⟨P₀, hP₀_monic, hP₀_eval⟩ := hr_int
  have hsub_range : Subring.closure s ≤ (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K).range.toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨c, rfl⟩ | rfl)
    · exact ⟨Polynomial.C c, by simp⟩
    · exact ⟨Polynomial.X, by simp⟩
  have hlift_ex : ∀ a : Subring.closure s, ∃ q : Polynomial ℂ, Polynomial.aeval t q = a.1 :=
    fun a ↦ hsub_range a.2
  let lift : Subring.closure s → Polynomial ℂ := fun a ↦
    if a = 0 then 0 else if a = 1 then 1 else Classical.choose (hlift_ex a)
  have hlift_spec : ∀ a : Subring.closure s, Polynomial.aeval t (lift a) = a.1 := by
    intro a; dsimp only [lift]
    split_ifs with h0 h1
    · rw [h0, map_zero]; rfl
    · rw [h1, map_one]; rfl
    · exact Classical.choose_spec (hlift_ex a)
  have hlift_one : lift 1 = 1 := by
    dsimp only [lift]; rw [if_neg one_ne_zero, if_pos rfl]
  let d := P₀.natDegree
  let P : Polynomial (Polynomial ℂ) :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (lift (P₀.coeff i))
  have hP_coeff : ∀ j, P.coeff j = if j ≤ d then lift (P₀.coeff j) else 0 := by
    intro j
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j ≤ d
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp [Polynomial.coeff_monomial]
      · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [Polynomial.coeff_monomial, show i ≠ j by omega]
  have hP_deg : P.natDegree = d := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      rw [hP_coeff, if_neg (by omega)]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hP_coeff, if_pos le_rfl]
      have hlc : P₀.coeff d = 1 := hP₀_monic.leadingCoeff
      rw [hlc, hlift_one]; exact one_ne_zero
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff, if_pos le_rfl]
    have hlc : P₀.coeff d = 1 := hP₀_monic.leadingCoeff
    rw [hlc, hlift_one]
  refine ⟨P, hP_monic, ?_⟩
  have hev : Polynomial.eval₂ ((Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] K).toRingHom) r P =
      Polynomial.eval₂ (Subring.subtype (Subring.closure s)) r P₀ := by
    rw [Polynomial.eval₂_eq_sum_range' _ (hP_deg.le.trans_lt (Nat.lt_succ_self d)),
      Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self d)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [hP_coeff, if_pos (by omega)]
    change Polynomial.aeval t (lift (P₀.coeff i)) * r ^ i = (P₀.coeff i).1 * r ^ i
    rw [hlift_spec]
  rw [hev]
  exact hP₀_eval

lemma curve_field_algebraic_over_gen {K : Type*} [Field K] [Algebra ℂ K]
    (π : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] K)
    (hsurj_frac : ∀ z : K, ∃ a b : MvPolynomial (Fin 2) ℂ, π b ≠ 0 ∧ z = π a / π b)
    (g : MvPolynomial (Fin 2) ℂ) (hg0 : g ≠ 0) (hπg : π g = 0)
    (hg_var1 : ∃ e ∈ g.support, 0 < e 1)
    (hu_inj : Function.Injective (Polynomial.aeval (π (MvPolynomial.X 0)) : Polynomial ℂ →ₐ[ℂ] K)) :
    ∀ z : K, ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧
      Polynomial.eval₂ (Polynomial.aeval (π (MvPolynomial.X 0)) : Polynomial ℂ →ₐ[ℂ] K).toRingHom z P = 0 := by
  classical
  set u : K := π (MvPolynomial.X 0)
  set v : K := π (MvPolynomial.X 1)
  -- Define the rational function subfield `L = ℂ(u) ⊆ K`.
  let L : Subfield K := {
    carrier := { x : K | ∃ p q : Polynomial ℂ, q ≠ 0 ∧ x = Polynomial.aeval u p / Polynomial.aeval u q }
    mul_mem' := by
      rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
      exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by simp [map_mul]; ring⟩
    one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
    add_mem' := by
      rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
      have h1 : Polynomial.aeval u q₁ ≠ 0 := fun h ↦ hq₁ (hu_inj (by simpa using h))
      have h2 : Polynomial.aeval u q₂ ≠ 0 := fun h ↦ hq₂ (hu_inj (by simpa using h))
      refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
      simp only [map_add, map_mul]; field_simp [h1, h2]
    zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
    neg_mem' := by
      rintro _ ⟨p, q, hq, rfl⟩
      exact ⟨-p, q, hq, by simp [neg_div]⟩
    inv_mem' := by
      rintro _ ⟨p, q, hq, rfl⟩
      by_cases hp : p = 0
      · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
      · exact ⟨q, p, hp, by simp [inv_div]⟩
  }
  have hmem_L : ∀ p : Polynomial ℂ, Polynomial.aeval u p ∈ L :=
    fun p ↦ ⟨p, 1, one_ne_zero, by simp⟩
  have hu_mem : u ∈ L := by simpa using hmem_L Polynomial.X
  have hC_mem : ∀ c : ℂ, algebraMap ℂ K c ∈ L := fun c ↦ by simpa using hmem_L (Polynomial.C c)
  -- `v` is algebraic over `L` via `mv2ToPolyY g`.
  let gY : Polynomial (Polynomial ℂ) := mv2ToPolyY g
  have hgY_ne : gY ≠ 0 := fun h0 ↦ hg0 (mv2ToPolyY_injective (by simpa [gY] using h0))
  let toL : Polynomial ℂ →+* L := {
    toFun := fun p ↦ ⟨Polynomial.aeval u p, hmem_L p⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
  }
  have htoL_inj : Function.Injective toL := fun a b hab ↦ hu_inj (congr_arg Subtype.val hab)
  let gL : Polynomial L := gY.map toL
  have hgL_ne : gL ≠ 0 := by
    intro h0
    apply hgY_ne
    apply Polynomial.ext; intro j
    have hj := congr_arg (fun P : Polynomial L ↦ P.coeff j) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
    exact htoL_inj (by rw [hj, Polynomial.coeff_zero, map_zero])
  have hgL_eval : Polynomial.aeval v gL = 0 := by
    have h1 : ∀ P : MvPolynomial (Fin 2) ℂ,
        Polynomial.aeval v ((mv2ToPolyY P).map toL) = π P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        have hC : mv2ToPolyY (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
          simp [mv2ToPolyY]
        rw [hC, Polynomial.map_C, Polynomial.aeval_C]
        change Polynomial.aeval u (Polynomial.C c) = π (MvPolynomial.C c)
        rw [Polynomial.aeval_C, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      | add p q ihp ihq => rw [map_add, Polynomial.map_add, map_add, map_add, ihp, ihq]
      | mul_X p j ih =>
        rw [map_mul, Polynomial.map_mul, map_mul, map_mul, ih]
        congr 1
        fin_cases j
        · change Polynomial.aeval v ((mv2ToPolyY (MvPolynomial.X (0 : Fin 2))).map toL) =
            π (MvPolynomial.X (0 : Fin 2))
          have hX0 : mv2ToPolyY (MvPolynomial.X (0 : Fin 2)) = Polynomial.C Polynomial.X := by
            simp [mv2ToPolyY]
          rw [hX0, Polynomial.map_C, Polynomial.aeval_C]; exact Polynomial.aeval_X u
        · change Polynomial.aeval v ((mv2ToPolyY (MvPolynomial.X (1 : Fin 2))).map toL) =
            π (MvPolynomial.X (1 : Fin 2))
          have hX1 : mv2ToPolyY (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
            simp [mv2ToPolyY]
          rw [hX1, Polynomial.map_X, Polynomial.aeval_X]
    simpa [gL, gY, h1] using hπg
  have hv_int : IsIntegral L v := (isAlgebraic_iff_isIntegral.mp ⟨gL, hgL_ne, hgL_eval⟩)
  -- Every `π a` lies in the finite `L`-subalgebra `Algebra.adjoin L {v}`, hence is integral over `L`.
  have hπ_int : ∀ a : MvPolynomial (Fin 2) ℂ, IsIntegral L (π a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      exact isIntegral_algebraMap (x := (⟨algebraMap ℂ K c, hC_mem c⟩ : L))
    | add p q ihp ihq => rw [map_add]; exact ihp.add ihq
    | mul_X p j ih =>
      rw [map_mul]
      fin_cases j
      · change IsIntegral L (π p * u)
        exact ih.mul (isIntegral_algebraMap (x := (⟨u, hu_mem⟩ : L)))
      · change IsIntegral L (π p * v)
        exact ih.mul hv_int
  -- Every `z = π a / π b` is algebraic over `L`!
  intro z
  obtain ⟨a, b, hπb, rfl⟩ := hsurj_frac z
  have hza : IsAlgebraic L (π a) := isAlgebraic_iff_isIntegral.mpr (hπ_int a)
  have hzb : IsAlgebraic L (π b) := isAlgebraic_iff_isIntegral.mpr (hπ_int b)
  have hz_alg : IsAlgebraic L (π a / π b) := by
    rw [div_eq_mul_inv]
    have hinv : IsAlgebraic L (π b)⁻¹ := hzb.inv
    exact isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp hza).mul (isAlgebraic_iff_isIntegral.mp hinv))
  obtain ⟨QL, hQL_ne, hQL_ev⟩ := hz_alg
  -- Clear denominators of `QL : Polynomial L` to get a nonzero `P : Polynomial (Polynomial ℂ)`.
  have hex_pq : ∀ i : ℕ, ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      (QL.coeff i : K) = Polynomial.aeval u p / Polynomial.aeval u q := fun i ↦ (QL.coeff i).2
  choose pOf qOf hqOf_ne hqOf_eq using hex_pq
  let d := QL.natDegree
  let D : Polynomial ℂ := ∏ i ∈ Finset.range (d + 1), qOf i
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hqOf_ne i
  have hDu_ne : Polynomial.aeval u D ≠ 0 := fun h ↦ hD_ne (hu_inj (by simpa using h))
  let P : Polynomial (Polynomial ℂ) :=
    ∑ i ∈ Finset.range (d + 1),
      Polynomial.monomial i (pOf i * ∏ j ∈ (Finset.range (d + 1)).erase i, qOf j)
  have hP_coeff : ∀ i ≤ d, P.coeff i = pOf i * ∏ j ∈ (Finset.range (d + 1)).erase i, qOf j := by
    intro i hi
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp [Polynomial.coeff_monomial]
    · intro k _ hki; simp [Polynomial.coeff_monomial, hki]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hP_ne : P ≠ 0 := by
    intro h0
    have hlc := congr_arg (fun Q : Polynomial (Polynomial ℂ) ↦ Q.coeff d) h0
    rw [hP_coeff d le_rfl, Polynomial.coeff_zero] at hlc
    have hprod_ne : (∏ j ∈ (Finset.range (d + 1)).erase d, qOf j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hqOf_ne j
    have hp0 : pOf d = 0 := (mul_eq_zero.mp hlc).resolve_right hprod_ne
    have hQLd : (QL.coeff d : K) = 0 := by rw [hqOf_eq d, hp0, map_zero, zero_div]
    have hQLd' : QL.coeff d = 0 := Subtype.ext hQLd
    exact hQL_ne (Polynomial.leadingCoeff_eq_zero.mp hQLd')
  refine ⟨P, hP_ne, ?_⟩
  have hP_deg : P.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    dsimp only [P]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [Polynomial.coeff_monomial, show i ≠ j by omega]
  have hQL_sum : ∑ i ∈ Finset.range (d + 1), (QL.coeff i : K) * (π a / π b) ^ i = 0 := by
    change ∑ i ∈ Finset.range (d + 1), algebraMap L K (QL.coeff i) * (π a / π b) ^ i = 0
    rw [← Polynomial.eval₂_eq_sum_range' (algebraMap L K) (Nat.lt_succ_self d)]
    exact hQL_ev
  have hmul : ∑ i ∈ Finset.range (d + 1),
      Polynomial.aeval u (P.coeff i) * (π a / π b) ^ i =
      Polynomial.aeval u D * ∑ i ∈ Finset.range (d + 1), (QL.coeff i : K) * (π a / π b) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [hP_coeff i (by omega), hqOf_eq i]
    have hD_split : D = qOf i * ∏ j ∈ (Finset.range (d + 1)).erase i, qOf j :=
      (Finset.mul_prod_erase (Finset.range (d + 1)) qOf (Finset.mem_range.mpr hi)).symm
    have hqi_ne : Polynomial.aeval u (qOf i) ≠ 0 :=
      fun h ↦ hqOf_ne i (hu_inj (by simpa using h))
    rw [hD_split, map_mul, map_mul]
    field_simp [hqi_ne]
  rw [show (Polynomial.eval₂ (Polynomial.aeval u : Polynomial ℂ →ₐ[ℂ] K).toRingHom (π a / π b) P) =
      ∑ i ∈ Finset.range (d + 1), Polynomial.aeval u (P.coeff i) * (π a / π b) ^ i from
    Polynomial.eval₂_eq_sum_range' _ (hP_deg.trans_lt (Nat.lt_succ_self d)) (π a / π b),
    hmul, hQL_sum, mul_zero]


end LogarithmicRigidity
