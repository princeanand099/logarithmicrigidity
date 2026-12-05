/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.RingTheory.Valuation.ValuationSubring
import LogarithmicRigidity.Section3AlgebraicCoreA
import LogarithmicRigidity.Section3CarnicerMain

/-!
# Section 3 Residue Valuation: Local Blow-Up Induction for Poincaré Residues

This module proves the local valuation-ring membership theorem (`residue_mem_valuationSubring`)
for Poincaré residues of a non-dicritical plane foliation germ `(A, B)` along a reduced
invariant algebraic curve `f(x, y) = 0`, unconditionally from Mathlib:

1. `isNonDicriticalGerm_of_constantCoeff_ne_zero`: any regular germ (`A(0) ≠ 0 ∨ B(0) ≠ 0`)
   is non-dicritical (its formal separatrix ideal is at most a singleton via Formal Frobenius).
2. Polynomial shifted blow-up `polyBlowXC c` and its exact compatibility with `blowXC c`,
   `mvPolyToPowerSeries`, and coordinate derivatives `pderiv 0`, `pderiv 1`.
3. `InMaxIdeal V z`: elementary maximal-ideal calculus for a valuation subring `V` of a
   `ℂ`-algebra field `K` with residue field `ℂ`.
4. `residue_mem_valuationSubring`: blow-up induction on `(m, δ, a)` using
   `local_carnicer_order_le` (`r_tot ≤ ν + 1`), `yOrder_blowXC_eq_rootMultiplicity`, and
   `discPoly_blowXC_scale`, proving `ρ ∈ V` for every centered valuation subring `V`.
-/

namespace LogarithmicRigidity

open MvPowerSeries

private lemma mvPolyToPSAlgHom_X (i : Fin 2) :
    mvPolyToPSAlgHom (MvPolynomial.X i) = (X i : MvPowerSeries (Fin 2) ℂ) := by
  ext e
  change (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X i)
  rw [MvPolynomial.coeff_X', coeff_X_eq]
  by_cases h : e = Finsupp.single i 1
  · simp [h]
  · simp [h, Ne.symm h]

private lemma prime_X0_s3 : Prime (X 0 : MvPowerSeries (Fin 2) ℂ) := by
  refine ⟨fun h0 ↦ (one_ne_zero (α := ℂ)) (by
      simpa using congr_arg (coeff (Finsupp.single (0 : Fin 2) 1)) h0),
    fun hu ↦ (one_ne_zero (α := ℂ)) (by
      have := isUnit_iff_ne_zero.mp (hu.map constantCoeff); simp at this),
    fun a b hab ↦ ?_⟩
  by_contra hnor; push Not at hnor
  exact hnor.2 (by
    simpa using X0_pow_dvd_mul_of_not_dvd (k := 1) hnor.1 (by simpa using hab))

private lemma rootMultiplicity_le_natDegree_s3 (P : Polynomial ℂ) (c : ℂ) :
    P.rootMultiplicity c ≤ P.natDegree := by
  by_cases hP : P = 0
  · subst hP; simp
  · have h := sum_rootMultiplicity_le_natDegree hP {c}
    simpa using h

/-! ## 1. Regular Germs Are Non-Dicritical -/

/-- If `constantCoeff B ≠ 0`, then `(A, B)` has at most one formal separatrix ideal
(namely `⟨y - φ(x)⟩` from Formal Frobenius), hence is non-dicritical. -/
theorem isNonDicriticalGerm_of_constantCoeff_B_ne_zero
    {A B : MvPowerSeries (Fin 2) ℂ} (hB0 : constantCoeff B ≠ 0) :
    IsNonDicriticalGerm A B := by
  obtain ⟨φ, hφ0, _, _⟩ := exists_formal_separatrix_of_unit_B A B hB0
  obtain ⟨φ, hφ0, hode⟩ := exists_formal_frobenius A B hB0
  let p₀ : MvPowerSeries (Fin 2) ℂ := X 1 - embedX0 φ
  refine (Set.finite_singleton (Ideal.span {p₀})).subset ?_
  rintro I ⟨g, hg_irr, hg0, hg_inv, rfl⟩
  rw [Set.mem_singleton_iff]
  -- Show `evalCurve g φ = 0` by induction on coefficients.
  have hev_g : evalCurve g φ = 0 := by
    rcases hg_inv with ⟨Q, hQ⟩
    have hderiv_ev : psDeriv1D (evalCurve g φ) =
        evalCurve (psDeriv 0 g) φ + evalCurve (psDeriv 1 g) φ * psDeriv1D φ := by
      -- Prove via polynomial truncation at each coefficient `n`.
      ext n
      rw [coeff_psDeriv1D, map_add, PowerSeries.coeff_mul]
      -- Truncate `g = g_lo + g_hi` with `g_hi` vanishing in total degree `< n + 2`.
      let S : Finset (ℕ × ℕ) := Finset.range (n + 2) ×ˢ Finset.range (n + 2)
      let g_lo : MvPowerSeries (Fin 2) ℂ :=
        ∑ p ∈ S, C (coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) g) *
          X 0 ^ p.1 * X 1 ^ p.2
      let g_hi : MvPowerSeries (Fin 2) ℂ := g - g_lo
      have hg_hi : ∀ e : Fin 2 →₀ ℕ, totalDeg e < n + 2 → coeff e g_hi = 0 := by
        intro e he
        have he0 : e 0 ∈ Finset.range (n + 2) :=
          Finset.mem_range.mpr (by unfold totalDeg at he; omega)
        have he1 : e 1 ∈ Finset.range (n + 2) :=
          Finset.mem_range.mpr (by unfold totalDeg at he; omega)
        have hlo : coeff e g_lo = coeff e g := by
          simp only [g_lo, map_sum]
          rw [Finset.sum_eq_single (e 0, e 1)]
          · rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
            have hfmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
              ext i; fin_cases i <;> simp
            rw [hfmt]; simp
          · intro p _ hne
            rw [mul_assoc, coeff_C_mul, coeff_X0_pow_mul_X1_pow]
            have hne' : e ≠ Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2 := by
              intro hEq; apply hne
              have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
              have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
              simp at h0 h1; exact Prod.ext h0.symm h1.symm
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_product.mpr ⟨he0, he1⟩) hnot
        simp [g_hi, hlo]
      have hhi_ev : ∀ {h : MvPowerSeries (Fin 2) ℂ} {k m : ℕ},
          (∀ e : Fin 2 →₀ ℕ, totalDeg e < k → coeff e h = 0) →
          m < k → PowerSeries.coeff m (evalCurve h φ) = 0 := by
        intro h k m hh hm
        rw [coeff_evalCurve, coeff_subst (hasSubst_curve hφ0)]
        refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
        by_cases hd : totalDeg d < k
        · rw [hh d hd, zero_smul]
        · rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hpow : ∀ r, (embedX0 φ) ^ r = embedX0 (φ ^ r) := fun r ↦ by
            induction r with
            | zero =>
              ext e; rw [pow_zero, pow_zero, coeff_embedX0, coeff_one]
              by_cases he : e = 0
              · subst he; simp
              · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' he)]
                by_cases he1 : e 1 = 0
                · simp only [he1, ↓reduceIte, PowerSeries.coeff_one]
                  have he0 : e 0 ≠ 0 := fun h0 ↦ he (by ext i; fin_cases i <;> simp [h0, he1])
                  simp [he0]
                · simp [he1]
            | succ r ih => rw [pow_succ, pow_succ, ih, ← embedX0_mul]
          rw [hpow, coeff_X0_pow_mul']
          split_ifs with hle
          · have hsub : Finsupp.single (0 : Fin 2) m - Finsupp.single 0 (d 0) =
                Finsupp.single 0 (m - d 0) := by ext i; fin_cases i <;> simp
            rw [hsub, coeff_embedX0]
            simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
              Finsupp.single_eq_same]
            have hpow_lo : ∀ r j, j < r → PowerSeries.coeff j (φ ^ r) = 0 := by
              intro r
              induction r with
              | zero => intro j hj; omega
              | succ r ih =>
                intro j hj
                rw [pow_succ, PowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun q hq ↦ ?_
                rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
                by_cases hq2 : q.2 = 0
                · rw [hq2, PowerSeries.coeff_zero_eq_constantCoeff, hφ0, mul_zero]
                · rw [ih q.1 (by omega), zero_mul]
            have hdm : d 0 ≤ m := by simpa using hle
            rw [hpow_lo (d 1) (m - d 0) (by unfold totalDeg at hd; omega), smul_zero]
          · rw [smul_zero]
      have hg_hi_d0 : ∀ e : Fin 2 →₀ ℕ, totalDeg e < n + 1 → coeff e (psDeriv 0 g_hi) = 0 := by
        intro e he; rw [coeff_psDeriv, hg_hi _ (by unfold totalDeg at he ⊢; simp; omega), mul_zero]
      have hg_hi_d1 : ∀ e : Fin 2 →₀ ℕ, totalDeg e < n + 1 → coeff e (psDeriv 1 g_hi) = 0 := by
        intro e he; rw [coeff_psDeriv, hg_hi _ (by unfold totalDeg at he ⊢; simp; omega), mul_zero]
      have hsplit : g = g_lo + g_hi := (add_sub_cancel g_lo g).symm
      have hL : PowerSeries.coeff (n + 1) (evalCurve g φ) =
          PowerSeries.coeff (n + 1) (evalCurve g_lo φ) := by
        rw [hsplit, evalCurve_add _ _ hφ0, map_add, hhi_ev hg_hi (by omega), add_zero]
      have hR0 : PowerSeries.coeff n (evalCurve (psDeriv 0 g) φ) =
          PowerSeries.coeff n (evalCurve (psDeriv 0 g_lo) φ) := by
        rw [hsplit, psDeriv_add, evalCurve_add _ _ hφ0, map_add,
          hhi_ev hg_hi_d0 (by omega), add_zero]
      have hR1 : ∀ j ≤ n, PowerSeries.coeff j (evalCurve (psDeriv 1 g) φ) =
          PowerSeries.coeff j (evalCurve (psDeriv 1 g_lo) φ) := by
        intro j hj
        rw [hsplit, psDeriv_add, evalCurve_add _ _ hφ0, map_add,
          hhi_ev hg_hi_d1 (by omega), add_zero]
      have hlo_chain : psDeriv1D (evalCurve g_lo φ) =
          evalCurve (psDeriv 0 g_lo) φ + evalCurve (psDeriv 1 g_lo) φ * psDeriv1D φ := by
        have hchain_add : ∀ h₁ h₂ : MvPowerSeries (Fin 2) ℂ,
            psDeriv1D (evalCurve h₁ φ) =
              evalCurve (psDeriv 0 h₁) φ + evalCurve (psDeriv 1 h₁) φ * psDeriv1D φ →
            psDeriv1D (evalCurve h₂ φ) =
              evalCurve (psDeriv 0 h₂) φ + evalCurve (psDeriv 1 h₂) φ * psDeriv1D φ →
            psDeriv1D (evalCurve (h₁ + h₂) φ) =
              evalCurve (psDeriv 0 (h₁ + h₂)) φ +
                evalCurve (psDeriv 1 (h₁ + h₂)) φ * psDeriv1D φ := by
          intro h₁ h₂ ih1 ih2
          rw [evalCurve_add _ _ hφ0, psDeriv1D_add, ih1, ih2, psDeriv_add, psDeriv_add,
            evalCurve_add _ _ hφ0, evalCurve_add _ _ hφ0]; ring
        have hchain_mul : ∀ h₁ h₂ : MvPowerSeries (Fin 2) ℂ,
            psDeriv1D (evalCurve h₁ φ) =
              evalCurve (psDeriv 0 h₁) φ + evalCurve (psDeriv 1 h₁) φ * psDeriv1D φ →
            psDeriv1D (evalCurve h₂ φ) =
              evalCurve (psDeriv 0 h₂) φ + evalCurve (psDeriv 1 h₂) φ * psDeriv1D φ →
            psDeriv1D (evalCurve (h₁ * h₂) φ) =
              evalCurve (psDeriv 0 (h₁ * h₂)) φ +
                evalCurve (psDeriv 1 (h₁ * h₂)) φ * psDeriv1D φ := by
          intro h₁ h₂ ih1 ih2
          rw [evalCurve_mul _ _ hφ0, psDeriv1D_mul, ih1, ih2, psDeriv_mul, psDeriv_mul,
            evalCurve_add _ _ hφ0, evalCurve_add _ _ hφ0,
            evalCurve_mul _ _ hφ0, evalCurve_mul _ _ hφ0,
            evalCurve_mul _ _ hφ0, evalCurve_mul _ _ hφ0]; ring
        have hchain_C : ∀ c : ℂ, psDeriv1D (evalCurve (C c) φ) =
            evalCurve (psDeriv 0 (C c)) φ + evalCurve (psDeriv 1 (C c)) φ * psDeriv1D φ := by
          intro c
          have h0 : evalCurve (0 : MvPowerSeries (Fin 2) ℂ) φ = 0 := by
            rw [show (0 : MvPowerSeries (Fin 2) ℂ) = C 0 from (map_zero C).symm,
              evalCurve_C 0 hφ0, map_zero]
          rw [evalCurve_C c hφ0, psDeriv1D_C, psDeriv_C, psDeriv_C, h0, zero_mul, add_zero]
        have hchain_X0 : psDeriv1D (evalCurve (X 0) φ) =
            evalCurve (psDeriv 0 (X 0)) φ + evalCurve (psDeriv 1 (X 0)) φ * psDeriv1D φ := by
          have hd0 : psDeriv 0 (X 0 : MvPowerSeries (Fin 2) ℂ) = 1 := by
            ext e; rw [coeff_psDeriv, coeff_X_eq, coeff_one]; by_cases h : e = 0 <;> simp [h]
          have h0 : evalCurve (0 : MvPowerSeries (Fin 2) ℂ) φ = 0 := by
            rw [show (0 : MvPowerSeries (Fin 2) ℂ) = C 0 from (map_zero C).symm,
              evalCurve_C 0 hφ0, map_zero]
          have h1 : evalCurve (1 : MvPowerSeries (Fin 2) ℂ) φ = 1 := by
            rw [show (1 : MvPowerSeries (Fin 2) ℂ) = C 1 from (map_one C).symm,
              evalCurve_C 1 hφ0, map_one]
          rw [evalCurve_X0 hφ0, psDeriv1D_X, hd0, psDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            h1, h0, zero_mul, add_zero]
        have hchain_X1 : psDeriv1D (evalCurve (X 1) φ) =
            evalCurve (psDeriv 0 (X 1)) φ + evalCurve (psDeriv 1 (X 1)) φ * psDeriv1D φ := by
          have hd1 : psDeriv 1 (X 1 : MvPowerSeries (Fin 2) ℂ) = 1 := by
            ext e; rw [coeff_psDeriv, coeff_X_eq, coeff_one]; by_cases h : e = 0 <;> simp [h]
          have h0 : evalCurve (0 : MvPowerSeries (Fin 2) ℂ) φ = 0 := by
            rw [show (0 : MvPowerSeries (Fin 2) ℂ) = C 0 from (map_zero C).symm,
              evalCurve_C 0 hφ0, map_zero]
          have h1 : evalCurve (1 : MvPowerSeries (Fin 2) ℂ) φ = 1 := by
            rw [show (1 : MvPowerSeries (Fin 2) ℂ) = C 1 from (map_one C).symm,
              evalCurve_C 1 hφ0, map_one]
          rw [evalCurve_X1 φ hφ0, psDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hd1,
            h1, h0, zero_add, one_mul]
        have hchain_pow : ∀ (h : MvPowerSeries (Fin 2) ℂ) (k : ℕ),
            psDeriv1D (evalCurve h φ) =
              evalCurve (psDeriv 0 h) φ + evalCurve (psDeriv 1 h) φ * psDeriv1D φ →
            psDeriv1D (evalCurve (h ^ k) φ) =
              evalCurve (psDeriv 0 (h ^ k)) φ + evalCurve (psDeriv 1 (h ^ k)) φ * psDeriv1D φ := by
          intro h k ih
          induction k with
          | zero => rw [pow_zero, ← map_one C]; exact hchain_C 1
          | succ k ihk => rw [pow_succ]; exact hchain_mul _ _ ihk ih
        dsimp only [g_lo]
        induction S using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]; rw [← map_zero C]; exact hchain_C 0
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          refine hchain_add _ _ ?_ ih
          exact hchain_mul _ _ (hchain_mul _ _ (hchain_C _) (hchain_pow _ _ hchain_X0))
            (hchain_pow _ _ hchain_X1)
      have hlo_n := congr_arg (PowerSeries.coeff n) hlo_chain
      rw [coeff_psDeriv1D, map_add, PowerSeries.coeff_mul] at hlo_n
      rw [hL, hR0, hlo_n]
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hR1 p.1 (by omega)]
    -- Multiply `hderiv_ev` by `evalCurve B φ` and use `hQ` and `hode`.
    have hB_ode : evalCurve B φ * psDeriv1D (evalCurve g φ) =
        -(evalCurve Q φ) * evalCurve g φ := by
      have hQ_ev := congr_arg (fun h ↦ evalCurve h φ) hQ
      rw [evalCurve_sub _ _ hφ0, evalCurve_mul _ _ hφ0, evalCurve_mul _ _ hφ0,
        evalCurve_mul _ _ hφ0] at hQ_ev
      calc evalCurve B φ * psDeriv1D (evalCurve g φ)
          = evalCurve B φ * evalCurve (psDeriv 0 g) φ +
              evalCurve (psDeriv 1 g) φ * (evalCurve B φ * psDeriv1D φ) := by
              rw [hderiv_ev]; ring
        _ = evalCurve B φ * evalCurve (psDeriv 0 g) φ +
              evalCurve (psDeriv 1 g) φ * (-(evalCurve A φ)) := by
              have h1 : evalCurve B φ * psDeriv1D φ = -(evalCurve A φ) := by
                linear_combination hode
              rw [h1]
        _ = -(evalCurve A φ * evalCurve (psDeriv 1 g) φ -
              evalCurve B φ * evalCurve (psDeriv 0 g) φ) := by ring
        _ = -(evalCurve Q φ) * evalCurve g φ := by rw [hQ_ev]; ring
    have hB_cc : PowerSeries.coeff 0 (evalCurve B φ) = constantCoeff B := by
      rw [coeff_evalCurve, coeff_subst (hasSubst_curve hφ0)]
      rw [finsum_eq_single _ (0 : Fin 2 →₀ ℕ)]
      · simp [coeff_zero_eq_constantCoeff]
      · intro d hd
        have hpos : 0 < d 0 ∨ 0 < d 1 := by
          by_contra h0; push Not at h0
          exact hd (by ext i; fin_cases i <;> simp <;> omega)
        have hcc : coeff 0 (d.prod fun s m ↦ (![X 0, embedX0 φ] s) ^ m) = 0 := by
          rw [coeff_zero_eq_constantCoeff, Finsupp.prod, map_prod]
          rcases hpos with h0 | h1
          · exact Finset.prod_eq_zero (i := (0 : Fin 2))
              (Finsupp.mem_support_iff.mpr (by omega))
              (by simp [map_pow, zero_pow (by omega : d 0 ≠ 0)])
          · exact Finset.prod_eq_zero (i := (1 : Fin 2))
              (Finsupp.mem_support_iff.mpr (by omega))
              (by simp [map_pow, constantCoeff_embedX0, hφ0, zero_pow (by omega : d 1 ≠ 0)])
        rw [Finsupp.single_zero, hcc, smul_zero]
    have hg_cc : PowerSeries.coeff 0 (evalCurve g φ) = 0 := by
      rw [coeff_evalCurve, coeff_subst (hasSubst_curve hφ0)]
      rw [finsum_eq_single _ (0 : Fin 2 →₀ ℕ)]
      · simp [coeff_zero_eq_constantCoeff, hg0]
      · intro d hd
        have hpos : 0 < d 0 ∨ 0 < d 1 := by
          by_contra h0; push Not at h0
          exact hd (by ext i; fin_cases i <;> simp <;> omega)
        have hcc : coeff 0 (d.prod fun s m ↦ (![X 0, embedX0 φ] s) ^ m) = 0 := by
          rw [coeff_zero_eq_constantCoeff, Finsupp.prod, map_prod]
          rcases hpos with h0 | h1
          · exact Finset.prod_eq_zero (i := (0 : Fin 2))
              (Finsupp.mem_support_iff.mpr (by omega))
              (by simp [map_pow, zero_pow (by omega : d 0 ≠ 0)])
          · exact Finset.prod_eq_zero (i := (1 : Fin 2))
              (Finsupp.mem_support_iff.mpr (by omega))
              (by simp [map_pow, constantCoeff_embedX0, hφ0, zero_pow (by omega : d 1 ≠ 0)])
        rw [Finsupp.single_zero, hcc, smul_zero]
    -- Strong induction: `coeff k (evalCurve g φ) = 0` for all `k`.
    have hall : ∀ k, PowerSeries.coeff k (evalCurve g φ) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases k with _ | k
        · exact hg_cc
        · have hk := congr_arg (PowerSeries.coeff k) hB_ode
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hk
          have hR0 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              PowerSeries.coeff p.1 (-(evalCurve Q φ)) *
                PowerSeries.coeff p.2 (evalCurve g φ) = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            rw [ih p.2 (by omega), mul_zero]
          rw [hR0] at hk
          rw [← Finset.add_sum_erase _ _
            (Finset.HasAntidiagonal.mem_antidiagonal (a := (0, k)).mpr (zero_add k))] at hk
          have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
              PowerSeries.coeff p.1 (evalCurve B φ) *
                PowerSeries.coeff p.2 (psDeriv1D (evalCurve g φ)) = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hne := (Finset.mem_erase.mp hp).1
            have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
            have hp2 : p.2 < k := by
              by_contra hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [coeff_psDeriv1D, ih (p.2 + 1) (by omega), mul_zero, mul_zero]
          rw [hrest, add_zero, hB_cc, coeff_psDeriv1D] at hk
          have hne_c : constantCoeff B * ((k + 1 : ℕ) : ℂ) ≠ 0 :=
            mul_ne_zero hB0 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
          exact (mul_eq_zero.mp (by linear_combination hk :
            (constantCoeff B * ((k + 1 : ℕ) : ℂ)) *
              PowerSeries.coeff (k + 1) (evalCurve g φ) = 0)).resolve_left hne_c
    ext k; rw [hall k, map_zero]
  have hdvd : p₀ ∣ g := dvd_X1_sub_embedX0_of_evalCurve_eq_zero hφ0 hev_g
  rcases hdvd with ⟨u, hu⟩
  have hp0_not_unit : ¬ IsUnit p₀ := by
    intro hu0
    have hcc : constantCoeff p₀ = 0 := by
      simp [p₀, map_sub, constantCoeff_X, constantCoeff_embedX0, hφ0]
    exact (isUnit_iff_ne_zero.mp (hu0.map constantCoeff)) hcc
  have hu_unit : IsUnit u := (hg_irr.isUnit_or_isUnit hu).resolve_left hp0_not_unit
  rw [hu]
  exact Ideal.span_singleton_mul_right_unit hu_unit p₀

/-- Any regular germ (`constantCoeff A ≠ 0 ∨ constantCoeff B ≠ 0`) is non-dicritical. -/
theorem isNonDicriticalGerm_of_constantCoeff_ne_zero
    {A B : MvPowerSeries (Fin 2) ℂ}
    (hreg : constantCoeff A ≠ 0 ∨ constantCoeff B ≠ 0) :
    IsNonDicriticalGerm A B := by
  rcases hreg with hA | hB
  · have hsw : IsNonDicriticalGerm (swapXY B) (swapXY A) :=
      isNonDicriticalGerm_of_constantCoeff_B_ne_zero (by rwa [constantCoeff_swapXY])
    have h2 := isNonDicriticalGerm_swapXY hsw
    rwa [swapXY_swapXY, swapXY_swapXY] at h2
  · exact isNonDicriticalGerm_of_constantCoeff_B_ne_zero hB

/-! ## 2. Polynomial Shifted Blow-Up `polyBlowXC` and Compatibility -/

/-- Polynomial shifted blow-up `(x, y) ↦ (x, x(c + y))` on `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def polyBlowXC (c : ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 0 * (MvPolynomial.C c + MvPolynomial.X 1)]

lemma polyBlowXC_X0 (c : ℂ) : polyBlowXC c (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [polyBlowXC]

lemma polyBlowXC_X1 (c : ℂ) :
    polyBlowXC c (MvPolynomial.X 1) =
      MvPolynomial.X 0 * (MvPolynomial.C c + MvPolynomial.X 1) := by
  simp [polyBlowXC]

lemma mvPolyToPowerSeries_polyBlowXC (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPowerSeries (polyBlowXC c P) = subst (blowXC c) (mvPolyToPowerSeries P) := by
  rw [subst_mvPolyToPowerSeries (blowXC c) (fun j ↦ by
    fin_cases j
    · exact constantCoeff_X 0
    · simp [blowXC, map_mul, constantCoeff_X]) P]
  change mvPolyToPSAlgHom (polyBlowXC c P) = MvPolynomial.aeval (blowXC c) P
  have hcomp : mvPolyToPSAlgHom.comp (polyBlowXC c) = MvPolynomial.aeval (blowXC c) := by
    apply MvPolynomial.algHom_ext
    intro j; fin_cases j
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Fin.zero_eta, Fin.isValue,
        polyBlowXC_X0, mvPolyToPSAlgHom_X]; rfl
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Fin.mk_one, Fin.isValue,
        polyBlowXC_X1, map_mul, map_add, mvPolyToPSAlgHom_X]
      have hC : mvPolyToPSAlgHom (MvPolynomial.C c) = C c := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
      rw [hC]; rfl
  exact AlgHom.congr_fun hcomp P

lemma pderiv1_polyBlowXC (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 1 (polyBlowXC c P) =
      MvPolynomial.X 0 * polyBlowXC c (MvPolynomial.pderiv 1 P) := by
  have hps : mvPolyToPowerSeries (MvPolynomial.pderiv 1 (polyBlowXC c P)) =
      mvPolyToPowerSeries (MvPolynomial.X 0 * polyBlowXC c (MvPolynomial.pderiv 1 P)) := by
    rw [← psDeriv_mvPolyToPowerSeries, mvPolyToPowerSeries_polyBlowXC, psDeriv1_subst_blowXC,
      psDeriv_mvPolyToPowerSeries, ← mvPolyToPowerSeries_polyBlowXC]
    change X 0 * mvPolyToPSAlgHom _ = mvPolyToPSAlgHom (MvPolynomial.X 0 * _)
    rw [map_mul, mvPolyToPSAlgHom_X]
  ext e
  exact congr_arg (coeff e) hps

lemma pderiv0_polyBlowXC (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.pderiv 0 (polyBlowXC c P) =
      polyBlowXC c (MvPolynomial.pderiv 0 P) +
        (MvPolynomial.C c + MvPolynomial.X 1) * polyBlowXC c (MvPolynomial.pderiv 1 P) := by
  have hps : mvPolyToPowerSeries (MvPolynomial.pderiv 0 (polyBlowXC c P)) =
      mvPolyToPowerSeries (polyBlowXC c (MvPolynomial.pderiv 0 P) +
        (MvPolynomial.C c + MvPolynomial.X 1) * polyBlowXC c (MvPolynomial.pderiv 1 P)) := by
    rw [← psDeriv_mvPolyToPowerSeries, mvPolyToPowerSeries_polyBlowXC, psDeriv0_subst_blowXC,
      psDeriv_mvPolyToPowerSeries, psDeriv_mvPolyToPowerSeries,
      ← mvPolyToPowerSeries_polyBlowXC, ← mvPolyToPowerSeries_polyBlowXC]
    change mvPolyToPSAlgHom (polyBlowXC c (MvPolynomial.pderiv 0 P)) +
      (C c + X 1) * mvPolyToPSAlgHom (polyBlowXC c (MvPolynomial.pderiv 1 P)) =
      mvPolyToPSAlgHom (polyBlowXC c (MvPolynomial.pderiv 0 P) +
        (MvPolynomial.C c + MvPolynomial.X 1) * polyBlowXC c (MvPolynomial.pderiv 1 P))
    rw [map_add, map_mul, map_add, mvPolyToPSAlgHom_X]
    have hC : mvPolyToPSAlgHom (MvPolynomial.C c) = C c := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
    rw [hC]
  ext e
  exact congr_arg (coeff e) hps

/-- Exact polynomial factorization `polyBlowXC c P = X 0 ^ ν * P₁` when `P` vanishes in
total degree `< ν`. -/
lemma polyBlowXC_factor (c : ℂ) {P : MvPolynomial (Fin 2) ℂ} {ν : ℕ}
    (hP : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → P.coeff e = 0) :
    ∃ P₁ : MvPolynomial (Fin 2) ℂ, polyBlowXC c P = MvPolynomial.X 0 ^ ν * P₁ := by
  have hmon : ∀ e ∈ P.support,
      MvPolynomial.X (0 : Fin 2) ^ ν ∣
        polyBlowXC c (MvPolynomial.monomial e (P.coeff e)) := by
    intro e he
    have hge : ν ≤ e 0 + e 1 := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp he) (hP e (by unfold totalDeg; omega))
    rw [polyBlowXC, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    refine ⟨MvPolynomial.C (P.coeff e) * MvPolynomial.X 0 ^ (e 0 + e 1 - ν) *
      (MvPolynomial.C c + MvPolynomial.X 1) ^ e 1, ?_⟩
    rw [MvPolynomial.algebraMap_eq]
    have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ ν *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ (e 0 + e 1 - ν) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ e 0 *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ e 1 := by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le hge]
    calc (MvPolynomial.C (P.coeff e) : MvPolynomial (Fin 2) ℂ) *
          (MvPolynomial.X 0 ^ e 0 * (MvPolynomial.X 0 ^ e 1 *
            (MvPolynomial.C c + MvPolynomial.X 1) ^ e 1))
        = MvPolynomial.C (P.coeff e) * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 0 ^ e 1) *
            (MvPolynomial.C c + MvPolynomial.X 1) ^ e 1 := by ring
      _ = MvPolynomial.C (P.coeff e) *
            (MvPolynomial.X 0 ^ ν * MvPolynomial.X 0 ^ (e 0 + e 1 - ν)) *
            (MvPolynomial.C c + MvPolynomial.X 1) ^ e 1 := by rw [← hpow]
      _ = MvPolynomial.X 0 ^ ν *
            (MvPolynomial.C (P.coeff e) * MvPolynomial.X 0 ^ (e 0 + e 1 - ν) *
              (MvPolynomial.C c + MvPolynomial.X 1) ^ e 1) := by ring
  rw [P.as_sum, map_sum]
  exact Finset.dvd_sum hmon

lemma mvPolyToPowerSeries_swapMv2 (P : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPowerSeries (swapMv2 P) = swapXY (mvPolyToPowerSeries P) := by
  ext e
  rw [coeff_swapXY]
  change (swapMv2 P).coeff e = P.coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0))
  dsimp only [swapMv2]
  rw [MvPolynomial.renameEquiv_apply]
  have hmap : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)
      (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0)) = e := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    ext i; fin_cases i <;> simp
  conv_lhs => rw [← hmap]
  exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective P _

/-! ## 3. Valuation Subring Maximal-Ideal Calculus -/

/-- Element `z : K` lies in the maximal ideal of the valuation subring `V`:
`z ∈ V` and if `z ≠ 0` then `z⁻¹ ∉ V`. -/
def InMaxIdeal {K : Type*} [Field K] (V : ValuationSubring K) (z : K) : Prop :=
  z ∈ V ∧ (z ≠ 0 → z⁻¹ ∉ V)

lemma inMaxIdeal_zero {K : Type*} [Field K] (V : ValuationSubring K) :
    InMaxIdeal V 0 :=
  ⟨V.toSubring.zero_mem, fun h ↦ absurd rfl h⟩

lemma inMaxIdeal_neg {K : Type*} [Field K] {V : ValuationSubring K} {z : K}
    (hz : InMaxIdeal V z) : InMaxIdeal V (-z) :=
  ⟨V.toSubring.neg_mem hz.1, fun h hinv ↦
    hz.2 (neg_ne_zero.mp h) (by simpa [inv_neg] using V.toSubring.neg_mem hinv)⟩

lemma inMaxIdeal_mul_left {K : Type*} [Field K] {V : ValuationSubring K} {a b : K}
    (ha : a ∈ V) (hb : InMaxIdeal V b) : InMaxIdeal V (a * b) :=
  ⟨V.toSubring.mul_mem ha hb.1, fun h hinv ↦ by
    have hb0 : b ≠ 0 := right_ne_zero_of_mul h
    have hbinv : b⁻¹ = a * (a * b)⁻¹ := by
      have ha0 : a ≠ 0 := left_ne_zero_of_mul h
      field_simp [ha0, hb0]
    exact hb.2 hb0 (hbinv ▸ V.toSubring.mul_mem ha hinv)⟩

lemma inMaxIdeal_mul_right {K : Type*} [Field K] {V : ValuationSubring K} {a b : K}
    (ha : InMaxIdeal V a) (hb : b ∈ V) : InMaxIdeal V (a * b) := by
  rw [mul_comm]; exact inMaxIdeal_mul_left hb ha

lemma inMaxIdeal_add {K : Type*} [Field K] {V : ValuationSubring K} {a b : K}
    (ha : InMaxIdeal V a) (hb : InMaxIdeal V b) : InMaxIdeal V (a + b) := by
  refine ⟨V.toSubring.add_mem ha.1 hb.1, fun hab hinv ↦ ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add] at hab hinv; exact hb.2 hab hinv
  by_cases hb0 : b = 0
  · subst hb0; rw [add_zero] at hab hinv; exact ha.2 hab hinv
  rcases V.mem_or_inv_mem (a / b) with h | h
  · have h1 : b⁻¹ = (a / b + 1) * (a + b)⁻¹ := by field_simp [hb0, hab]
    exact hb.2 hb0 (h1 ▸ V.toSubring.mul_mem (V.toSubring.add_mem h V.toSubring.one_mem) hinv)
  · rw [inv_div] at h
    have h1 : a⁻¹ = (1 + b / a) * (a + b)⁻¹ := by field_simp [ha0, hab]
    exact ha.2 ha0 (h1 ▸ V.toSubring.mul_mem (V.toSubring.add_mem V.toSubring.one_mem h) hinv)

lemma inMaxIdeal_sub {K : Type*} [Field K] {V : ValuationSubring K} {a b : K}
    (ha : InMaxIdeal V a) (hb : InMaxIdeal V b) : InMaxIdeal V (a - b) := by
  rw [sub_eq_add_neg]; exact inMaxIdeal_add ha (inMaxIdeal_neg hb)

lemma inMaxIdeal_pow {K : Type*} [Field K] {V : ValuationSubring K} {a : K}
    (ha : InMaxIdeal V a) {n : ℕ} (hn : 1 ≤ n) : InMaxIdeal V (a ^ n) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  rw [pow_succ']
  exact inMaxIdeal_mul_right ha (V.toSubring.pow_mem ha.1 k)

lemma inMaxIdeal_sum {K : Type*} [Field K] {V : ValuationSubring K} {ι : Type*}
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, InMaxIdeal V (f i)) :
    InMaxIdeal V (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inMaxIdeal_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inMaxIdeal_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma not_inMaxIdeal_algebraMap {K : Type*} [Field K] [Algebra ℂ K]
    {V : ValuationSubring K} (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {c : ℂ} (hc : c ≠ 0) : ¬ InMaxIdeal V (algebraMap ℂ K c) := by
  intro h
  have hne : algebraMap ℂ K c ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr hc
  have hinv : (algebraMap ℂ K c)⁻¹ = algebraMap ℂ K c⁻¹ := (map_inv₀ (algebraMap ℂ K) c).symm
  exact h.2 hne (hinv ▸ hC c⁻¹)

lemma inv_mem_of_not_inMaxIdeal {K : Type*} [Field K] {V : ValuationSubring K} {z : K}
    (hz : z ∈ V) (hnot : ¬ InMaxIdeal V z) : z ≠ 0 ∧ z⁻¹ ∈ V := by
  by_contra h
  apply hnot
  refine ⟨hz, fun hz0 hinv ↦ h ⟨hz0, hinv⟩⟩

lemma inMaxIdeal_inv_of_not_mem {K : Type*} [Field K] {V : ValuationSubring K} {z : K}
    (hz : z ∉ V) : InMaxIdeal V z⁻¹ := by
  have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ V.toSubring.zero_mem)
  refine ⟨(V.mem_or_inv_mem z).resolve_left hz, fun _ hinv ↦ ?_⟩
  rw [inv_inv] at hinv
  exact hz hinv

lemma aeval_mem_and_sub_coeff_zero_inMaxIdeal {K : Type*} [Field K] [Algebra ℂ K]
    {V : ValuationSubring K} (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {x y : K} (hx : InMaxIdeal V x) (hy : InMaxIdeal V y) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![x, y] P ∈ V ∧
      InMaxIdeal V (MvPolynomial.aeval ![x, y] P - algebraMap ℂ K (P.coeff 0)) := by
  have hsub : InMaxIdeal V (MvPolynomial.aeval ![x, y] P - algebraMap ℂ K (P.coeff 0)) := by
    have hexp : MvPolynomial.aeval ![x, y] P - algebraMap ℂ K (P.coeff 0) =
        ∑ e ∈ P.support.erase 0,
          algebraMap ℂ K (P.coeff e) * (x ^ e 0 * y ^ e 1) := by
      have hP_eval : MvPolynomial.aeval ![x, y] P =
          ∑ e ∈ P.support, algebraMap ℂ K (P.coeff e) * (x ^ e 0 * y ^ e 1) := by
        conv_lhs => rw [P.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp
      rw [hP_eval]
      by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ P.support
      · rw [← Finset.add_sum_erase _ _ h0]
        simp
      · have hc0 : P.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
        rw [Finset.erase_eq_of_notMem h0, hc0, map_zero, sub_zero]
    rw [hexp]
    refine inMaxIdeal_sum _ _ fun e he ↦ ?_
    have hne : e ≠ 0 := (Finset.mem_erase.mp he).1
    have hpos : 1 ≤ e 0 ∨ 1 ≤ e 1 := by
      by_contra h0; push Not at h0
      exact hne (by ext i; fin_cases i <;> simp <;> omega)
    refine inMaxIdeal_mul_left (hC _) ?_
    rcases hpos with h0 | h1
    · exact inMaxIdeal_mul_right (inMaxIdeal_pow hx h0) (V.toSubring.pow_mem hy.1 _)
    · exact inMaxIdeal_mul_left (V.toSubring.pow_mem hx.1 _) (inMaxIdeal_pow hy h1)
  refine ⟨?_, hsub⟩
  have hadd : MvPolynomial.aeval ![x, y] P =
      (MvPolynomial.aeval ![x, y] P - algebraMap ℂ K (P.coeff 0)) +
        algebraMap ℂ K (P.coeff 0) := by ring
  rw [hadd]
  exact V.toSubring.add_mem hsub.1 (hC _)

lemma aeval_inv_mem_of_coeff_zero_ne_zero {K : Type*} [Field K] [Algebra ℂ K]
    {V : ValuationSubring K} (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {x y : K} (hx : InMaxIdeal V x) (hy : InMaxIdeal V y)
    {P : MvPolynomial (Fin 2) ℂ} (h0 : P.coeff 0 ≠ 0) :
    MvPolynomial.aeval ![x, y] P ≠ 0 ∧ (MvPolynomial.aeval ![x, y] P)⁻¹ ∈ V := by
  have ⟨hmem, hsub⟩ := aeval_mem_and_sub_coeff_zero_inMaxIdeal hC hx hy P
  refine inv_mem_of_not_inMaxIdeal hmem fun hmax ↦ ?_
  have hc : algebraMap ℂ K (P.coeff 0) =
      MvPolynomial.aeval ![x, y] P -
        (MvPolynomial.aeval ![x, y] P - algebraMap ℂ K (P.coeff 0)) := by ring
  exact not_inMaxIdeal_algebraMap hC h0 (hc ▸ inMaxIdeal_sub hmax hsub)

private lemma psDeriv_X_self (j : Fin 2) : psDeriv j (X j) = 1 := by simp [psDeriv_X]

private lemma coeff_sliceX0 (f : MvPowerSeries (Fin 2) ℂ) (j : ℕ) :
    PowerSeries.coeff j (sliceX f 0) = coeff (Finsupp.single 1 j) f := by
  rw [coeff_sliceX, Finsupp.single_zero, zero_add]

private lemma isYRegular_coeff_ne {g : MvPowerSeries (Fin 2) ℂ} {m : ℕ}
    (hreg : IsYRegular g m) : coeff (Finsupp.single 1 m) g ≠ 0 := by
  rw [← coeff_sliceX0]; exact hreg.2

private lemma isYRegular_coeff_zero {g : MvPowerSeries (Fin 2) ℂ} {m : ℕ}
    (hreg : IsYRegular g m) {j : ℕ} (hj : j < m) : coeff (Finsupp.single 1 j) g = 0 := by
  rw [← coeff_sliceX0]; exact hreg.1 j hj

private lemma subst_blowXC_polyToMvPS (c : ℂ) (P : Polynomial (PowerSeries ℂ)) :
    subst (blowXC c) (polyToMvPS P) =
      polyToMvPS (P.comp (Polynomial.C (PowerSeries.C c * PowerSeries.X) +
        Polynomial.C PowerSeries.X * Polynomial.X)) := by
  induction P using Polynomial.induction_on with
  | C φ =>
    rw [polyToMvPS_C, subst_blowXC_embedX0, Polynomial.C_comp, polyToMvPS_C]
  | add p q ihp ihq =>
    rw [map_add, subst_blowXC_add, ihp, ihq, Polynomial.add_comp, map_add]
  | monomial n φ ih =>
    rw [show Polynomial.C φ * Polynomial.X ^ (n + 1) =
        (Polynomial.C φ * Polynomial.X ^ n) * Polynomial.X by ring]
    rw [map_mul, subst_blowXC_mul, ih]
    have hcomp_mul : ((Polynomial.C φ * Polynomial.X ^ n) * Polynomial.X).comp
        (Polynomial.C (PowerSeries.C c * PowerSeries.X) + Polynomial.C PowerSeries.X * Polynomial.X) =
        (Polynomial.C φ * Polynomial.X ^ n).comp
          (Polynomial.C (PowerSeries.C c * PowerSeries.X) + Polynomial.C PowerSeries.X * Polynomial.X) *
        (Polynomial.C (PowerSeries.C c * PowerSeries.X) + Polynomial.C PowerSeries.X * Polynomial.X) := by
      rw [Polynomial.mul_comp, Polynomial.X_comp]
    rw [hcomp_mul, map_mul polyToMvPS]
    congr 1
    have hX : polyToMvPS (Polynomial.X : Polynomial (PowerSeries ℂ)) = X 1 := by
      simpa using polyToMvPS_X_pow 1
    rw [hX, subst_blowXC_X1, map_add polyToMvPS, map_mul polyToMvPS, polyToMvPS_C, polyToMvPS_C, hX,
      embedX0_mul, embedX0_C, embedX0_X]
    ring

private lemma X1_dvd_mvPoly_of_X1_dvd_ps {f : MvPolynomial (Fin 2) ℂ}
    (hd : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∣ f := by
  rcases hd with ⟨q, hq⟩
  have hzero : ∀ e : Fin 2 →₀ ℕ, e 1 = 0 → f.coeff e = 0 := by
    intro e he1
    have h1 := congr_arg (coeff e) hq
    change f.coeff e = coeff e (X 1 * q) at h1
    rw [h1, mul_comm, coeff_mul_X_eq]
    have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ e) := fun h ↦ by
      have := h 1; simp [he1] at this
    simp [hnot]
  let g : MvPolynomial (Fin 2) ℂ :=
    ∑ e ∈ f.support, MvPolynomial.monomial (e - Finsupp.single 1 1) (f.coeff e)
  refine ⟨g, ?_⟩
  ext e
  rw [MvPolynomial.coeff_X_mul']
  split_ifs with hle
  · dsimp only [g]
    rw [MvPolynomial.coeff_sum]
    have hge1 : 1 ≤ e 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hle)
    by_cases hmem : e ∈ f.support
    · rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro b hb hne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hne
        have hb1 : 1 ≤ b 1 := by
          by_contra h0
          exact MvPolynomial.mem_support_iff.mp hb (hzero b (by omega))
        ext i; fin_cases i
        · have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            tsub_zero] at this
          simpa using this
        · have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 1) heq
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
          change b 1 = e 1; omega
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have hb1 : 1 ≤ b 1 := by
        by_contra h0
        exact MvPolynomial.mem_support_iff.mp hb (hzero b (by omega))
      have hbe : b = e := by
        ext i; fin_cases i
        · have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            tsub_zero] at this
          simpa using this
        · have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 1) heq
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
          change b 1 = e 1; omega
      exact hmem (hbe ▸ hb)
  · apply hzero e
    by_contra hne
    exact hle (Finsupp.mem_support_iff.mpr hne)

private lemma yOrder_X1_mul {g : MvPowerSeries (Fin 2) ℂ}
    (hg : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ g)) :
    yOrder (X 1 * g) = yOrder g + 1 := by
  have hX1g : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ X 1 * g) := by
    intro hd
    apply hg; rw [X0_dvd_iff]; intro j
    have h0 : coeff (Finsupp.single 1 (j + 1)) (X 1 * g) = 0 := (X0_dvd_iff (X 1 * g)).mp hd (j + 1)
    rw [mul_comm, coeff_mul_X_eq] at h0
    have hle : Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 1 (j + 1) := by
      intro i; fin_cases i <;> simp
    have hsub : Finsupp.single (1 : Fin 2) (j + 1) - Finsupp.single 1 1 = Finsupp.single 1 j := by
      ext i; fin_cases i <;> simp
    rwa [if_pos hle, hsub] at h0
  have hreg_g := isYRegular_yOrder hg
  have hreg_x1g := isYRegular_yOrder hX1g
  have hcoeff : ∀ n, coeff (Finsupp.single 1 (n + 1)) (X 1 * g) = coeff (Finsupp.single 1 n) g := by
    intro n
    rw [mul_comm, coeff_mul_X_eq]
    have hle : Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 1 (n + 1) := by
      intro i; fin_cases i <;> simp
    have hsub : Finsupp.single (1 : Fin 2) (n + 1) - Finsupp.single 1 1 = Finsupp.single 1 n := by
      ext i; fin_cases i <;> simp
    rw [if_pos hle, hsub]
  have h0 : coeff (Finsupp.single 1 0) (X 1 * g) = 0 := by
    rw [mul_comm, coeff_mul_X_eq]
    have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 1 0) := by
      intro h; have := h 1; simp at this
    simp [hnot]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hyn : yOrder (X 1 * g) with _ | k
    · exact isYRegular_coeff_ne hreg_x1g (by rw [hyn]; exact h0)
    · have hk : k < yOrder g := by omega
      have hne0 := isYRegular_coeff_ne hreg_x1g
      rw [hyn, hcoeff k] at hne0
      exact hne0 (isYRegular_coeff_zero hreg_g hk)
  · have hzero := isYRegular_coeff_zero hreg_x1g hgt
    rw [hcoeff] at hzero
    exact isYRegular_coeff_ne hreg_g hzero

/-- If `InMaxIdeal V (x / y)` and `f(x, y) = 0`, then `psOrder (mvPolyToPowerSeries f) < m`
where `m = yOrder (mvPolyToPowerSeries f)`. In particular, for `m = 1` this implies `y / x ∈ V`. -/
lemma psOrder_lt_yOrder_of_x_div_y_inMaxIdeal {K : Type*} [Field K] [Algebra ℂ K]
    {V : ValuationSubring K} (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {x y : K} (hy : InMaxIdeal V y) (hy0 : y ≠ 0)
    (hxy : InMaxIdeal V (x / y))
    {f : MvPolynomial (Fin 2) ℂ} {m : ℕ}
    (hreg : IsYRegular (mvPolyToPowerSeries f) m)
    (hfev : MvPolynomial.aeval ![x, y] f = 0) :
    psOrder (mvPolyToPowerSeries f) < m := by
  have hf_ne : mvPolyToPowerSeries f ≠ 0 := by
    intro h0; exact isYRegular_coeff_ne hreg (by rw [h0, map_zero])
  have hord := hasOrder_psOrder hf_ne
  have hle : psOrder (mvPolyToPowerSeries f) ≤ m := by
    by_contra hgt
    exact isYRegular_coeff_ne hreg (hord.1 (Finsupp.single 1 m) (by unfold totalDeg; simp; omega))
  by_contra hnotlt
  have heq : psOrder (mvPolyToPowerSeries f) = m := by omega
  -- Divide `0 = aeval ![x, y] f` by `y ^ m`.
  have hdiv : MvPolynomial.aeval ![x, y] f / y ^ m = 0 := by rw [hfev, zero_div]
  have hsum : MvPolynomial.aeval ![x, y] f / y ^ m =
      ∑ e ∈ f.support, algebraMap ℂ K (f.coeff e) *
        ((x / y) ^ e 0 * y ^ (e 0 + e 1 - m)) := by
    conv_lhs => rw [f.as_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hge : m ≤ e 0 + e 1 := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp he) (hord.1 e (by unfold totalDeg; omega))
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpow : x ^ e 0 * y ^ e 1 / y ^ m = (x / y) ^ e 0 * y ^ (e 0 + e 1 - m) := by
      rw [div_pow]
      have h2 : y ^ e 1 * y ^ e 0 = y ^ (e 0 + e 1 - m) * y ^ m := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      field_simp [hy0]
      calc x ^ e 0 * y ^ e 1 * y ^ e 0 = x ^ e 0 * (y ^ e 1 * y ^ e 0) := by ring
        _ = x ^ e 0 * (y ^ (e 0 + e 1 - m) * y ^ m) := by rw [h2]
        _ = x ^ e 0 * y ^ m * y ^ (e 0 + e 1 - m) := by ring
    rw [mul_div_assoc, hpow]
  rw [hsum] at hdiv
  set em : Fin 2 →₀ ℕ := Finsupp.single 1 m
  have hem_mem : em ∈ f.support := MvPolynomial.mem_support_iff.mpr (isYRegular_coeff_ne hreg)
  rw [← Finset.add_sum_erase _ _ hem_mem] at hdiv
  have hterm_m : algebraMap ℂ K (f.coeff em) *
      ((x / y) ^ em 0 * y ^ (em 0 + em 1 - m)) = algebraMap ℂ K (f.coeff em) := by
    simp [em]
  rw [hterm_m] at hdiv
  have hrest_max : InMaxIdeal V (∑ e ∈ f.support.erase em,
      algebraMap ℂ K (f.coeff e) * ((x / y) ^ e 0 * y ^ (e 0 + e 1 - m))) := by
    refine inMaxIdeal_sum _ _ fun e he ↦ ?_
    have hne : e ≠ em := (Finset.mem_erase.mp he).1
    have hge : m ≤ e 0 + e 1 := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp (Finset.mem_erase.mp he).2)
        (hord.1 e (by unfold totalDeg; omega))
    refine inMaxIdeal_mul_left (hC _) ?_
    by_cases he0 : 1 ≤ e 0
    · exact inMaxIdeal_mul_right (inMaxIdeal_pow hxy he0) (V.toSubring.pow_mem hy.1 _)
    · have he0' : e 0 = 0 := by omega
      have he1_gt : m < e 1 := by
        by_contra hle'
        have he1' : e 1 = m := by omega
        exact hne (by ext i; fin_cases i <;> simp [em, he0', he1'])
      exact inMaxIdeal_mul_left (V.toSubring.pow_mem hxy.1 _) (inMaxIdeal_pow hy (by omega))
  have hcm_eq : algebraMap ℂ K (f.coeff em) =
      -(∑ e ∈ f.support.erase em,
        algebraMap ℂ K (f.coeff e) * ((x / y) ^ e 0 * y ^ (e 0 + e 1 - m))) := by
    linear_combination hdiv
  exact not_inMaxIdeal_algebraMap hC (isYRegular_coeff_ne hreg) (hcm_eq ▸ inMaxIdeal_neg hrest_max)

/-! ## 4. Divisor-Mask Polynomial `eDivPoly` and Blow-Up Step -/

/-- Exceptional divisor mask `E_div(eX0, eX1) ∈ {1, x, y, x y}` in `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def eDivPoly (eX0 eX1 : Bool) : MvPolynomial (Fin 2) ℂ :=
  (if eX0 then MvPolynomial.X 0 else 1) * (if eX1 then MvPolynomial.X 1 else 1)

/-- Degree of `eDivPoly eX0 eX1`. -/
def eDivDeg (eX0 eX1 : Bool) : ℕ :=
  (if eX0 then 1 else 0) + (if eX1 then 1 else 0)

lemma mvPolyToPowerSeries_eDivPoly (eX0 eX1 : Bool) :
    mvPolyToPowerSeries (eDivPoly eX0 eX1) =
      (if eX0 then X 0 else 1) * (if eX1 then X 1 else 1) := by
  have hX0 : mvPolyToPSAlgHom (MvPolynomial.X 0) = X 0 := mvPolyToPSAlgHom_X 0
  have hX1 : mvPolyToPSAlgHom (MvPolynomial.X 1) = X 1 := mvPolyToPSAlgHom_X 1
  change mvPolyToPSAlgHom (eDivPoly eX0 eX1) = _
  dsimp only [eDivPoly]
  rw [map_mul]
  cases eX0 <;> cases eX1 <;> simp [hX0, hX1]

lemma hasOrder_eDivPoly_mul (eX0 eX1 : Bool) {f : MvPowerSeries (Fin 2) ℂ} {r : ℕ}
    (hf : HasOrder f r) :
    HasOrder (mvPolyToPowerSeries (eDivPoly eX0 eX1) * f) (eDivDeg eX0 eX1 + r) := by
  have hX0_ord : ∀ {g : MvPowerSeries (Fin 2) ℂ} {k : ℕ},
      HasOrder g k → HasOrder (X 0 * g) (1 + k) := by
    intro g k hg
    refine ⟨fun e he ↦ ?_, ?_⟩
    · rw [mul_comm, coeff_mul_X_eq]
      split_ifs with hle
      · have he0 : 1 ≤ e 0 := by simpa using hle 0
        exact hg.1 _ (by unfold totalDeg at he ⊢; simp; omega)
      · rfl
    · obtain ⟨e, he, hc⟩ := hg.2
      refine ⟨e + Finsupp.single 0 1, by unfold totalDeg at he ⊢; simp; omega, ?_⟩
      rw [mul_comm, coeff_mul_X_eq, if_pos le_add_self, add_tsub_cancel_right]
      exact hc
  have hX1_ord : ∀ {g : MvPowerSeries (Fin 2) ℂ} {k : ℕ},
      HasOrder g k → HasOrder (X 1 * g) (1 + k) := by
    intro g k hg
    refine ⟨fun e he ↦ ?_, ?_⟩
    · rw [mul_comm, coeff_mul_X_eq]
      split_ifs with hle
      · have he1 : 1 ≤ e 1 := by simpa using hle 1
        exact hg.1 _ (by unfold totalDeg at he ⊢; simp; omega)
      · rfl
    · obtain ⟨e, he, hc⟩ := hg.2
      refine ⟨e + Finsupp.single 1 1, by unfold totalDeg at he ⊢; simp; omega, ?_⟩
      rw [mul_comm, coeff_mul_X_eq, if_pos le_add_self, add_tsub_cancel_right]
      exact hc
  rw [mvPolyToPowerSeries_eDivPoly]
  cases eX0 <;> cases eX1
  · simpa [eDivDeg] using hf
  · simpa [eDivDeg] using hX1_ord hf
  · simpa [eDivDeg] using hX0_ord hf
  · simpa [eDivDeg, mul_assoc, show 1 + (1 + r) = 2 + r by omega] using hX0_ord (hX1_ord hf)

/-- Single Chart-1 blow-up step (`y = x(c + y₁)`): produces the strict transform `(A_new, B_new, f₁)`
with `eX0' = true`, `eX1' = (eX1 && decide (c = 0))`, and new residue `ρ₁` such that
`ρ₁ ∈ V → ρ ∈ V` (using `local_carnicer_order_le`). -/
private lemma chart1_blowup_step {K : Type*} [Field K] [Algebra ℂ K]
    {V : ValuationSubring K} (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    {x y ρ : K} (hx : InMaxIdeal V x) (hy : InMaxIdeal V y) (hx0 : x ≠ 0)
    (c : ℂ) (hy1 : InMaxIdeal V (y / x - algebraMap ℂ K c))
    {A B f : MvPolynomial (Fin 2) ℂ} {eX0 eX1 : Bool}
    (hnd : IsNonDicriticalGerm (mvPolyToPowerSeries A) (mvPolyToPowerSeries B))
    (heX0 : eX0 = true → MvPolynomial.X 0 ∣ B)
    (heX1 : eX1 = true → MvPolynomial.X 1 ∣ A)
    (hsq : Squarefree (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f)))
    (hf_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f))
    (hfev : MvPolynomial.aeval ![x, y] f = 0)
    (hinv : mvPolyToPowerSeries (eDivPoly eX0 eX1 * f) ∣
      mvPolyToPowerSeries A * psDeriv 1 (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f)) -
      mvPolyToPowerSeries B * psDeriv 0 (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f)))
    (hρA : MvPolynomial.aeval ![x, y] A =
      ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 0 f))
    (hρB : MvPolynomial.aeval ![x, y] B =
      ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 1 f)) :
    let y₁ : K := y / x - algebraMap ℂ K c
    let eX1' : Bool := eX1 && decide (c = 0)
    ∃ (A_new B_new f₁ : MvPolynomial (Fin 2) ℂ) (r : ℕ) (ρ₁ : K),
      HasOrder (mvPolyToPowerSeries f) r ∧
      polyBlowXC c f = MvPolynomial.X 0 ^ r * f₁ ∧
      IsNonDicriticalGerm (mvPolyToPowerSeries A_new) (mvPolyToPowerSeries B_new) ∧
      (MvPolynomial.X 0 ∣ B_new) ∧
      (eX1' = true → MvPolynomial.X 1 ∣ A_new) ∧
      Squarefree (mvPolyToPowerSeries (eDivPoly true eX1' * f₁)) ∧
      ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f₁) ∧
      MvPolynomial.aeval ![x, y₁] f₁ = 0 ∧
      mvPolyToPowerSeries (eDivPoly true eX1' * f₁) ∣
        mvPolyToPowerSeries A_new *
          psDeriv 1 (mvPolyToPowerSeries (eDivPoly true eX1' * f₁)) -
        mvPolyToPowerSeries B_new *
          psDeriv 0 (mvPolyToPowerSeries (eDivPoly true eX1' * f₁)) ∧
      MvPolynomial.aeval ![x, y₁] A_new =
        ρ₁ * MvPolynomial.aeval ![x, y₁] (eDivPoly true eX1' * MvPolynomial.pderiv 0 f₁) ∧
      MvPolynomial.aeval ![x, y₁] B_new =
        ρ₁ * MvPolynomial.aeval ![x, y₁] (eDivPoly true eX1' * MvPolynomial.pderiv 1 f₁) ∧
      (ρ₁ ∈ V → ρ ∈ V) := by
  classical
  set y₁ : K := y / x - algebraMap ℂ K c
  set eX1' : Bool := eX1 && decide (c = 0)
  have hy_eq : y = x * (algebraMap ℂ K c + y₁) := by
    dsimp only [y₁]; field_simp [hx0]; ring
  have hev_comp : ∀ P : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.aeval ![x, y₁] (polyBlowXC c P) = MvPolynomial.aeval ![x, y] P := by
    intro P
    have hcomp : (MvPolynomial.aeval ![x, y₁]).comp (polyBlowXC c) =
        MvPolynomial.aeval ![x, y] := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j
      · simp [polyBlowXC]
      · simp [polyBlowXC, hy_eq]
    exact AlgHom.congr_fun hcomp P
  -- 1. Order `r` of `f` and strict transform `f₁`.
  have hf_ne : mvPolyToPowerSeries f ≠ 0 := fun h0 ↦ hf_ndX0 (by rw [h0]; exact dvd_zero _)
  set r : ℕ := psOrder (mvPolyToPowerSeries f)
  have hf_ord : HasOrder (mvPolyToPowerSeries f) r := hasOrder_psOrder hf_ne
  obtain ⟨f₁, hf₁_poly⟩ := polyBlowXC_factor c (fun e he ↦ hf_ord.1 e he)
  have hf₁_ps : subst (blowXC c) (mvPolyToPowerSeries f) = X 0 ^ r * mvPolyToPowerSeries f₁ := by
    rw [← mvPolyToPowerSeries_polyBlowXC, hf₁_poly]
    change mvPolyToPSAlgHom (MvPolynomial.X 0 ^ r * f₁) = _
    rw [map_mul, map_pow]
    rw [mvPolyToPSAlgHom_X]; rfl
  have hf₁_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f₁) := by
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    have h1 : subst (blowXC c) (mvPolyToPowerSeries f) = X 0 ^ (r + 1) * q := by
      rw [hf₁_ps, hq, pow_succ]; ring
    -- Contradicts `HasOrder f r`: `blowXC_factor` says `X 0 ^ (r + 1) ∣ subst (blowXC c) f`
    -- implies `homogPart r f = 0`!
    obtain ⟨e, he, hc⟩ := hf_ord.2
    -- Use `coeff_subst_blowXC_eq_poly_comp`: degree-`r` polynomial part is nonzero!
    set Pf : Polynomial ℂ :=
      MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] (homogPart r (mvPolyToPowerSeries f))
    have hPf_ne : Pf ≠ 0 := by
      intro h0
      have hc' := coeff_eval₂_homogPart r (mvPolyToPowerSeries f) (e 1)
      change Pf.coeff (e 1) = _ at hc'
      rw [h0, Polynomial.coeff_zero] at hc'
      have he1_le : e 1 ≤ r := by unfold totalDeg at he; omega
      rw [if_pos he1_le] at hc'
      have hfmt : Finsupp.single (0 : Fin 2) (r - e 1) + Finsupp.single 1 (e 1) = e := by
        ext i; fin_cases i <;> simp <;> unfold totalDeg at he <;> omega
      rw [hfmt] at hc'
      exact hc hc'.symm
    have hcomp_zero : Pf.comp (Polynomial.C c + Polynomial.X) = 0 := by
      ext k
      rw [Polynomial.coeff_zero, ← coeff_subst_blowXC_eq_poly_comp c (mvPolyToPowerSeries f) r k,
        h1, coeff_X0_pow_mul']
      split_ifs with hle
      · simp at hle
      · rfl
    have hPf0 : Pf = 0 := by
      have h2 := congr_arg (fun P : Polynomial ℂ ↦ P.comp (Polynomial.X - Polynomial.C c))
        hcomp_zero
      rw [Polynomial.zero_comp, Polynomial.comp_assoc] at h2
      have hlin : (Polynomial.C c + Polynomial.X).comp (Polynomial.X - Polynomial.C c) =
          Polynomial.X := by
        simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [hlin, Polynomial.comp_X] at h2
      exact h2
    exact hPf_ne hPf0
  have hf₁_ev : MvPolynomial.aeval ![x, y₁] f₁ = 0 := by
    have h1 := hev_comp f
    rw [hf₁_poly, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, hfev] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero r hx0)
  -- 2. Handle trivial case `A = 0 ∧ B = 0`: then `ρ = 0 ∈ V` immediately? Wait: `A, B` could be 0
  --    only if `(A, B)` is dicritical! In fact `A = 0 ∧ B = 0` contradicts `IsNonDicriticalGerm`.
  have hAB_ne : mvPolyToPowerSeries A ≠ 0 ∨ mvPolyToPowerSeries B ≠ 0 := by
    by_contra h0; push Not at h0
    have hA0 : mvPolyToPowerSeries A = 0 := h0.1
    have hB0 : mvPolyToPowerSeries B = 0 := h0.2
    -- Every `X 1 - C c * X 0` is a separatrix of `(0, 0)`, contradicting `hnd`!
    let sepIdeals := { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
      ∃ g : MvPowerSeries (Fin 2) ℂ,
        Irreducible g ∧ constantCoeff g = 0 ∧
        g ∣ (mvPolyToPowerSeries A * psDeriv 1 g - mvPolyToPowerSeries B * psDeriv 0 g) ∧
        I = Ideal.span {g} }
    have hmem : ∀ a : ℂ, Ideal.span {X 1 - embedX0 (PowerSeries.C a * PowerSeries.X)} ∈
        sepIdeals := fun a ↦ by
      let ψ := PowerSeries.C a * PowerSeries.X
      have hψ0 : PowerSeries.constantCoeff ψ = 0 := by simp [ψ]
      refine ⟨X 1 - embedX0 ψ, ?_, ?_, ?_, rfl⟩
      · rw [← polyToMvPS_X_sub_C]
        refine (prime_polyToMvPS_of_isWeierstrassPoly (isWeierstrassPoly_X_sub_C hψ0) le_rfl
          ⟨Polynomial.X_sub_C_ne_zero ψ, fun hu ↦ by
            have h := Polynomial.natDegree_eq_zero_of_isUnit hu
            rw [Polynomial.natDegree_X_sub_C] at h; exact one_ne_zero h,
          fun P Q hd ↦ by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_mul] at hd
            exact (mul_eq_zero.mp hd).imp Polynomial.dvd_iff_isRoot.mpr
              Polynomial.dvd_iff_isRoot.mpr⟩).irreducible
      · simp [map_sub, constantCoeff_X, constantCoeff_embedX0, hψ0]
      · rw [hA0, hB0]; simp
    have hinj : Function.Injective (fun a : ℂ ↦
        Ideal.span {X 1 - embedX0 (PowerSeries.C a * PowerSeries.X)}) := by
      intro a₁ a₂ hEq
      have hm : X 1 - embedX0 (PowerSeries.C a₂ * PowerSeries.X) ∈
          Ideal.span {X 1 - embedX0 (PowerSeries.C a₁ * PowerSeries.X)} := by
        dsimp only at hEq; rw [hEq]; exact Ideal.subset_span rfl
      rcases Ideal.mem_span_singleton.mp hm with ⟨u, hu⟩
      have hψ1 : PowerSeries.constantCoeff (PowerSeries.C a₁ * PowerSeries.X) = 0 := by simp
      have hev := congr_arg (fun g ↦ evalCurve g (PowerSeries.C a₁ * PowerSeries.X)) hu
      rw [evalCurve_sub _ _ hψ1, evalCurve_X1 _ hψ1, evalCurve_embedX0 _ _ hψ1,
        evalCurve_mul _ _ hψ1, evalCurve_sub _ _ hψ1, evalCurve_X1 _ hψ1,
        evalCurve_embedX0 _ _ hψ1, sub_self, zero_mul] at hev
      have h1 := congr_arg (PowerSeries.coeff 1) (sub_eq_zero.mp hev)
      simpa [PowerSeries.coeff_C_mul] using h1
    have hfin : (Set.univ : Set ℂ).Finite := by
      have : Finite sepIdeals := Set.finite_coe_iff.mpr hnd
      exact Set.finite_coe_iff.mp
        (Finite.of_injective (fun a : (Set.univ : Set ℂ) ↦ (⟨_, hmem a.1⟩ : sepIdeals))
          (fun a₁ a₂ h ↦ Subtype.ext (hinj (congr_arg Subtype.val h))))
    exact Set.infinite_univ hfin
  -- 3. Order `ν` of `(A, B)` and non-vanishing tangent cone + `local_carnicer_order_le`!
  set ν : ℕ :=
    if mvPolyToPowerSeries A = 0 then psOrder (mvPolyToPowerSeries B)
    else if mvPolyToPowerSeries B = 0 then psOrder (mvPolyToPowerSeries A)
    else min (psOrder (mvPolyToPowerSeries A)) (psOrder (mvPolyToPowerSeries B))
  have hA_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e (mvPolyToPowerSeries A) = 0 := by
    intro e he
    dsimp only [ν] at he
    split_ifs at he with hA0 hB0
    · rw [hA0, map_zero]
    · exact (hasOrder_psOrder hA0).1 e he
    · exact (hasOrder_psOrder hA0).1 e (lt_of_lt_of_le he (min_le_left _ _))
  have hB_lo : ∀ e : Fin 2 →₀ ℕ, totalDeg e < ν → coeff e (mvPolyToPowerSeries B) = 0 := by
    intro e he
    dsimp only [ν] at he
    split_ifs at he with hA0 hB0
    · exact (hasOrder_psOrder (hAB_ne.resolve_left (not_not.mpr hA0))).1 e he
    · rw [hB0, map_zero]
    · exact (hasOrder_psOrder hB0).1 e (lt_of_lt_of_le he (min_le_right _ _))
  have hAB_hom_ne : homogPart ν (mvPolyToPowerSeries A) ≠ 0 ∨
      homogPart ν (mvPolyToPowerSeries B) ≠ 0 := by
    dsimp only [ν]
    split_ifs with hA0 hB0
    · exact Or.inr (homogPart_ne_zero_of_hasOrder
        (hasOrder_psOrder (hAB_ne.resolve_left (not_not.mpr hA0))))
    · exact Or.inl (homogPart_ne_zero_of_hasOrder (hasOrder_psOrder hA0))
    · rcases le_total (psOrder (mvPolyToPowerSeries A)) (psOrder (mvPolyToPowerSeries B))
        with hle | hle
      · rw [min_eq_left hle]
        exact Or.inl (homogPart_ne_zero_of_hasOrder (hasOrder_psOrder hA0))
      · rw [min_eq_right hle]
        exact Or.inr (homogPart_ne_zero_of_hasOrder (hasOrder_psOrder hB0))
  have htc_ne : tangentCone (mvPolyToPowerSeries A) (mvPolyToPowerSeries B) ν ≠ 0 :=
    tangentCone_ne_zero_of_isNonDicriticalGerm hnd hA_lo hB_lo hAB_hom_ne
  -- Apply `local_carnicer_order_le` to `E_div * f`!
  have hEf_ord : HasOrder (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f))
      (eDivDeg eX0 eX1 + r) := by
    have hmul : mvPolyToPowerSeries (eDivPoly eX0 eX1 * f) =
        mvPolyToPowerSeries (eDivPoly eX0 eX1) * mvPolyToPowerSeries f :=
      map_mul mvPolyToPSAlgHom _ _
    rw [hmul]
    exact hasOrder_eDivPoly_mul eX0 eX1 hf_ord
  have hr_tot_le : eDivDeg eX0 eX1 + r ≤ ν + 1 :=
    local_carnicer_order_le hnd hA_lo hB_lo htc_ne hsq hEf_ord hinv
  -- 4. Factor `polyBlowXC c A = X 0 ^ ν * A₁`, `polyBlowXC c B = X 0 ^ ν * B₁`.
  obtain ⟨A₁, hA₁_poly⟩ := polyBlowXC_factor c (fun e he ↦ hA_lo e he)
  obtain ⟨B₁, hB₁_poly⟩ := polyBlowXC_factor c (fun e he ↦ hB_lo e he)
  set A_new : MvPolynomial (Fin 2) ℂ := A₁ + (MvPolynomial.C c + MvPolynomial.X 1) * B₁
  set B_new : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * B₁
  have hA₁_ps : subst (blowXC c) (mvPolyToPowerSeries A) = X 0 ^ ν * mvPolyToPowerSeries A₁ := by
    rw [← mvPolyToPowerSeries_polyBlowXC, hA₁_poly]
    change mvPolyToPSAlgHom (MvPolynomial.X 0 ^ ν * A₁) = _
    rw [map_mul, map_pow]
    rw [mvPolyToPSAlgHom_X]; rfl
  have hB₁_ps : subst (blowXC c) (mvPolyToPowerSeries B) = X 0 ^ ν * mvPolyToPowerSeries B₁ := by
    rw [← mvPolyToPowerSeries_polyBlowXC, hB₁_poly]
    change mvPolyToPSAlgHom (MvPolynomial.X 0 ^ ν * B₁) = _
    rw [map_mul, map_pow]
    rw [mvPolyToPSAlgHom_X]; rfl
  have hAnew_ps : mvPolyToPowerSeries A_new =
      mvPolyToPowerSeries A₁ + (C c + X 1) * mvPolyToPowerSeries B₁ := by
    change mvPolyToPSAlgHom (A₁ + (MvPolynomial.C c + MvPolynomial.X 1) * B₁) = _
    rw [map_add, map_mul, map_add]
    have hX1 : mvPolyToPSAlgHom (MvPolynomial.X 1) = X 1 := mvPolyToPSAlgHom_X 1
    have hC' : mvPolyToPSAlgHom (MvPolynomial.C c) = C c := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
    rw [hX1, hC']; rfl
  have hBnew_ps : mvPolyToPowerSeries B_new = X 0 * mvPolyToPowerSeries B₁ := by
    change mvPolyToPSAlgHom (MvPolynomial.X 0 * B₁) = _
    rw [map_mul]
    rw [mvPolyToPSAlgHom_X]; rfl
  have hnd_new : IsNonDicriticalGerm (mvPolyToPowerSeries A_new) (mvPolyToPowerSeries B_new) := by
    rw [hAnew_ps, hBnew_ps]
    exact isNonDicriticalGerm_blowXC c hnd hA₁_ps hB₁_ps
  -- 5. Unit factor `u_E` from `polyBlowXC c (eDivPoly eX0 eX1)`.
  set uE : MvPolynomial (Fin 2) ℂ :=
    if eX1 && !decide (c = 0) then MvPolynomial.C c + MvPolynomial.X 1 else 1
  have huE_poly : polyBlowXC c (eDivPoly eX0 eX1) =
      MvPolynomial.X 0 ^ (eDivDeg eX0 eX1) * uE * (if eX1' then MvPolynomial.X 1 else 1) := by
    dsimp only [eDivPoly, eDivDeg, uE, eX1']
    by_cases hc : c = 0
    · subst hc
      cases eX0 <;> cases eX1 <;>
        simp [polyBlowXC, map_mul, map_add, pow_two] <;> ring
    · cases eX0 <;> cases eX1 <;>
        simp [hc, polyBlowXC, map_mul, map_add, pow_two] <;> ring
  have huE_inv : MvPolynomial.aeval ![x, y₁] uE ≠ 0 ∧ (MvPolynomial.aeval ![x, y₁] uE)⁻¹ ∈ V := by
    dsimp only [uE]
    by_cases hflag : eX1 && !decide (c = 0)
    · rw [if_pos hflag]
      have hc0 : c ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hflag
        exact hflag.2
      refine aeval_inv_mem_of_coeff_zero_ne_zero hC hx hy1 ?_
      simp [hc0]
    · rw [if_neg hflag, map_one]; exact ⟨one_ne_zero, by rw [inv_one]; exact V.toSubring.one_mem⟩
  have huE_mem : MvPolynomial.aeval ![x, y₁] uE ∈ V :=
    (aeval_mem_and_sub_coeff_zero_inMaxIdeal hC hx hy1 uE).1
  -- 6. Check `eX1' = true → X 1 ∣ A_new`.
  have heX1'_new : eX1' = true → MvPolynomial.X 1 ∣ A_new := by
    intro h1
    simp only [eX1', Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨he1, rfl⟩
    rcases heX1 he1 with ⟨Q, hQ⟩
    have hQ_blow : MvPolynomial.X 0 ^ ν * A₁ =
        MvPolynomial.X 0 * MvPolynomial.X 1 * polyBlowXC 0 Q := by
      rw [← hA₁_poly, hQ, map_mul, polyBlowXC_X1]; simp
    have hX1_dvd_A1 : MvPolynomial.X 1 ∣ A₁ := by
      apply X1_dvd_mvPoly_of_X1_dvd_ps
      have hps : X 0 ^ ν * mvPolyToPowerSeries A₁ =
          X 1 * (X 0 * mvPolyToPowerSeries (polyBlowXC 0 Q)) := by
        have h1 := congr_arg mvPolyToPSAlgHom hQ_blow
        simp only [map_mul, map_pow, mvPolyToPSAlgHom_X] at h1
        change X 0 ^ ν * mvPolyToPowerSeries A₁ = X 0 * X 1 * mvPolyToPowerSeries (polyBlowXC 0 Q) at h1
        linear_combination h1
      have hsw : X 0 ∣ X 1 ^ ν * swapXY (mvPolyToPowerSeries A₁) := by
        refine ⟨X 1 * swapXY (mvPolyToPowerSeries (polyBlowXC 0 Q)), ?_⟩
        have h1 := congr_arg swapXY hps
        have hsw_pow : ∀ (a : MvPowerSeries (Fin 2) ℂ) (n : ℕ), swapXY (a ^ n) = (swapXY a) ^ n := by
          intro a n; induction n with
          | zero =>
            rw [pow_zero, pow_zero]
            have hX1_ne : (X 1 : MvPowerSeries (Fin 2) ℂ) ≠ 0 :=
              fun h0 ↦ (one_ne_zero (α := ℂ))
                (by simpa using congr_arg (coeff (Finsupp.single (1 : Fin 2) 1)) h0)
            apply mul_right_cancel₀ hX1_ne
            rw [← swapXY_X0, ← swapXY_mul, one_mul, one_mul, swapXY_X0]
          | succ n ih => rw [pow_succ, swapXY_mul, ih, pow_succ]
        simp only [swapXY_mul, hsw_pow, swapXY_X0, swapXY_X1] at h1
        exact h1
      have hndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ X 1 ^ ν) := by
        intro hd
        have hd1 := prime_X0_s3.dvd_of_dvd_pow hd
        rcases hd1 with ⟨q, hq⟩
        have hc := congr_arg (coeff (Finsupp.single (1 : Fin 2) 1)) hq
        rw [coeff_X_eq, if_pos rfl, mul_comm, coeff_mul_X_eq] at hc
        have hnot : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single 1 1) := by
          intro hle; have := hle 0; simp at this
        simp [hnot] at hc
      rcases prime_X0_s3.dvd_or_dvd hsw with h0 | hA
      · exact absurd h0 hndX0
      · rcases hA with ⟨q, hq⟩
        exact ⟨swapXY q, by rw [← swapXY_swapXY (mvPolyToPowerSeries A₁), hq, swapXY_mul, swapXY_X0]⟩
    rcases hX1_dvd_A1 with ⟨R, hR⟩
    refine ⟨R + B₁, ?_⟩
    dsimp only [A_new]; rw [hR]; simp; ring
  -- 7. Check `Squarefree (mvPolyToPowerSeries (eDivPoly true eX1' * f₁))`.
  have hf_sq : Squarefree (mvPolyToPowerSeries f) :=
    hsq.squarefree_of_dvd ⟨mvPolyToPowerSeries (eDivPoly eX0 eX1), by
      rw [show mvPolyToPowerSeries (eDivPoly eX0 eX1 * f) =
        mvPolyToPowerSeries (eDivPoly eX0 eX1) * mvPolyToPowerSeries f from
        map_mul mvPolyToPSAlgHom _ _]; ring⟩
  have hf₁_sq : Squarefree (mvPolyToPowerSeries f₁) :=
    squarefree_strictTransform_blowXC c hf_sq hf₁_ps hf₁_ndX0
  have hsq_new : Squarefree (mvPolyToPowerSeries (eDivPoly true eX1' * f₁)) := by
    have hmul : mvPolyToPowerSeries (eDivPoly true eX1' * f₁) =
        mvPolyToPowerSeries (eDivPoly true eX1') * mvPolyToPowerSeries f₁ :=
      map_mul mvPolyToPSAlgHom _ _
    rw [hmul, mvPolyToPowerSeries_eDivPoly]
    have hprime_X0 : Prime (X 0 : MvPowerSeries (Fin 2) ℂ) := prime_X0_s3
    have hprime_X1 : Prime (X 1 : MvPowerSeries (Fin 2) ℂ) := by
      refine ⟨fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa using congr_arg (coeff (Finsupp.single (1 : Fin 2) 1)) h0),
        fun hu ↦ (one_ne_zero (α := ℂ)) (by
          have := (isUnit_iff_ne_zero.mp (hu.map constantCoeff))
          simp at this),
        fun a b hdvd ↦ ?_⟩
      have hd' : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY a * swapXY b := by
        rcases hdvd with ⟨q, hq⟩
        refine ⟨swapXY q, ?_⟩
        rw [← swapXY_mul, hq, swapXY_mul, swapXY_X1]
      rcases prime_X0_s3.dvd_or_dvd hd' with ha | hb
      · left; rcases ha with ⟨q, hq⟩
        exact ⟨swapXY q, by rw [← swapXY_swapXY a, hq, swapXY_mul, swapXY_X0]⟩
      · right; rcases hb with ⟨q, hq⟩
        exact ⟨swapXY q, by rw [← swapXY_swapXY b, hq, swapXY_mul, swapXY_X0]⟩
    have hsq_mul_prime : ∀ {p g : MvPowerSeries (Fin 2) ℂ},
        Prime p → Squarefree g → ¬ (p ∣ g) → Squarefree (p * g) := by
      intro p g hp hsg hndvd d hd
      rcases hd with ⟨q, hq⟩
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨d', rfl⟩
        have h1 : p * (d' * (p * d') * q) = p * g := by linear_combination hq.symm
        have h2 : d' * (p * d') * q = g := mul_left_cancel₀ hp.ne_zero h1
        exact absurd ⟨d' * d' * q, by linear_combination h2.symm⟩ hndvd
      · have hdd_ndvd : ¬ (p ∣ d * d) := fun h ↦
          (hp.dvd_or_dvd h).elim hpd hpd
        have hpg : p ∣ q := (hp.dvd_or_dvd ⟨g, hq.symm⟩).resolve_left hdd_ndvd
        rcases hpg with ⟨q', rfl⟩
        have h2 : g = d * d * q' := mul_left_cancel₀ hp.ne_zero (by linear_combination hq)
        exact hsg d ⟨q', h2⟩
    by_cases h1 : eX1' = true
    · simp only [h1, ↓reduceIte]
      have hf₁_ndX1 : ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f₁) := by
        intro hdvd
        simp only [eX1', Bool.and_eq_true, decide_eq_true_eq] at h1
        rcases h1 with ⟨he1, rfl⟩
        -- `X 1 ∣ f₁` implies `X 1 ∣ subst (blowXC 0) f`, hence `X 1 ∣ f`, contradicting `hsq`.
        have hX1_f : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f := by
          rcases hdvd with ⟨q, hq⟩
          have hsub0 : subst (blowXC 0) (mvPolyToPowerSeries f) = X 1 * (X 0 ^ r * q) := by
            rw [hf₁_ps, hq]; ring
          -- Evaluate coefficient `(n, 0)` of `subst (blowXC 0) f`: equals `coeff (n, 0) f`!
          have hf_y0 : ∀ n : ℕ, coeff (Finsupp.single 0 n) (mvPolyToPowerSeries f) = 0 := by
            intro n
            have hcn := congr_arg (coeff (Finsupp.single (0 : Fin 2) n)) hsub0
            have hR : coeff (Finsupp.single (0 : Fin 2) n) (X 1 * (X 0 ^ r * q)) = 0 := by
              rw [mul_comm, coeff_mul_X_eq]
              have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 n) := by
                intro hle; have := hle 1; simp at this
              simp [hnot]
            rw [hR] at hcn
            have hL : coeff (Finsupp.single (0 : Fin 2) n)
                (subst (blowXC 0) (mvPolyToPowerSeries f)) =
                coeff (Finsupp.single (0 : Fin 2) n) (mvPolyToPowerSeries f) := by
              rw [coeff_subst (hasSubst_blowXC 0)]
              rw [finsum_eq_single _ (Finsupp.single 0 n)]
              · rw [fin2_finsupp_prod _ _ (fun _ ↦ pow_zero _)]
                simp [blowXC, X_pow_eq, coeff_monomial]
              · intro d hd
                rw [fin2_finsupp_prod d _ (fun _ ↦ pow_zero _)]
                simp only [blowXC, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_add,
                  mul_pow]
                have hprod' : (X 0 : MvPowerSeries (Fin 2) ℂ) ^ d 0 *
                    (X 0 ^ d 1 * X 1 ^ d 1) = X 0 ^ (d 0 + d 1) * X 1 ^ d 1 := by
                  rw [pow_add]; ring
                rw [hprod', coeff_X0_pow_mul_X1_pow]
                have hne : Finsupp.single (0 : Fin 2) n ≠
                    Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (d 1) := by
                  intro hEq; apply hd
                  have h0 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hEq
                  have h1' := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) hEq
                  simp at h0 h1'
                  ext i; fin_cases i <;> simp <;> omega
                rw [if_neg hne, smul_zero]
            rw [← hL]; exact hcn
          -- Therefore `MvPolynomial.X 1 ∣ f`, hence `X 1 ∣ mvPolyToPowerSeries f`.
          have hzero_f : ∀ e : Fin 2 →₀ ℕ, e 1 = 0 → f.coeff e = 0 := by
            intro e he1'
            have heq : e = Finsupp.single 0 (e 0) := by ext i; fin_cases i <;> simp [he1']
            rw [heq]; exact hf_y0 (e 0)
          have hX1_poly : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∣ f := by
            refine ⟨∑ e ∈ f.support, MvPolynomial.monomial (e - Finsupp.single 1 1) (f.coeff e), ?_⟩
            rw [Finset.mul_sum]
            conv_lhs => rw [f.as_sum]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have he1_pos : 1 ≤ e 1 := by
              by_contra hlt
              exact (MvPolynomial.mem_support_iff.mp he) (hzero_f e (by omega))
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
            rw [show Finsupp.single (1 : Fin 2) 1 + (e - Finsupp.single 1 1) = e by
              ext i; fin_cases i <;> simp <;> omega]
          rcases hX1_poly with ⟨g, hg⟩
          refine ⟨mvPolyToPowerSeries g, ?_⟩
          have h1 := congr_arg mvPolyToPSAlgHom hg
          rw [map_mul, mvPolyToPSAlgHom_X] at h1
          exact h1
        have hX1_eDiv : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣
            mvPolyToPowerSeries (eDivPoly eX0 true) := by
          rw [mvPolyToPowerSeries_eDivPoly]; cases eX0 <;> simp
        have hsq_X1 : X 1 * X 1 ∣ mvPolyToPowerSeries (eDivPoly eX0 true * f) := by
          rw [show mvPolyToPowerSeries (eDivPoly eX0 true * f) =
            mvPolyToPowerSeries (eDivPoly eX0 true) * mvPolyToPowerSeries f from
            map_mul mvPolyToPSAlgHom _ _]
          exact mul_dvd_mul hX1_eDiv hX1_f
        exact hprime_X1.not_unit (hsq (X 1) (he1 ▸ hsq_X1))
      have hX0_ndvd : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ X 1 * mvPolyToPowerSeries f₁) := by
        intro h
        rcases hprime_X0.dvd_or_dvd h with h0 | h0
        · rcases h0 with ⟨q, hq⟩
          have hc := congr_arg (coeff (Finsupp.single (1 : Fin 2) 1)) hq
          rw [coeff_X_eq, if_pos rfl, mul_comm, coeff_mul_X_eq] at hc
          have hnot : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single 1 1) := by
            intro hle; have := hle 0; simp at this
          simp [hnot] at hc
        · exact hf₁_ndX0 h0
      rw [mul_assoc]
      exact hsq_mul_prime hprime_X0 (hsq_mul_prime hprime_X1 hf₁_sq hf₁_ndX1) hX0_ndvd
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, mul_one]
      exact hsq_mul_prime hprime_X0 hf₁_sq hf₁_ndX0
  -- 8. Check invariance of `eDivPoly true eX1' * f₁` under `(A_new, B_new)`.
  have hinv_f : mvPolyToPowerSeries f ∣
      mvPolyToPowerSeries A * psDeriv 1 (mvPolyToPowerSeries f) -
      mvPolyToPowerSeries B * psDeriv 0 (mvPolyToPowerSeries f) := by
    have hmul : mvPolyToPowerSeries (eDivPoly eX0 eX1 * f) =
        mvPolyToPowerSeries (eDivPoly eX0 eX1) * mvPolyToPowerSeries f :=
      map_mul mvPolyToPSAlgHom _ _
    rw [hmul] at hinv
    rcases hinv with ⟨Q, hQ⟩
    have hleib : mvPolyToPowerSeries A *
          psDeriv 1 (mvPolyToPowerSeries (eDivPoly eX0 eX1) * mvPolyToPowerSeries f) -
        mvPolyToPowerSeries B *
          psDeriv 0 (mvPolyToPowerSeries (eDivPoly eX0 eX1) * mvPolyToPowerSeries f) =
        mvPolyToPowerSeries (eDivPoly eX0 eX1) *
          (mvPolyToPowerSeries A * psDeriv 1 (mvPolyToPowerSeries f) -
           mvPolyToPowerSeries B * psDeriv 0 (mvPolyToPowerSeries f)) +
        mvPolyToPowerSeries f *
          (mvPolyToPowerSeries A * psDeriv 1 (mvPolyToPowerSeries (eDivPoly eX0 eX1)) -
           mvPolyToPowerSeries B * psDeriv 0 (mvPolyToPowerSeries (eDivPoly eX0 eX1))) := by
      rw [psDeriv_mul, psDeriv_mul]; ring
    rw [hleib] at hQ
    have hdvd_prod : mvPolyToPowerSeries f ∣
        mvPolyToPowerSeries (eDivPoly eX0 eX1) *
          (mvPolyToPowerSeries A * psDeriv 1 (mvPolyToPowerSeries f) -
           mvPolyToPowerSeries B * psDeriv 0 (mvPolyToPowerSeries f)) :=
      ⟨mvPolyToPowerSeries (eDivPoly eX0 eX1) * Q -
        (mvPolyToPowerSeries A * psDeriv 1 (mvPolyToPowerSeries (eDivPoly eX0 eX1)) -
         mvPolyToPowerSeries B * psDeriv 0 (mvPolyToPowerSeries (eDivPoly eX0 eX1))),
       by linear_combination hQ⟩
    -- Cancel `eDivPoly eX0 eX1` (coprime to `f` since `eDivPoly * f` is squarefree).
    rw [mvPolyToPowerSeries_eDivPoly] at hdvd_prod
    have hcancel_X0 : ∀ {g : MvPowerSeries (Fin 2) ℂ},
        mvPolyToPowerSeries f ∣ X 0 * g → mvPolyToPowerSeries f ∣ g := fun {g} hd ↦
      dvd_of_dvd_X0_pow_mul (k := 1) hf_ndX0 (by simpa using hd)
    have hcancel_X1 : eX1 = true → ∀ {g : MvPowerSeries (Fin 2) ℂ},
        mvPolyToPowerSeries f ∣ X 1 * g → mvPolyToPowerSeries f ∣ g := by
      intro he1 g hd
      have hf_ndX1 : ¬ ((X 1 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f) := by
        intro h1
        have hX1_eDiv : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣
            mvPolyToPowerSeries (eDivPoly eX0 true) := by
          rw [mvPolyToPowerSeries_eDivPoly]; cases eX0 <;> simp
        have hsq_X1 : X 1 * X 1 ∣ mvPolyToPowerSeries (eDivPoly eX0 true * f) := by
          rw [show mvPolyToPowerSeries (eDivPoly eX0 true * f) =
            mvPolyToPowerSeries (eDivPoly eX0 true) * mvPolyToPowerSeries f from
            map_mul mvPolyToPSAlgHom _ _]
          exact mul_dvd_mul hX1_eDiv h1
        have hX1_nu : ¬ IsUnit (X 1 : MvPowerSeries (Fin 2) ℂ) := fun hu ↦
          (one_ne_zero (α := ℂ)) (by have := isUnit_iff_ne_zero.mp (hu.map constantCoeff); simp at this)
        exact hX1_nu (hsq (X 1) (he1 ▸ hsq_X1))
      have hd_sw : swapXY (mvPolyToPowerSeries f) ∣ X 0 * swapXY g := by
        rcases hd with ⟨q, hq⟩
        exact ⟨swapXY q, by rw [← swapXY_mul, ← hq, swapXY_mul, swapXY_X1]⟩
      have hsw_nd : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY (mvPolyToPowerSeries f)) :=
        fun h ↦ hf_ndX1 ((X0_dvd_swapXY_iff _).mp h)
      have hres := dvd_of_dvd_X0_pow_mul (k := 1) hsw_nd (by simpa using hd_sw)
      rcases hres with ⟨q, hq⟩
      exact ⟨swapXY q, by rw [← swapXY_swapXY g, hq, swapXY_mul, swapXY_swapXY]⟩
    cases eX0 <;> cases eX1
    · simpa using hdvd_prod
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hdvd_prod
      exact hcancel_X1 rfl hdvd_prod
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hdvd_prod
      exact hcancel_X0 hdvd_prod
    · simp only [↓reduceIte, mul_assoc] at hdvd_prod
      exact hcancel_X1 rfl (hcancel_X0 hdvd_prod)
  have hinv_f₁ : mvPolyToPowerSeries f₁ ∣
      mvPolyToPowerSeries A_new * psDeriv 1 (mvPolyToPowerSeries f₁) -
      mvPolyToPowerSeries B_new * psDeriv 0 (mvPolyToPowerSeries f₁) := by
    rw [hAnew_ps, hBnew_ps]
    exact blowXC_strictTransform_invariance c hA₁_ps hB₁_ps hf₁_ps hf₁_ndX0 hinv_f
  have hinv_new : mvPolyToPowerSeries (eDivPoly true eX1' * f₁) ∣
      mvPolyToPowerSeries A_new *
        psDeriv 1 (mvPolyToPowerSeries (eDivPoly true eX1' * f₁)) -
      mvPolyToPowerSeries B_new *
        psDeriv 0 (mvPolyToPowerSeries (eDivPoly true eX1' * f₁)) := by
    -- Helper: if `g ∣ A g_y - B g_x` and `h ∣ A h_y - B h_x` and `g, h` are coprime,
    -- actually even simpler: `A (g h)_y - B (g h)_x = g (A h_y - B h_x) + h (A g_y - B g_x)`,
    -- so `g * h ∣ A (g h)_y - B (g h)_x` ALWAYS holds!
    have hinv_mul : ∀ {g h : MvPowerSeries (Fin 2) ℂ},
        g ∣ (mvPolyToPowerSeries A_new * psDeriv 1 g -
             mvPolyToPowerSeries B_new * psDeriv 0 g) →
        h ∣ (mvPolyToPowerSeries A_new * psDeriv 1 h -
             mvPolyToPowerSeries B_new * psDeriv 0 h) →
        g * h ∣ (mvPolyToPowerSeries A_new * psDeriv 1 (g * h) -
                 mvPolyToPowerSeries B_new * psDeriv 0 (g * h)) := by
      intro g h ⟨qg, hqg⟩ ⟨qh, hqh⟩
      refine ⟨qg + qh, ?_⟩
      rw [psDeriv_mul, psDeriv_mul]
      linear_combination h * hqg + g * hqh
    have hinv_X0 : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣
        (mvPolyToPowerSeries A_new * psDeriv 1 (X 0) -
         mvPolyToPowerSeries B_new * psDeriv 0 (X 0)) := by
      rw [psDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_sub, hBnew_ps]
      exact ⟨-(mvPolyToPowerSeries B₁ * psDeriv 0 (X 0)), by ring⟩
    have hmul : mvPolyToPowerSeries (eDivPoly true eX1' * f₁) =
        mvPolyToPowerSeries (eDivPoly true eX1') * mvPolyToPowerSeries f₁ :=
      map_mul mvPolyToPSAlgHom _ _
    rw [hmul, mvPolyToPowerSeries_eDivPoly]
    by_cases h1 : eX1' = true
    · simp only [h1, ↓reduceIte]
      have hinv_X1 : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣
          (mvPolyToPowerSeries A_new * psDeriv 1 (X 1) -
           mvPolyToPowerSeries B_new * psDeriv 0 (X 1)) := by
        rcases heX1'_new h1 with ⟨Q, hQ⟩
        rw [psDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, sub_zero]
        have hA_dvd : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries A_new := by
          refine ⟨mvPolyToPowerSeries Q, ?_⟩
          rw [hQ]; change mvPolyToPSAlgHom (MvPolynomial.X 1 * Q) = _
          rw [map_mul]; rw [mvPolyToPSAlgHom_X]; rfl
        exact dvd_mul_of_dvd_left hA_dvd _
      exact hinv_mul (hinv_mul hinv_X0 hinv_X1) hinv_f₁
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, mul_one]
      exact hinv_mul hinv_X0 hinv_f₁
  -- 9. Compute new residue `ρ₁ := ρ * aeval ![x, y₁] uE / x ^ (ν + 1 - (eDivDeg eX0 eX1 + r))`!
  set k_exp : ℕ := ν + 1 - (eDivDeg eX0 eX1 + r)
  set ρ₁ : K := ρ * MvPolynomial.aeval ![x, y₁] uE / x ^ k_exp
  have hpow_id : x ^ (eDivDeg eX0 eX1 + r) * x ^ k_exp = x ^ (ν + 1) := by
    rw [← pow_add, Nat.add_sub_of_le hr_tot_le]
  have hprod_blow : polyBlowXC c (eDivPoly eX0 eX1 * f) =
      MvPolynomial.X 0 ^ (eDivDeg eX0 eX1 + r) * uE *
        ((if eX1' then MvPolynomial.X 1 else 1) * f₁) := by
    rw [map_mul, huE_poly, hf₁_poly, pow_add]; ring
  have hpd1_ev : x * MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 1 f) =
      x ^ (eDivDeg eX0 eX1 + r) * MvPolynomial.aeval ![x, y₁] uE *
        MvPolynomial.aeval ![x, y₁]
          ((if eX1' then MvPolynomial.X 1 else 1) * MvPolynomial.pderiv 1 f₁) := by
    have hL : MvPolynomial.aeval ![x, y₁]
        (MvPolynomial.pderiv 1 (polyBlowXC c (eDivPoly eX0 eX1 * f))) =
        x * MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 1 f) := by
      rw [pderiv1_polyBlowXC, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, hev_comp]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hfev, zero_mul, add_zero]
    have hR : MvPolynomial.aeval ![x, y₁]
        (MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ (eDivDeg eX0 eX1 + r) * uE *
          ((if eX1' then MvPolynomial.X 1 else 1) * f₁))) =
        x ^ (eDivDeg eX0 eX1 + r) * MvPolynomial.aeval ![x, y₁] uE *
          MvPolynomial.aeval ![x, y₁]
            ((if eX1' then MvPolynomial.X 1 else 1) * MvPolynomial.pderiv 1 f₁) := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_pow,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, hf₁_ev, mul_zero, zero_mul, add_zero]
    rw [← hL, hprod_blow, hR]
  have hpd0_ev : MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 0 f) +
        (algebraMap ℂ K c + y₁) *
          MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 1 f) =
      x ^ (eDivDeg eX0 eX1 + r) * MvPolynomial.aeval ![x, y₁] uE *
        MvPolynomial.aeval ![x, y₁]
          ((if eX1' then MvPolynomial.X 1 else 1) * MvPolynomial.pderiv 0 f₁) := by
    have hL : MvPolynomial.aeval ![x, y₁]
        (MvPolynomial.pderiv 0 (polyBlowXC c (eDivPoly eX0 eX1 * f))) =
        MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 0 f) +
          (algebraMap ℂ K c + y₁) *
            MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 1 f) := by
      rw [pderiv0_polyBlowXC, map_add (MvPolynomial.aeval ![x, y₁]), hev_comp,
        map_mul (MvPolynomial.aeval ![x, y₁]), map_add (MvPolynomial.aeval ![x, y₁]),
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, hev_comp]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hfev, zero_mul, add_zero]
    have hR : MvPolynomial.aeval ![x, y₁]
        (MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ (eDivDeg eX0 eX1 + r) * uE *
          ((if eX1' then MvPolynomial.X 1 else 1) * f₁))) =
        x ^ (eDivDeg eX0 eX1 + r) * MvPolynomial.aeval ![x, y₁] uE *
          MvPolynomial.aeval ![x, y₁]
            ((if eX1' then MvPolynomial.X 1 else 1) * MvPolynomial.pderiv 0 f₁) := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_pow,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, hf₁_ev, mul_zero, zero_mul, add_zero]
    rw [← hL, hprod_blow, hR]
  have hB_ev : MvPolynomial.aeval ![x, y] B = x ^ ν * MvPolynomial.aeval ![x, y₁] B₁ := by
    rw [← hev_comp B, hB₁_poly, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero]
  have hA_ev : MvPolynomial.aeval ![x, y] A = x ^ ν * MvPolynomial.aeval ![x, y₁] A₁ := by
    rw [← hev_comp A, hA₁_poly, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero]
  have hρB_new : MvPolynomial.aeval ![x, y₁] B_new =
      ρ₁ * MvPolynomial.aeval ![x, y₁] (eDivPoly true eX1' * MvPolynomial.pderiv 1 f₁) := by
    have h1 : x ^ (ν + 1) * MvPolynomial.aeval ![x, y₁] B₁ =
        ρ * (x ^ (eDivDeg eX0 eX1 + r) * MvPolynomial.aeval ![x, y₁] uE *
          MvPolynomial.aeval ![x, y₁]
            ((if eX1' then MvPolynomial.X 1 else 1) * MvPolynomial.pderiv 1 f₁)) := by
      rw [← hpd1_ev, ← mul_assoc, mul_comm ρ x, mul_assoc, ← hρB, hB_ev, pow_succ]; ring
    dsimp only [B_new, eDivPoly, ρ₁]
    simp only [↓reduceIte, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    have hxpow_ne : x ^ k_exp ≠ 0 := pow_ne_zero k_exp hx0
    have hxrt_ne : x ^ (eDivDeg eX0 eX1 + r) ≠ 0 := pow_ne_zero _ hx0
    have hgoal : x * MvPolynomial.aeval ![x, y₁] B₁ * x ^ k_exp =
        ρ * MvPolynomial.aeval ![x, y₁] uE *
          (x * MvPolynomial.aeval ![x, y₁] (if eX1' then (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) else 1) *
            MvPolynomial.aeval ![x, y₁] (MvPolynomial.pderiv 1 f₁)) := by
      apply mul_left_cancel₀ hxrt_ne
      calc x ^ (eDivDeg eX0 eX1 + r) * (x * MvPolynomial.aeval ![x, y₁] B₁ * x ^ k_exp)
          = x * (x ^ (eDivDeg eX0 eX1 + r) * x ^ k_exp * MvPolynomial.aeval ![x, y₁] B₁) := by ring
        _ = x * (x ^ (ν + 1) * MvPolynomial.aeval ![x, y₁] B₁) := by rw [hpow_id]
        _ = x * (ρ * (x ^ (eDivDeg eX0 eX1 + r) * MvPolynomial.aeval ![x, y₁] uE *
              MvPolynomial.aeval ![x, y₁]
                ((if eX1' then MvPolynomial.X 1 else 1) * MvPolynomial.pderiv 1 f₁))) := by rw [h1]
        _ = x ^ (eDivDeg eX0 eX1 + r) * (ρ * MvPolynomial.aeval ![x, y₁] uE *
              (x * MvPolynomial.aeval ![x, y₁] (if eX1' then (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) else 1) *
                MvPolynomial.aeval ![x, y₁] (MvPolynomial.pderiv 1 f₁))) := by
              rw [map_mul]; ring
    rw [div_mul_eq_mul_div, eq_div_iff hxpow_ne]; exact hgoal
  have hρA_new : MvPolynomial.aeval ![x, y₁] A_new =
      ρ₁ * MvPolynomial.aeval ![x, y₁] (eDivPoly true eX1' * MvPolynomial.pderiv 0 f₁) := by
    have h1 : x ^ ν * MvPolynomial.aeval ![x, y₁] A_new =
        ρ * (x ^ (eDivDeg eX0 eX1 + r) * MvPolynomial.aeval ![x, y₁] uE *
          MvPolynomial.aeval ![x, y₁]
            ((if eX1' then MvPolynomial.X 1 else 1) * MvPolynomial.pderiv 0 f₁)) := by
      rw [← hpd0_ev]
      dsimp only [A_new]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_one]
      calc x ^ ν * (MvPolynomial.aeval ![x, y₁] A₁ +
              (algebraMap ℂ K c + y₁) * MvPolynomial.aeval ![x, y₁] B₁)
          = x ^ ν * MvPolynomial.aeval ![x, y₁] A₁ +
              (algebraMap ℂ K c + y₁) * (x ^ ν * MvPolynomial.aeval ![x, y₁] B₁) := by ring
        _ = MvPolynomial.aeval ![x, y] A +
              (algebraMap ℂ K c + y₁) * MvPolynomial.aeval ![x, y] B := by rw [← hA_ev, ← hB_ev]
        _ = ρ * (MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1) *
                MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 0 f) +
              (algebraMap ℂ K c + y₁) *
                (MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1) *
                  MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 f))) := by
              rw [hρA, hρB]; simp only [map_mul]; ring
    dsimp only [eDivPoly, ρ₁]
    simp only [↓reduceIte, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    have hxpow_ne : x ^ k_exp ≠ 0 := pow_ne_zero k_exp hx0
    have hxrt_ne : x ^ (eDivDeg eX0 eX1 + r) ≠ 0 := pow_ne_zero _ hx0
    have hgoal : MvPolynomial.aeval ![x, y₁] A_new * x ^ k_exp =
        ρ * MvPolynomial.aeval ![x, y₁] uE *
          (x * MvPolynomial.aeval ![x, y₁] (if eX1' then (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) else 1) *
            MvPolynomial.aeval ![x, y₁] (MvPolynomial.pderiv 0 f₁)) := by
      apply mul_left_cancel₀ hxrt_ne
      calc x ^ (eDivDeg eX0 eX1 + r) * (MvPolynomial.aeval ![x, y₁] A_new * x ^ k_exp)
          = x ^ (eDivDeg eX0 eX1 + r) * x ^ k_exp * MvPolynomial.aeval ![x, y₁] A_new := by ring
        _ = x ^ (ν + 1) * MvPolynomial.aeval ![x, y₁] A_new := by rw [hpow_id]
        _ = x * (x ^ ν * MvPolynomial.aeval ![x, y₁] A_new) := by rw [pow_succ]; ring
        _ = x * (ρ * (x ^ (eDivDeg eX0 eX1 + r) * MvPolynomial.aeval ![x, y₁] uE *
              MvPolynomial.aeval ![x, y₁]
                ((if eX1' then MvPolynomial.X 1 else 1) * MvPolynomial.pderiv 0 f₁))) := by rw [h1]
        _ = x ^ (eDivDeg eX0 eX1 + r) * (ρ * MvPolynomial.aeval ![x, y₁] uE *
              (x * MvPolynomial.aeval ![x, y₁] (if eX1' then (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) else 1) *
                MvPolynomial.aeval ![x, y₁] (MvPolynomial.pderiv 0 f₁))) := by
              rw [map_mul]; ring
    rw [div_mul_eq_mul_div, eq_div_iff hxpow_ne]; exact hgoal
  have hρ_back : ρ₁ ∈ V → ρ ∈ V := by
    intro hρ1
    have hrec : ρ = (MvPolynomial.aeval ![x, y₁] uE)⁻¹ * x ^ k_exp * ρ₁ := by
      dsimp only [ρ₁]
      field_simp [huE_inv.1, pow_ne_zero k_exp hx0]
    rw [hrec]
    exact V.toSubring.mul_mem (V.toSubring.mul_mem huE_inv.2 (V.toSubring.pow_mem hx.1 k_exp)) hρ1
  exact ⟨A_new, B_new, f₁, r, ρ₁, hf_ord, hf₁_poly, hnd_new, ⟨B₁, rfl⟩, heX1'_new,
    hsq_new, hf₁_ndX0, hf₁_ev, hinv_new, hρA_new, hρB_new, hρ_back⟩

/-! ## 5. Main Local Valuation-Ring Induction (`residue_mem_valuationSubring`) -/

/-- **Local Valuation-Ring Membership for Poincaré Residues**:
Let `V` be a valuation subring of a `ℂ`-algebra field `K` with complex residue field, and let
`(x, y)` be nonzero elements of `m_V` on a reduced invariant curve `f(x, y) = 0` of a
non-dicritical germ `(A, B)` (with optional coordinate divisor mask `eDivPoly eX0 eX1`).
If `ρ ∈ K` is the Poincaré residue (`A(x,y) = ρ (E_div f_x)(x,y)` and
`B(x,y) = ρ (E_div f_y)(x,y)`), then `ρ ∈ V`. -/
theorem residue_mem_valuationSubring {K : Type*} [Field K] [Algebra ℂ K]
    {V : ValuationSubring K}
    (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ V)
    (hres : ∀ z ∈ V, ∃ c : ℂ, InMaxIdeal V (z - algebraMap ℂ K c)) :
    ∀ m : ℕ, 1 ≤ m →
      ∀ (x y ρ : K) (A B f : MvPolynomial (Fin 2) ℂ) (eX0 eX1 : Bool),
        InMaxIdeal V x → InMaxIdeal V y → x ≠ 0 → (eX1 = true → y ≠ 0) →
        IsNonDicriticalGerm (mvPolyToPowerSeries A) (mvPolyToPowerSeries B) →
        (eX0 = true → MvPolynomial.X 0 ∣ B) →
        (eX1 = true → MvPolynomial.X 1 ∣ A) →
        Squarefree (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f)) →
        ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f) →
        yOrder (mvPolyToPowerSeries f) = m →
        MvPolynomial.aeval ![x, y] f = 0 →
        mvPolyToPowerSeries (eDivPoly eX0 eX1 * f) ∣
          mvPolyToPowerSeries A * psDeriv 1 (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f)) -
          mvPolyToPowerSeries B * psDeriv 0 (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f)) →
        MvPolynomial.aeval ![x, y] A =
          ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 0 f) →
        MvPolynomial.aeval ![x, y] B =
          ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 1 f) →
        ρ ∈ V := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro hm
    -- Base case `m = 1` vs Inductive case `m ≥ 2`.
    by_cases hm1 : m = 1
    · subst hm1
      -- First prove the `eX1 = false` base case directly.
      have hbase_false :
          ∀ (x y ρ : K) (A B f : MvPolynomial (Fin 2) ℂ) (eX0 : Bool),
            InMaxIdeal V x → InMaxIdeal V y → x ≠ 0 →
            (eX0 = true → MvPolynomial.X 0 ∣ B) →
            ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f) →
            yOrder (mvPolyToPowerSeries f) = 1 →
            MvPolynomial.aeval ![x, y] B =
              ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 false * MvPolynomial.pderiv 1 f) →
            ρ ∈ V := by
        intro x y ρ A B f eX0 hx hy hx0 heX0 hf_ndX0 hm_eq hρB
        have hreg : IsYRegular (mvPolyToPowerSeries f) 1 :=
          hm_eq ▸ isYRegular_yOrder hf_ndX0
        have hpd1_ne : (MvPolynomial.pderiv 1 f).coeff 0 ≠ 0 := by
          have h1 : coeff 0 (psDeriv 1 (mvPolyToPowerSeries f)) =
              coeff (Finsupp.single 1 1) (mvPolyToPowerSeries f) := by
            rw [coeff_psDeriv]; simp
          rw [psDeriv_mvPolyToPowerSeries] at h1
          exact h1.symm ▸ isYRegular_coeff_ne hreg
        have hpd1_inv := aeval_inv_mem_of_coeff_zero_ne_zero hC hx hy hpd1_ne
        cases eX0
        · simp only [eDivPoly, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at hρB
          have hρ_eq : ρ = MvPolynomial.aeval ![x, y] B *
              (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 f))⁻¹ := by
            rw [hρB, mul_inv_cancel_right₀ hpd1_inv.1]
          rw [hρ_eq]
          exact V.toSubring.mul_mem (aeval_mem_and_sub_coeff_zero_inMaxIdeal hC hx hy B).1 hpd1_inv.2
        · rcases heX0 rfl with ⟨B₀, hB₀⟩
          simp only [eDivPoly, ↓reduceIte, Bool.false_eq_true, mul_one, map_mul,
            MvPolynomial.aeval_X, Matrix.cons_val_zero] at hρB
          rw [hB₀, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hρB
          have hB0_eq : MvPolynomial.aeval ![x, y] B₀ =
              ρ * MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 f) :=
            mul_left_cancel₀ hx0 (by linear_combination hρB)
          have hρ_eq : ρ = MvPolynomial.aeval ![x, y] B₀ *
              (MvPolynomial.aeval ![x, y] (MvPolynomial.pderiv 1 f))⁻¹ := by
            rw [hB0_eq, mul_inv_cancel_right₀ hpd1_inv.1]
          rw [hρ_eq]
          exact V.toSubring.mul_mem (aeval_mem_and_sub_coeff_zero_inMaxIdeal hC hx hy B₀).1 hpd1_inv.2
      -- Now handle `eX1 = true` by strong induction on `a = psOrder1D φ`.
      have hcase_true :
          ∀ a : ℕ,
          ∀ (x y ρ : K) (A B f : MvPolynomial (Fin 2) ℂ) (eX0 : Bool)
            (u : MvPowerSeries (Fin 2) ℂ) (φ : PowerSeries ℂ),
            InMaxIdeal V x → InMaxIdeal V y → x ≠ 0 → y ≠ 0 →
            IsNonDicriticalGerm (mvPolyToPowerSeries A) (mvPolyToPowerSeries B) →
            (eX0 = true → MvPolynomial.X 0 ∣ B) →
            (MvPolynomial.X 1 ∣ A) →
            Squarefree (mvPolyToPowerSeries (eDivPoly eX0 true * f)) →
            ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f) →
            yOrder (mvPolyToPowerSeries f) = 1 →
            MvPolynomial.aeval ![x, y] f = 0 →
            mvPolyToPowerSeries (eDivPoly eX0 true * f) ∣
              mvPolyToPowerSeries A *
                psDeriv 1 (mvPolyToPowerSeries (eDivPoly eX0 true * f)) -
              mvPolyToPowerSeries B *
                psDeriv 0 (mvPolyToPowerSeries (eDivPoly eX0 true * f)) →
            MvPolynomial.aeval ![x, y] A =
              ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 true * MvPolynomial.pderiv 0 f) →
            MvPolynomial.aeval ![x, y] B =
              ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 true * MvPolynomial.pderiv 1 f) →
            constantCoeff u ≠ 0 → PowerSeries.constantCoeff φ = 0 →
            mvPolyToPowerSeries f = u * (X 1 - embedX0 φ) →
            φ ≠ 0 → psOrder1D φ = a → ρ ∈ V := by
        intro a
        induction a using Nat.strong_induction_on with
        | _ a iha =>
          intro x y ρ A B f eX0 u φ hx hy hx0 hy0 hnd heX0 heX1 hsq hf_ndX0 hm_eq hfev
            hinv hρA hρB hu0 hφ0 hfw hφ_ne ha_eq
          have hreg : IsYRegular (mvPolyToPowerSeries f) 1 :=
            hm_eq ▸ isYRegular_yOrder hf_ndX0
          have hyx_mem : y / x ∈ V := by
            by_contra hnot
            have hxy_max : InMaxIdeal V (x / y) := by
              have h := inMaxIdeal_inv_of_not_mem hnot
              rwa [inv_div] at h
            have hlt := psOrder_lt_yOrder_of_x_div_y_inMaxIdeal hC hy hy0 hxy_max hreg hfev
            have hcc0 : coeff 0 (mvPolyToPowerSeries f) = 0 := by
              simpa using isYRegular_coeff_zero hreg (j := 0) (by omega)
            have hord := hasOrder_psOrder (f := mvPolyToPowerSeries f) (fun h0 ↦ isYRegular_coeff_ne hreg (by rw [h0, map_zero]))
            have hge1 : 1 ≤ psOrder (mvPolyToPowerSeries f) := by
              by_contra h0; have hz : psOrder (mvPolyToPowerSeries f) = 0 := by omega
              obtain ⟨e, he, hc⟩ := hord.2
              have he0 : e = 0 := by
                ext i; fin_cases i <;> unfold totalDeg at he <;> simp <;> omega
              rw [he0] at hc; exact hc hcc0
            omega
          obtain ⟨c, hy1_max⟩ := hres (y / x) hyx_mem
          obtain ⟨A_new, B_new, f₁, r, ρ₁, hf_ord, hf₁_poly, hnd_new, heX0_new, heX1_new,
            hsq_new, hf₁_ndX0, hf₁_ev, hinv_new, hρA_new, hρB_new, hρ_back⟩ :=
            chart1_blowup_step hC hx hy hx0 c hy1_max hnd heX0 (fun _ ↦ heX1)
              hsq hf_ndX0 hfev hinv hρA hρB
          apply hρ_back
          have hr_eq1 : r = 1 := by
            have hle : r ≤ 1 := by
              have h := psOrder_le_yOrder hf_ndX0
              rw [hasOrder_unique hf_ord (hasOrder_psOrder (f := mvPolyToPowerSeries f)
                (fun h0 ↦ isYRegular_coeff_ne hreg (by rw [h0, map_zero])))]
              omega
            have hge : 1 ≤ r := by
              by_contra h0
              have hr0 : r = 0 := by omega
              obtain ⟨e, he, hc⟩ := hf_ord.2
              have he0 : e = 0 := by
                ext i; fin_cases i <;> unfold totalDeg at he <;> simp <;> omega
              rw [he0] at hc
              exact hc (by simpa using isYRegular_coeff_zero hreg (j := 0) (by omega))
            omega
          have hm1_eq : yOrder (mvPolyToPowerSeries f₁) = 1 := by
            have hcc0 : constantCoeff (mvPolyToPowerSeries f₁) = 0 := by
              by_contra hne
              have hinv1 := aeval_inv_mem_of_coeff_zero_ne_zero hC hx hy1_max
                (show f₁.coeff 0 ≠ 0 from hne)
              exact hinv1.1 hf₁_ev
            have hge1 : 1 ≤ yOrder (mvPolyToPowerSeries f₁) :=
              yOrder_pos_of_constantCoeff_zero hf₁_ndX0 hcc0
            have hf₁_ps : subst (blowXC c) (mvPolyToPowerSeries f) =
                X 0 ^ r * mvPolyToPowerSeries f₁ := by
              rw [← mvPolyToPowerSeries_polyBlowXC, hf₁_poly]
              change mvPolyToPSAlgHom (MvPolynomial.X 0 ^ r * f₁) = _
              rw [map_mul, map_pow]
              rw [mvPolyToPSAlgHom_X]; rfl
            have hrm := (yOrder_blowXC_eq_rootMultiplicity c hf_ord hf₁_ps).2.2
            have hle_deg : (MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X]
                (homogPart r (mvPolyToPowerSeries f))).rootMultiplicity c ≤ r :=
              (rootMultiplicity_le_natDegree_s3 _ _).trans
                (natDegree_eval₂_homogPart_le r (mvPolyToPowerSeries f))
            omega
          by_cases hc : c = 0
          · -- `c = 0`: `eX1' = true`, and `φ = X * φ₁` drops `psOrder1D` by 1!
            subst hc
            simp only [decide_true, Bool.and_true] at hsq_new heX1_new hinv_new hρA_new hρB_new
            have ha_pos : 1 ≤ a := by
              rw [← ha_eq]; by_contra h0
              have h0' : psOrder1D φ = 0 := by omega
              have hc0 := coeff_psOrder1D_ne_zero hφ_ne
              rw [h0', PowerSeries.coeff_zero_eq_constantCoeff] at hc0
              exact hc0 hφ0
            let φ₁ : PowerSeries ℂ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) φ
            have hφ_eq : φ = PowerSeries.X * φ₁ := by
              ext n
              rcases n with _ | n
              · simp [PowerSeries.coeff_zero_eq_constantCoeff, hφ0]
              · simp [PowerSeries.coeff_succ_X_mul, φ₁]
            have hφ1_ne : φ₁ ≠ 0 := fun h0 ↦ hφ_ne (by rw [hφ_eq, h0, mul_zero])
            have ha1 : psOrder1D φ₁ = a - 1 := by
              have h := psOrder1D_X_pow_mul 1 hφ1_ne
              rw [pow_one, ← hφ_eq, ha_eq] at h; omega
            have hsub_fw : subst (blowXC 0) (mvPolyToPowerSeries f) =
                X 0 * (subst (blowXC 0) u * (X 1 - embedX0 φ₁)) := by
              rw [hfw, subst_blowXC_mul, subst_blowXC_sub, subst_blowXC_X1,
                subst_blowXC_embedX0, hφ_eq, embedX0_mul, embedX0_X]
              simp only [map_zero, zero_add]; ring
            have hf₁_ps : subst (blowXC 0) (mvPolyToPowerSeries f) =
                X 0 * mvPolyToPowerSeries f₁ := by
              rw [← mvPolyToPowerSeries_polyBlowXC, hf₁_poly, hr_eq1, pow_one]
              change mvPolyToPSAlgHom (MvPolynomial.X 0 * f₁) = _
              rw [map_mul]; rw [mvPolyToPSAlgHom_X]; rfl
            have hX0_ne : (X 0 : MvPowerSeries (Fin 2) ℂ) ≠ 0 := fun h0 ↦
              (one_ne_zero (α := ℂ)) (by simpa using congr_arg (coeff (Finsupp.single (0 : Fin 2) 1)) h0)
            have hf₁_w : mvPolyToPowerSeries f₁ = subst (blowXC 0) u * (X 1 - embedX0 φ₁) :=
              mul_left_cancel₀ hX0_ne (hf₁_ps.symm.trans hsub_fw)
            have hu1_ne : constantCoeff (subst (blowXC 0) u) ≠ 0 := by
              have hcc : constantCoeff (subst (blowXC 0) u) = constantCoeff u := by
                rw [← coeff_zero_eq_constantCoeff, coeff_subst (hasSubst_blowXC 0),
                  finsum_eq_single _ (0 : Fin 2 →₀ ℕ)]
                · simp [coeff_zero_eq_constantCoeff]
                · intro d hd
                  have hpos : 0 < d 0 ∨ 0 < d 1 := by
                    by_contra h0; push Not at h0
                    exact hd (by ext i; fin_cases i <;> simp <;> omega)
                  have hcc0 : coeff 0 (d.prod fun s m ↦ (blowXC 0 s) ^ m) = 0 := by
                    rw [coeff_zero_eq_constantCoeff, Finsupp.prod, map_prod]
                    rcases hpos with h0 | h1
                    · exact Finset.prod_eq_zero (i := (0 : Fin 2))
                        (Finsupp.mem_support_iff.mpr (by omega))
                        (by simp [blowXC, map_pow, zero_pow (by omega : d 0 ≠ 0)])
                    · exact Finset.prod_eq_zero (i := (1 : Fin 2))
                        (Finsupp.mem_support_iff.mpr (by omega))
                        (by simp [blowXC, map_pow, map_mul, zero_pow (by omega : d 1 ≠ 0)])
                  rw [hcc0, smul_zero]
              rw [hcc]; exact hu0
            have hφ1_0 : PowerSeries.constantCoeff φ₁ = 0 := by
              have hcc : constantCoeff (mvPolyToPowerSeries f₁) = 0 := by
                by_contra hne
                exact (aeval_inv_mem_of_coeff_zero_ne_zero hC hx hy1_max
                  (show f₁.coeff 0 ≠ 0 from hne)).1 hf₁_ev
              rw [hf₁_w, map_mul, map_sub, constantCoeff_X, constantCoeff_embedX0, zero_sub] at hcc
              exact neg_eq_zero.mp ((mul_eq_zero.mp hcc).resolve_left hu1_ne)
            have hy1_ne : y / x - algebraMap ℂ K 0 ≠ 0 := by
              rw [map_zero, sub_zero]; exact div_ne_zero hy0 hx0
            exact iha (a - 1) (by omega) x (y / x - algebraMap ℂ K 0) ρ₁ A_new B_new f₁ true
              (subst (blowXC 0) u) φ₁ hx hy1_max hx0 hy1_ne hnd_new (fun _ ↦ heX0_new)
              (heX1_new trivial) hsq_new hf₁_ndX0 hm1_eq hf₁_ev hinv_new hρA_new hρB_new
              hu1_ne hφ1_0 hf₁_w hφ1_ne ha1
          · -- `c ≠ 0`: `eX1' = false`, immediately closed by `hbase_false`!
            have hf_flag : (true && decide (c = 0)) = false := by simp [hc]
            rw [hf_flag] at hρB_new
            exact hbase_false x (y / x - algebraMap ℂ K c) ρ₁ A_new B_new f₁ true
              hx hy1_max hx0 (fun _ ↦ heX0_new) hf₁_ndX0 hm1_eq hρB_new
      -- Combine `eX1 = false` and `eX1 = true` for `m = 1`.
      intro x y ρ A B f eX0 eX1 hx hy hx0 heX1_y hnd heX0 heX1 hsq hf_ndX0 hm_eq hfev
        hinv hρA hρB
      cases eX1
      · exact hbase_false x y ρ A B f eX0 hx hy hx0 heX0 hf_ndX0 hm_eq hρB
      · have hreg : IsYRegular (mvPolyToPowerSeries f) 1 :=
          hm_eq ▸ isYRegular_yOrder hf_ndX0
        obtain ⟨u, W, hW, hfw⟩ := weierstrass_preparation hreg
        have hu0 : constantCoeff (u : MvPowerSeries (Fin 2) ℂ) ≠ 0 :=
          isUnit_iff_ne_zero.mp (u.isUnit.map constantCoeff)
        set φ : PowerSeries ℂ := -(W.coeff 0)
        have hW_eq : W = Polynomial.X - Polynomial.C φ := by
          refine Polynomial.ext fun j ↦ ?_
          rcases j with _ | j
          · simp [φ]
          · rcases j with _ | j
            · rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero]
              have hlc := hW.1.leadingCoeff
              rw [Polynomial.leadingCoeff, hW.2.1] at hlc; exact hlc
            · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C_succ, sub_zero,
                if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hW.2.1]; omega)]
        have hφ0 : PowerSeries.constantCoeff φ = 0 := by
          simp [φ, hW.2.2 0 (by omega)]
        have hfw' : mvPolyToPowerSeries f = (u : MvPowerSeries (Fin 2) ℂ) * (X 1 - embedX0 φ) := by
          rw [hfw, hW_eq, polyToMvPS_X_sub_C]
        have hφ_ne : φ ≠ 0 := by
          intro h0
          have hX1_f : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f := by
            refine ⟨(u : MvPowerSeries (Fin 2) ℂ), ?_⟩
            rw [hfw', h0]
            have hem0 : embedX0 0 = 0 := by ext e; simp [coeff_embedX0]
            rw [hem0, sub_zero, mul_comm]
          have hX1_eDiv : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣
              mvPolyToPowerSeries (eDivPoly eX0 true) := by
            rw [mvPolyToPowerSeries_eDivPoly]; cases eX0 <;> simp
          have hsq_X1 : X 1 * X 1 ∣ mvPolyToPowerSeries (eDivPoly eX0 true * f) := by
            rw [show mvPolyToPowerSeries (eDivPoly eX0 true * f) =
              mvPolyToPowerSeries (eDivPoly eX0 true) * mvPolyToPowerSeries f from
              map_mul mvPolyToPSAlgHom _ _]
            exact mul_dvd_mul hX1_eDiv hX1_f
          have hX1_nu : ¬ IsUnit (X 1 : MvPowerSeries (Fin 2) ℂ) := fun hu ↦
            (one_ne_zero (α := ℂ)) (by have := isUnit_iff_ne_zero.mp (hu.map constantCoeff); simp at this)
          exact hX1_nu (hsq (X 1) hsq_X1)
        exact hcase_true (psOrder1D φ) x y ρ A B f eX0 (u : MvPowerSeries (Fin 2) ℂ) φ
          hx hy hx0 (heX1_y rfl) hnd heX0 (heX1 rfl) hsq hf_ndX0 hm_eq hfev hinv hρA hρB
          hu0 hφ0 hfw' hφ_ne rfl
    · -- Inductive case `m ≥ 2`: inner strong induction on `δ = psOrder1D (discPoly W m)`.
      have hm2 : 2 ≤ m := by omega
      have hdisc_ind :
          ∀ δ : ℕ,
          ∀ (x y ρ : K) (A B f : MvPolynomial (Fin 2) ℂ) (eX0 eX1 : Bool)
            (u : (MvPowerSeries (Fin 2) ℂ)ˣ) (W : Polynomial (PowerSeries ℂ)),
            InMaxIdeal V x → InMaxIdeal V y → x ≠ 0 → (eX1 = true → y ≠ 0) →
            IsNonDicriticalGerm (mvPolyToPowerSeries A) (mvPolyToPowerSeries B) →
            (eX0 = true → MvPolynomial.X 0 ∣ B) →
            (eX1 = true → MvPolynomial.X 1 ∣ A) →
            Squarefree (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f)) →
            ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f) →
            yOrder (mvPolyToPowerSeries f) = m →
            MvPolynomial.aeval ![x, y] f = 0 →
            mvPolyToPowerSeries (eDivPoly eX0 eX1 * f) ∣
              mvPolyToPowerSeries A *
                psDeriv 1 (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f)) -
              mvPolyToPowerSeries B *
                psDeriv 0 (mvPolyToPowerSeries (eDivPoly eX0 eX1 * f)) →
            MvPolynomial.aeval ![x, y] A =
              ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 0 f) →
            MvPolynomial.aeval ![x, y] B =
              ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 eX1 * MvPolynomial.pderiv 1 f) →
            IsWeierstrassPoly W m →
            mvPolyToPowerSeries f = (u : MvPowerSeries (Fin 2) ℂ) * polyToMvPS W →
            psOrder1D (discPoly W m) = δ → ρ ∈ V := by
        intro δ
        induction δ using Nat.strong_induction_on with
        | _ δ ihδ =>
          intro x y ρ A B f eX0 eX1 u W hx hy hx0 heX1_y hnd heX0 heX1 hsq hf_ndX0 hm_eq
            hfev hinv hρA hρB hW hfw hδ_eq
          have hreg : IsYRegular (mvPolyToPowerSeries f) m :=
            hm_eq ▸ isYRegular_yOrder hf_ndX0
          by_cases hyx : y / x ∈ V
          · -- Chart 1 (`y / x ∈ V`).
            obtain ⟨c, hy1_max⟩ := hres (y / x) hyx
            obtain ⟨A_new, B_new, f₁, r, ρ₁, hf_ord, hf₁_poly, hnd_new, heX0_new, heX1_new,
              hsq_new, hf₁_ndX0, hf₁_ev, hinv_new, hρA_new, hρB_new, hρ_back⟩ :=
              chart1_blowup_step hC hx hy hx0 c hy1_max hnd heX0 heX1
                hsq hf_ndX0 hfev hinv hρA hρB
            apply hρ_back
            set y₁ : K := y / x - algebraMap ℂ K c
            set eX1' : Bool := eX1 && decide (c = 0)
            have heX1'_y : eX1' = true → y₁ ≠ 0 := by
              intro h1
              have he1 : eX1 = true := (Bool.and_eq_true _ _).mp h1 |>.1
              have hc0 : c = 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp h1).2
              simp only [y₁, hc0, map_zero, sub_zero]
              exact div_ne_zero (heX1_y he1) hx0
            have hcc0 : constantCoeff (mvPolyToPowerSeries f₁) = 0 := by
              by_contra hne
              exact (aeval_inv_mem_of_coeff_zero_ne_zero hC hx hy1_max
                (show f₁.coeff 0 ≠ 0 from hne)).1 hf₁_ev
            set m₁ : ℕ := yOrder (mvPolyToPowerSeries f₁)
            have hm1_pos : 1 ≤ m₁ := yOrder_pos_of_constantCoeff_zero hf₁_ndX0 hcc0
            have hf₁_ps : subst (blowXC c) (mvPolyToPowerSeries f) =
                X 0 ^ r * mvPolyToPowerSeries f₁ := by
              rw [← mvPolyToPowerSeries_polyBlowXC, hf₁_poly]
              change mvPolyToPSAlgHom (MvPolynomial.X 0 ^ r * f₁) = _
              rw [map_mul, map_pow]
              rw [mvPolyToPSAlgHom_X]; rfl
            have hr_le_m : r ≤ m := by
              rw [hasOrder_unique hf_ord (hasOrder_psOrder (f := mvPolyToPowerSeries f)
                (fun h0 ↦ isYRegular_coeff_ne hreg (by rw [h0, map_zero]))), ← hm_eq]
              exact psOrder_le_yOrder hf_ndX0
            have hm1_le_r : m₁ ≤ r := by
              have hrm := yOrder_blowXC_eq_rootMultiplicity c hf_ord hf₁_ps
              exact hrm.2.2.le.trans ((rootMultiplicity_le_natDegree_s3 _ _).trans
                (natDegree_eval₂_homogPart_le r (mvPolyToPowerSeries f)))
            by_cases hlt : m₁ < m
            · exact ihm m₁ hlt hm1_pos x y₁ ρ₁ A_new B_new f₁ true eX1'
                hx hy1_max hx0 heX1'_y hnd_new (fun _ ↦ heX0_new) heX1_new
                hsq_new hf₁_ndX0 rfl hf₁_ev hinv_new hρA_new hρB_new
            · -- `m₁ = m`, so `r = m` and `discPoly_blowXC_scale` drops `δ` by `m * (m - 1)`!
              have hm1_eq : m₁ = m := by omega
              have hr_eq : r = m := by omega
              have hreg₁ : IsYRegular (mvPolyToPowerSeries f₁) m :=
                hm1_eq ▸ isYRegular_yOrder hf₁_ndX0
              obtain ⟨u₁, W₁, hW₁, hf₁w⟩ := weierstrass_preparation hreg₁
              -- Relate `W` and `W₁` via `subst_blowXC_polyToMvPS` and `eq_zero_of_weierstrass_dvd_of_yDeg_lt`!
              have hcomp_W : W.comp (Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                  Polynomial.C PowerSeries.X * Polynomial.X) =
                  Polynomial.C (PowerSeries.X ^ m) * W₁ := by
                set L : Polynomial (PowerSeries ℂ) :=
                  Polynomial.C (PowerSeries.C c * PowerSeries.X) +
                    Polynomial.C PowerSeries.X * Polynomial.X
                set Q : Polynomial (PowerSeries ℂ) := W.comp L
                have hL_deg : L.natDegree ≤ 1 := by
                  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                  · rw [Polynomial.natDegree_C]; omega
                  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
                have hL_c1 : L.coeff 1 = PowerSeries.X := by
                  simp [L, Polynomial.coeff_C]
                have hLpow_deg : ∀ j, (L ^ j).natDegree ≤ j := by
                  intro j
                  exact (Polynomial.natDegree_pow_le).trans (by
                    calc j * L.natDegree ≤ j * 1 := Nat.mul_le_mul_left j hL_deg
                      _ = j := mul_one j)
                have hLpow_top : ∀ j, (L ^ j).coeff j = PowerSeries.X ^ j := by
                  intro j
                  induction j with
                  | zero => simp
                  | succ k ih =>
                    rw [pow_succ, pow_succ, Polynomial.coeff_mul]
                    rw [Finset.sum_eq_single (k, 1)]
                    · rw [ih, hL_c1]
                    · intro p hp hne
                      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
                      by_cases hp1 : k < p.1
                      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hLpow_deg k) hp1),
                          zero_mul]
                      · have hp2 : 1 < p.2 := by
                          by_contra hle; exact hne (Prod.ext (by omega) (by omega))
                        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_deg hp2),
                          mul_zero]
                    · intro hnot
                      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal (a := (k, 1)).mpr rfl) hnot
                have hQ_coeff : ∀ j, m ≤ j →
                    Q.coeff j = if j = m then PowerSeries.X ^ m else 0 := by
                  intro j hj
                  have hW_sum : W = ∑ i ∈ Finset.range (m + 1),
                      Polynomial.C (W.coeff i) * Polynomial.X ^ i := by
                    refine Polynomial.ext fun i ↦ ?_
                    rw [Polynomial.finsetSum_coeff]
                    by_cases hi : i ≤ m
                    · rw [Finset.sum_eq_single i]
                      · simp
                      · intro b _ hne
                        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                          if_neg (Ne.symm hne), mul_zero]
                      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hW.2.1]; omega)]
                      symm; refine Finset.sum_eq_zero fun b hb ↦ ?_
                      rw [Finset.mem_range] at hb
                      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                        if_neg (by omega), mul_zero]
                  have hQ_sum : Q = ∑ i ∈ Finset.range (m + 1),
                      Polynomial.C (W.coeff i) * L ^ i := by
                    dsimp only [Q]; conv_lhs => rw [hW_sum]
                    rw [Polynomial.sum_comp]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
                  rw [hQ_sum, Polynomial.finsetSum_coeff]
                  by_cases hjm : j = m
                  · rw [hjm, if_pos rfl]
                    rw [Finset.sum_eq_single m]
                    · have hWm : W.coeff m = 1 := by
                        rw [← hW.2.1]; exact hW.1.leadingCoeff
                      rw [hWm, map_one, one_mul, hLpow_top m]
                    · intro i hi hne
                      rw [Finset.mem_range] at hi
                      rw [Polynomial.coeff_C_mul,
                        Polynomial.coeff_eq_zero_of_natDegree_lt
                          (lt_of_le_of_lt (hLpow_deg i) (by omega)), mul_zero]
                    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                  · rw [if_neg hjm]
                    refine Finset.sum_eq_zero fun i hi ↦ ?_
                    rw [Finset.mem_range] at hi
                    rw [Polynomial.coeff_C_mul,
                      Polynomial.coeff_eq_zero_of_natDegree_lt
                        (lt_of_le_of_lt (hLpow_deg i) (by omega)), mul_zero]
                have hdiff_deg : ∀ e : Fin 2 →₀ ℕ, m ≤ e 1 →
                    coeff e (polyToMvPS (Q - Polynomial.C (PowerSeries.X ^ m) * W₁)) = 0 := by
                  intro e he
                  rw [coeff_polyToMvPS, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                    hQ_coeff (e 1) he]
                  by_cases he1 : e 1 = m
                  · rw [if_pos he1, he1]
                    have hW1m : W₁.coeff m = 1 := by
                      rw [← hW₁.2.1]; exact hW₁.1.leadingCoeff
                    rw [hW1m, mul_one, sub_self, map_zero]
                  · rw [if_neg he1,
                      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hW₁.2.1]; omega),
                      mul_zero, sub_self, map_zero]
                have hdvd_diff : polyToMvPS W₁ ∣
                    polyToMvPS (Q - Polynomial.C (PowerSeries.X ^ m) * W₁) := by
                  rw [map_sub, map_mul]
                  refine dvd_sub ?_ (dvd_mul_left _ _)
                  have hQ_ps : polyToMvPS Q = subst (blowXC c) (polyToMvPS W) :=
                    (subst_blowXC_polyToMvPS c W).symm
                  have hW_ps : polyToMvPS W =
                      (↑(u⁻¹) : MvPowerSeries (Fin 2) ℂ) * mvPolyToPowerSeries f := by
                    rw [hfw, ← mul_assoc, Units.inv_mul, one_mul]
                  rw [hQ_ps, hW_ps, subst_blowXC_mul, hf₁_ps, hr_eq, hf₁w]
                  exact ⟨subst (blowXC c) (↑(u⁻¹) : MvPowerSeries (Fin 2) ℂ) *
                    X 0 ^ m * (u₁ : MvPowerSeries (Fin 2) ℂ), by ring⟩
                have hzero := eq_zero_of_weierstrass_dvd_of_yDeg_lt hW₁ hdiff_deg hdvd_diff
                exact sub_eq_zero.mp (polyToMvPS_injective (by rwa [map_zero]))
              have hdisc_scale := discPoly_blowXC_scale hm2 c (le_of_eq hW.2.1)
                (le_of_eq hW₁.2.1) hcomp_W
              have hf₁_sq : Squarefree (mvPolyToPowerSeries f₁) :=
                hsq_new.squarefree_of_dvd ⟨mvPolyToPowerSeries (eDivPoly true eX1'), by
                  rw [show mvPolyToPowerSeries (eDivPoly true eX1' * f₁) =
                    mvPolyToPowerSeries (eDivPoly true eX1') * mvPolyToPowerSeries f₁ from
                    map_mul mvPolyToPSAlgHom _ _]; ring⟩
              have hW₁_sq : Squarefree (polyToMvPS W₁) := by
                rw [hf₁w] at hf₁_sq
                exact hf₁_sq.squarefree_of_dvd ⟨(u₁ : MvPowerSeries (Fin 2) ℂ), mul_comm _ _⟩
              have hdisc₁_ne : discPoly W₁ m ≠ 0 :=
                discPoly_ne_zero_of_squarefree hm2 hW₁ hW₁_sq
              have hδ₁ : psOrder1D (discPoly W₁ m) < δ := by
                have h := psOrder1D_X_pow_mul (m * (m - 1)) hdisc₁_ne
                rw [← hdisc_scale, hδ_eq] at h
                have hm_pos : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
                omega
              exact ihδ (psOrder1D (discPoly W₁ m)) hδ₁ x y₁ ρ₁ A_new B_new f₁ true eX1'
                u₁ W₁ hx hy1_max hx0 heX1'_y hnd_new (fun _ ↦ heX0_new) heX1_new
                hsq_new hf₁_ndX0 hm1_eq hf₁_ev hinv_new hρA_new hρB_new hW₁ hf₁w rfl
          · -- Chart 2 (`y / x ∉ V`): first note `y ≠ 0` automatically!
            have hy0 : y ≠ 0 := by
              intro h0; apply hyx; rw [h0, zero_div]; exact V.toSubring.zero_mem
            -- Check if `X 1 ∣ mvPolyToPowerSeries f`: if so, peel `X 1` into `eX1 = true` and drop `m`!
            by_cases hX1_f : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f
            · have heX1_f : eX1 = false := by
                cases h : eX1
                · rfl
                · exfalso
                  have hX1_eDiv : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣
                      mvPolyToPowerSeries (eDivPoly eX0 true) := by
                    rw [mvPolyToPowerSeries_eDivPoly]; cases eX0 <;> simp
                  have hsq_X1 : X 1 * X 1 ∣ mvPolyToPowerSeries (eDivPoly eX0 true * f) := by
                    rw [show mvPolyToPowerSeries (eDivPoly eX0 true * f) =
                      mvPolyToPowerSeries (eDivPoly eX0 true) * mvPolyToPowerSeries f from
                      map_mul mvPolyToPSAlgHom _ _]
                    exact mul_dvd_mul hX1_eDiv hX1_f
                  have hX1_nu : ¬ IsUnit (X 1 : MvPowerSeries (Fin 2) ℂ) := fun hu ↦
                    (one_ne_zero (α := ℂ)) (by have := isUnit_iff_ne_zero.mp (hu.map constantCoeff); simp at this)
                  rw [h] at hsq
                  exact hX1_nu (hsq (X 1) hsq_X1)
              obtain ⟨f', hf'⟩ := X1_dvd_mvPoly_of_X1_dvd_ps hX1_f
              have heDiv_eq : eDivPoly eX0 eX1 * f = eDivPoly eX0 true * f' := by
                rw [heX1_f, hf']; dsimp only [eDivPoly]; cases eX0 <;> simp <;> ring
              have hsq' : Squarefree (mvPolyToPowerSeries (eDivPoly eX0 true * f')) := by
                rwa [← heDiv_eq]
              have hinv' : mvPolyToPowerSeries (eDivPoly eX0 true * f') ∣
                  mvPolyToPowerSeries A *
                    psDeriv 1 (mvPolyToPowerSeries (eDivPoly eX0 true * f')) -
                  mvPolyToPowerSeries B *
                    psDeriv 0 (mvPolyToPowerSeries (eDivPoly eX0 true * f')) := by
                rwa [← heDiv_eq]
              have hf'_ev : MvPolynomial.aeval ![x, y] f' = 0 := by
                rw [hf', map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one] at hfev
                exact (mul_eq_zero.mp hfev).resolve_left hy0
              have hf'_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries f') := by
                intro hd; apply hf_ndX0
                rw [hf', show mvPolyToPowerSeries (MvPolynomial.X 1 * f') =
                  X 1 * mvPolyToPowerSeries f' from by
                    change mvPolyToPSAlgHom (MvPolynomial.X 1 * f') = _
                    rw [map_mul, mvPolyToPSAlgHom_X]; rfl]
                exact dvd_mul_of_dvd_right hd _
              have hm'_eq : yOrder (mvPolyToPowerSeries f') = m - 1 := by
                have hps : mvPolyToPowerSeries f = X 1 * mvPolyToPowerSeries f' := by
                  rw [hf']
                  change mvPolyToPSAlgHom (MvPolynomial.X 1 * f') = _
                  rw [map_mul]; rw [mvPolyToPSAlgHom_X]; rfl
                have hyo := yOrder_X1_mul hf'_ndX0
                rw [← hps, hm_eq] at hyo; omega
              have hX1_A : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∣ A := by
                apply X1_dvd_mvPoly_of_X1_dvd_ps
                have hX1_ef : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣
                    mvPolyToPowerSeries (eDivPoly eX0 true * f') := by
                  rw [show mvPolyToPowerSeries (eDivPoly eX0 true * f') =
                    mvPolyToPowerSeries (eDivPoly eX0 true) * mvPolyToPowerSeries f' from
                    map_mul mvPolyToPSAlgHom _ _, mvPolyToPowerSeries_eDivPoly]
                  cases eX0
                  · exact ⟨mvPolyToPowerSeries f', by simp⟩
                  · exact ⟨X 0 * mvPolyToPowerSeries f', by simp; ring⟩
                have hX1_prime : Prime (X 1 : MvPowerSeries (Fin 2) ℂ) := by
                  refine ⟨fun h0 ↦ (one_ne_zero (α := ℂ)) (by
                      simpa using congr_arg (coeff (Finsupp.single (1 : Fin 2) 1)) h0),
                    fun hu ↦ (one_ne_zero (α := ℂ)) (by
                      have := isUnit_iff_ne_zero.mp (hu.map constantCoeff); simp at this),
                    fun a b hdvd ↦ ?_⟩
                  have hd' : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ swapXY a * swapXY b := by
                    rcases hdvd with ⟨q, hq⟩
                    exact ⟨swapXY q, by rw [← swapXY_mul, hq, swapXY_mul, swapXY_X1]⟩
                  rcases prime_X0_s3.dvd_or_dvd hd' with ha | hb
                  · left; rcases ha with ⟨q, hq⟩
                    exact ⟨swapXY q, by rw [← swapXY_swapXY a, hq, swapXY_mul, swapXY_X0]⟩
                  · right; rcases hb with ⟨q, hq⟩
                    exact ⟨swapXY q, by rw [← swapXY_swapXY b, hq, swapXY_mul, swapXY_X0]⟩
                have hinvX1 := invariant_of_prime_dvd hsq'.ne_zero hX1_prime hX1_ef hinv'
                rw [psDeriv_X_self, mul_one,
                  psDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, sub_zero] at hinvX1
                exact hinvX1
              have hρA' : MvPolynomial.aeval ![x, y] A =
                  ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 true * MvPolynomial.pderiv 0 f') := by
                rw [hρA, hf', Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
                simp only [smul_eq_mul, mul_zero, add_zero, heX1_f]
                dsimp only [eDivPoly]
                cases eX0 <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_mul, map_one] <;> ring
              have hρB' : MvPolynomial.aeval ![x, y] B =
                  ρ * MvPolynomial.aeval ![x, y] (eDivPoly eX0 true * MvPolynomial.pderiv 1 f') := by
                rw [hρB, hf', Derivation.leibniz, MvPolynomial.pderiv_X_self]
                simp only [smul_eq_mul, mul_one, map_add, map_mul, hf'_ev, zero_mul, add_zero, heX1_f]
                dsimp only [eDivPoly]
                cases eX0 <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_mul, map_one] <;> ring
              exact ihm (m - 1) (by omega) (by omega) x y ρ A B f' eX0 true
                hx hy hx0 (fun _ ↦ hy0) hnd heX0 (fun _ ↦ hX1_A) hsq' hf'_ndX0 hm'_eq
                hf'_ev hinv' hρA' hρB'
            · -- `¬ X 1 ∣ mvPolyToPowerSeries f`: swap `X 0 ↔ X 1` and blow up at `c = 0`, strictly dropping `m`!
              have hxy_max : InMaxIdeal V (x / y) := by
                have h := inMaxIdeal_inv_of_not_mem hyx
                rwa [inv_div] at h
              have hr_lt_m : psOrder (mvPolyToPowerSeries f) < m :=
                psOrder_lt_yOrder_of_x_div_y_inMaxIdeal hC hy hy0 hxy_max hreg hfev
              set As := swapMv2 B
              set Bs := swapMv2 A
              set fs := swapMv2 f
              have hev_sw : ∀ P : MvPolynomial (Fin 2) ℂ,
                  MvPolynomial.aeval ![y, x] (swapMv2 P) = MvPolynomial.aeval ![x, y] P := by
                intro P
                have hcomp : (MvPolynomial.aeval ![y, x]).comp swapMv2.toAlgHom =
                    MvPolynomial.aeval ![x, y] := by
                  apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [swapMv2]
                exact AlgHom.congr_fun hcomp P
              have hnd_s : IsNonDicriticalGerm (mvPolyToPowerSeries As) (mvPolyToPowerSeries Bs) := by
                rw [mvPolyToPowerSeries_swapMv2, mvPolyToPowerSeries_swapMv2]
                exact isNonDicriticalGerm_swapXY hnd
              have heX0_s : eX1 = true → MvPolynomial.X 0 ∣ Bs := fun h ↦ by
                rcases heX1 h with ⟨Q, hQ⟩
                refine ⟨swapMv2 Q, ?_⟩
                have := congr_arg swapMv2 hQ
                simpa [Bs, swapMv2, map_mul] using this
              have heX1_s : eX0 = true → MvPolynomial.X 1 ∣ As := fun h ↦ by
                rcases heX0 h with ⟨Q, hQ⟩
                refine ⟨swapMv2 Q, ?_⟩
                have := congr_arg swapMv2 hQ
                simpa [As, swapMv2, map_mul] using this
              have heDiv_sw : swapMv2 (eDivPoly eX0 eX1) = eDivPoly eX1 eX0 := by
                dsimp only [eDivPoly]; cases eX0 <;> cases eX1 <;>
                  simp [swapMv2, map_mul, mul_comm]
              have hsq_s : Squarefree (mvPolyToPowerSeries (eDivPoly eX1 eX0 * fs)) := by
                rw [← heDiv_sw, ← map_mul, mvPolyToPowerSeries_swapMv2]
                exact squarefree_swapXY hsq
              have hfs_ndX0 : ¬ ((X 0 : MvPowerSeries (Fin 2) ℂ) ∣ mvPolyToPowerSeries fs) := by
                rw [mvPolyToPowerSeries_swapMv2, X0_dvd_swapXY_iff]
                exact hX1_f
              have hfs_ev : MvPolynomial.aeval ![y, x] fs = 0 := by rw [hev_sw]; exact hfev
              have hinv_s : mvPolyToPowerSeries (eDivPoly eX1 eX0 * fs) ∣
                  mvPolyToPowerSeries As *
                    psDeriv 1 (mvPolyToPowerSeries (eDivPoly eX1 eX0 * fs)) -
                  mvPolyToPowerSeries Bs *
                    psDeriv 0 (mvPolyToPowerSeries (eDivPoly eX1 eX0 * fs)) := by
                rw [← heDiv_sw, ← map_mul, mvPolyToPowerSeries_swapMv2,
                  mvPolyToPowerSeries_swapMv2, mvPolyToPowerSeries_swapMv2]
                exact invariant_swapXY hinv
              have hρA_s : MvPolynomial.aeval ![y, x] As =
                  ρ * MvPolynomial.aeval ![y, x] (eDivPoly eX1 eX0 * MvPolynomial.pderiv 0 fs) := by
                have hpd : MvPolynomial.pderiv 0 fs = swapMv2 (MvPolynomial.pderiv 1 f) := by
                  simpa [fs] using swapMv2_pderiv (1 : Fin 2) f
                rw [hpd, ← heDiv_sw, ← map_mul, hev_sw, hev_sw]; exact hρB
              have hρB_s : MvPolynomial.aeval ![y, x] Bs =
                  ρ * MvPolynomial.aeval ![y, x] (eDivPoly eX1 eX0 * MvPolynomial.pderiv 1 fs) := by
                have hpd : MvPolynomial.pderiv 1 fs = swapMv2 (MvPolynomial.pderiv 0 f) := by
                  simpa [fs] using swapMv2_pderiv (0 : Fin 2) f
                rw [hpd, ← heDiv_sw, ← map_mul, hev_sw, hev_sw]; exact hρA
              have hxy_sub : InMaxIdeal V (x / y - algebraMap ℂ K 0) := by
                simpa using hxy_max
              obtain ⟨A_new, B_new, fs₁, rs, ρ₁, hfs_ord, hfs₁_poly, hnd_new, heX0_new, heX1_new,
                hsq_new, hfs₁_ndX0, hfs₁_ev, hinv_new, hρA_new, hρB_new, hρ_back⟩ :=
                chart1_blowup_step hC hy hx hy0 0 hxy_sub hnd_s heX0_s heX1_s
                  hsq_s hfs_ndX0 hfs_ev hinv_s hρA_s hρB_s
              apply hρ_back
              have hcc0 : constantCoeff (mvPolyToPowerSeries fs₁) = 0 := by
                by_contra hne
                exact (aeval_inv_mem_of_coeff_zero_ne_zero hC hy hxy_sub
                  (show fs₁.coeff 0 ≠ 0 from hne)).1 hfs₁_ev
              have hm1_pos : 1 ≤ yOrder (mvPolyToPowerSeries fs₁) :=
                yOrder_pos_of_constantCoeff_zero hfs₁_ndX0 hcc0
              have hfs₁_ps : subst (blowXC 0) (mvPolyToPowerSeries fs) =
                  X 0 ^ rs * mvPolyToPowerSeries fs₁ := by
                rw [← mvPolyToPowerSeries_polyBlowXC, hfs₁_poly]
                change mvPolyToPSAlgHom (MvPolynomial.X 0 ^ rs * fs₁) = _
                rw [map_mul, map_pow]
                rw [mvPolyToPSAlgHom_X]; rfl
              have hrs_eq : rs = psOrder (mvPolyToPowerSeries f) := by
                have hord_f := hasOrder_psOrder (f := mvPolyToPowerSeries f)
                  (fun h0 ↦ isYRegular_coeff_ne hreg (by rw [h0, map_zero]))
                have hord_fs := hasOrder_swapXY hord_f
                rw [← mvPolyToPowerSeries_swapMv2 f] at hord_fs
                exact hasOrder_unique hfs_ord hord_fs
              have hm1_le_rs : yOrder (mvPolyToPowerSeries fs₁) ≤ rs := by
                have hrm := yOrder_blowXC_eq_rootMultiplicity 0 hfs_ord hfs₁_ps
                exact hrm.2.2.le.trans ((rootMultiplicity_le_natDegree_s3 _ _).trans
                  (natDegree_eval₂_homogPart_le rs (mvPolyToPowerSeries fs)))
              have hxy0 : x / y - algebraMap ℂ K 0 ≠ 0 := by
                rw [map_zero, sub_zero]; exact div_ne_zero hx0 hy0
              exact ihm (yOrder (mvPolyToPowerSeries fs₁)) (by omega) hm1_pos
                y (x / y - algebraMap ℂ K 0) ρ₁ A_new B_new fs₁ true (eX0 && decide ((0 : ℂ) = 0))
                hy hxy_sub hy0 (fun _ ↦ hxy0) hnd_new (fun _ ↦ heX0_new) heX1_new
                hsq_new hfs₁_ndX0 rfl hfs₁_ev hinv_new hρA_new hρB_new
      -- Enter `hdisc_ind` via `weierstrass_preparation`.
      intro x y ρ A B f eX0 eX1 hx hy hx0 heX1_y hnd heX0 heX1 hsq hf_ndX0 hm_eq hfev
        hinv hρA hρB
      have hreg : IsYRegular (mvPolyToPowerSeries f) m :=
        hm_eq ▸ isYRegular_yOrder hf_ndX0
      obtain ⟨u, W, hW, hfw⟩ := weierstrass_preparation hreg
      exact hdisc_ind (psOrder1D (discPoly W m)) x y ρ A B f eX0 eX1 u W
        hx hy hx0 heX1_y hnd heX0 heX1 hsq hf_ndX0 hm_eq hfev hinv hρA hρB hW hfw rfl

end LogarithmicRigidity
