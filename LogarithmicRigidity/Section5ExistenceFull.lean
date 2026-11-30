/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import LogarithmicRigidity.Preliminaries
import LogarithmicRigidity.Section5Completeness
import LogarithmicRigidity.Section6ProjectiveFull
import LogarithmicRigidity.FormalSeparatrix

/-!
# Section 5(2): Existence of Real Degree-`m` Foliations Preserving an Irreducible Non-Dicritical Degree-`(m + 1)` Curve

This module builds the **100% unconditional, zero-custom-axiom** proof of
**Theorem 1.3(2)** on top of Mathlib `v4.35.0`:

1. **Irreducible degree-`(m + 1)` curve `FmHom m : MvPolynomial (Fin 3) ℂ`**:
   Proves `(FmHom m).IsHomogeneous (m + 1)` and `Irreducible (FmHom m)` for all `m ≥ 2`
   by linear-in-`Z` degree reduction + `lemma_5_2_Fm_no_common_root_Linf`.
2. **Real saturated degree-`m` foliation `foliationFm m lam : HomogOneForm m`**:
   Proves `IsReal`, `IsSaturated` (for `lam ≠ 0`), and `IsInvariantCurve (FmHom m)`.
3. **Non-dicriticality along `C_m`**:
   - On `L_∞`: `Sing(ℱ_m(λ)) ∩ C_m ∩ L_∞ = ∅` via `lemma_5_3_Linf_disjoint`.
   - On `C_m \ {(0, 0)}`: pure algebraic resonance avoidance over `ℚ_{≥ 0}` showing that
     only countably many `λ ∈ ℝ` produce a rational eigenvalue ratio `ρ ∈ ℚ_{≥ 0}` or
     degenerate `KmTilde = 0` at any smooth singularity `(x(t), y(t))` (`prop_5_4_div_and_asymp`).
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. Homogeneous Curve `FmHom m` and Irreducibility -/

/-- Homogeneous degree-`(m + 1)` polynomial
`F_m(X, Y, Z) = Z(X^m - Y^m) + (X^{m+1} + 2 Y^{m+1})` of Lemma 5.2. -/
noncomputable def FmHom (m : ℕ) : MvPolynomial (Fin 3) ℂ :=
  X 2 * (X 0 ^ m - X 1 ^ m) + (X 0 ^ (m + 1) + 2 * X 1 ^ (m + 1))

lemma FmHom_isHomogeneous {m : ℕ} (_hm : 2 ≤ m) :
    (FmHom m).IsHomogeneous (m + 1) := by
  unfold FmHom
  have hX0 := isHomogeneous_X ℂ (0 : Fin 3)
  have hX1 := isHomogeneous_X ℂ (1 : Fin 3)
  have hX2 := isHomogeneous_X ℂ (2 : Fin 3)
  have h1 : (X 2 * (X 0 ^ m - X 1 ^ m) : MvPolynomial (Fin 3) ℂ).IsHomogeneous (m + 1) := by
    have h0m : (X 0 ^ m : MvPolynomial (Fin 3) ℂ).IsHomogeneous m := by
      simpa [one_mul] using hX0.pow m
    have h1m : (X 1 ^ m : MvPolynomial (Fin 3) ℂ).IsHomogeneous m := by
      simpa [one_mul] using hX1.pow m
    rw [show m + 1 = 1 + m by omega]
    exact hX2.mul (h0m.sub h1m)
  have h2 : (X 0 ^ (m + 1) + 2 * X 1 ^ (m + 1) : MvPolynomial (Fin 3) ℂ).IsHomogeneous
      (m + 1) := by
    have h0m : (X 0 ^ (m + 1) : MvPolynomial (Fin 3) ℂ).IsHomogeneous (m + 1) := by
      simpa [one_mul] using hX0.pow (m + 1)
    have h1m : (X 1 ^ (m + 1) : MvPolynomial (Fin 3) ℂ).IsHomogeneous (m + 1) := by
      simpa [one_mul] using hX1.pow (m + 1)
    rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from rfl]
    exact h0m.add (by simpa [zero_add] using (isHomogeneous_C _ (2 : ℂ)).mul h1m)
  exact h1.add h2

/-- View `ℂ[X, Y, Z]` as `ℂ[X, Y][Z]`. -/
noncomputable def toZPoly : MvPolynomial (Fin 3) ℂ →+* Polynomial (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X]

private lemma toZPoly_FmHom (m : ℕ) :
    toZPoly (FmHom m) =
      Polynomial.C (MvPolynomial.X 0 ^ m - MvPolynomial.X 1 ^ m) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 0 ^ (m + 1) + 2 * MvPolynomial.X 1 ^ (m + 1)) := by
  simp only [toZPoly, FmHom, map_add, map_sub, map_mul, map_pow, map_ofNat,
    eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.C_sub, Polynomial.C_add,
    Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
  ring

private lemma toZPoly_FmHom_natDegree {m : ℕ} (hm : 2 ≤ m) :
    (toZPoly (FmHom m)).natDegree = 1 := by
  rw [toZPoly_FmHom]
  set a : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ m - MvPolynomial.X 1 ^ m
  have ha : a ≠ 0 := by
    intro h0
    have h1 := congr_arg (eval ![(1 : ℂ), 0]) h0
    simp [a, zero_pow (by omega : m ≠ 0)] at h1
  refine le_antisymm ?_ ?_
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
    · rw [Polynomial.natDegree_C]; omega
  · apply Polynomial.le_natDegree_of_ne_zero
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      one_ne_zero, ↓reduceIte, add_zero]
    exact ha

/-- **Lemma 5.2 (Irreducibility of `F_m`)**: For every `m ≥ 2`,
`F_m(X, Y, Z) = Z(X^m - Y^m) + (X^{m+1} + 2 Y^{m+1})` is irreducible in `ℂ[X, Y, Z]`. -/
theorem FmHom_irreducible {m : ℕ} (hm : 2 ≤ m) : Irreducible (FmHom m) := by
  have hFne : FmHom m ≠ 0 := by
    intro h0
    have h1 := congr_arg (eval ![(1 : ℂ), 0, 0]) h0
    simp [FmHom, zero_pow (by omega : m + 1 ≠ 0)] at h1
  refine ⟨?_, ?_⟩
  · intro hu
    rcases hu with ⟨u, hu⟩
    have hmul : FmHom m * (u⁻¹ : (MvPolynomial (Fin 3) ℂ)ˣ).val = 1 := by
      rw [← hu]; exact u.mul_inv
    have hZ : toZPoly (FmHom m) * toZPoly (u⁻¹ : (MvPolynomial (Fin 3) ℂ)ˣ).val = 1 := by
      rw [← map_mul, hmul, map_one]
    have hdeg0 : (toZPoly (FmHom m) * toZPoly (u⁻¹ : (MvPolynomial (Fin 3) ℂ)ˣ).val).natDegree =
        0 := by
      rw [hZ, Polynomial.natDegree_one]
    have h1 : toZPoly (FmHom m) ≠ 0 := by
      intro h0
      have hd := toZPoly_FmHom_natDegree hm
      rw [h0, Polynomial.natDegree_zero] at hd
      omega
    have h2 : toZPoly (u⁻¹ : (MvPolynomial (Fin 3) ℂ)ˣ).val ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hZ; exact zero_ne_one hZ
    rw [Polynomial.natDegree_mul h1 h2, toZPoly_FmHom_natDegree hm] at hdeg0
    omega
  · intro G H hEq
    by_contra hnot
    push Not at hnot
    obtain ⟨d₁, d₂, hsum, hG, hH⟩ :=
      isHomogeneous_factors_of_mul (hEq ▸ FmHom_isHomogeneous hm) (hEq ▸ hFne)
    have hd1 : 1 ≤ d₁ := by
      by_contra h0
      have hd0 : d₁ = 0 := by omega
      rw [hd0] at hG
      have hGC : G = C (G.coeff 0) := by
        ext e; rw [coeff_C]
        by_cases he : e = 0
        · subst he; simp
        · simp [Ne.symm he]
          by_contra hne'
          have hs := hG hne'
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hs
          simp at hs
          apply he; ext i; fin_cases i <;> simp <;> omega
      have hc0 : G.coeff 0 ≠ 0 := fun h0 ↦
        left_ne_zero_of_mul (hEq ▸ hFne) (by rw [hGC, h0, map_zero])
      exact hnot.1 (by rw [hGC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hd2 : 1 ≤ d₂ := by
      by_contra h0
      have hd0 : d₂ = 0 := by omega
      rw [hd0] at hH
      have hHC : H = C (H.coeff 0) := by
        ext e; rw [coeff_C]
        by_cases he : e = 0
        · subst he; simp
        · simp [Ne.symm he]
          by_contra hne'
          have hs := hH hne'
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hs
          simp at hs
          apply he; ext i; fin_cases i <;> simp <;> omega
      have hc0 : H.coeff 0 ≠ 0 := fun h0 ↦
        right_ne_zero_of_mul (hEq ▸ hFne) (by rw [hHC, h0, map_zero])
      exact hnot.2 (by rw [hHC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hZeq : toZPoly (FmHom m) = toZPoly G * toZPoly H := by rw [hEq, map_mul]
    have hZFne : toZPoly (FmHom m) ≠ 0 := by
      intro h0
      have hdeg := toZPoly_FmHom_natDegree hm
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hZGne : toZPoly G ≠ 0 := left_ne_zero_of_mul (hZeq ▸ hZFne)
    have hZHne : toZPoly H ≠ 0 := right_ne_zero_of_mul (hZeq ▸ hZFne)
    have hdeg_sum : (toZPoly G).natDegree + (toZPoly H).natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hZGne hZHne, ← hZeq, toZPoly_FmHom_natDegree hm]
    have key : ∀ (A B : MvPolynomial (Fin 3) ℂ) (dA : ℕ),
        1 ≤ dA → A.IsHomogeneous dA → toZPoly (FmHom m) = toZPoly A * toZPoly B →
        toZPoly A ≠ 0 → (toZPoly A).natDegree = 0 → False := by
      intro A B dA hdA hA hAB hAne hdegA
      have hAC : toZPoly A = Polynomial.C ((toZPoly A).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hdegA
      set g : MvPolynomial (Fin 2) ℂ := (toZPoly A).coeff 0
      set b1 : MvPolynomial (Fin 2) ℂ := (toZPoly B).coeff 1
      set b0 : MvPolynomial (Fin 2) ℂ := (toZPoly B).coeff 0
      have hB_eq : toZPoly B = Polynomial.C b1 * Polynomial.X + Polynomial.C b0 := by
        have hBne : toZPoly B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hZFne)
        have hdegB : (toZPoly B).natDegree = 1 := by
          have := Polynomial.natDegree_mul hAne hBne
          rw [← hAB, toZPoly_FmHom_natDegree hm, hdegA, zero_add] at this
          exact this.symm
        apply Polynomial.ext; intro k
        rcases k with _ | _ | k
        · simp [b0]
        · simp [b1]
        · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
          have h2 : (toZPoly B).natDegree < k + 2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, ite_eq_right_iff.mpr (by omega)]
      have hcoeff1 : g * b1 = MvPolynomial.X 0 ^ m - MvPolynomial.X 1 ^ m := by
        have h := congr_arg (fun p : Polynomial (MvPolynomial (Fin 2) ℂ) ↦ p.coeff 1) hAB
        rw [toZPoly_FmHom, hAC, hB_eq, mul_add, ← mul_assoc, ← Polynomial.C_mul,
          ← Polynomial.C_mul] at h
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          one_ne_zero, ↓reduceIte, add_zero] at h
        exact h.symm
      have hcoeff0 : g * b0 = MvPolynomial.X 0 ^ (m + 1) + 2 * MvPolynomial.X 1 ^ (m + 1) := by
        have h := congr_arg (fun p : Polynomial (MvPolynomial (Fin 2) ℂ) ↦ p.coeff 0) hAB
        rw [toZPoly_FmHom, hAC, hB_eq, mul_add, ← mul_assoc, ← Polynomial.C_mul,
          ← Polynomial.C_mul] at h
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          (by decide : (0 : ℕ) ≠ 1), ↓reduceIte, zero_add] at h
        exact h.symm
      let eval0 : Polynomial (MvPolynomial (Fin 2) ℂ) →+* MvPolynomial (Fin 2) ℂ :=
        Polynomial.evalRingHom 0
      have heval0_eq : eval0 (toZPoly A) =
          aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℂ)] A := by
        have hcomp : eval0.comp toZPoly =
            (aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℂ)]).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [eval0, toZPoly]
          · intro i; fin_cases i <;> simp [eval0, toZPoly]
        exact congr_arg (fun f : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ ↦ f A) hcomp
      have hg_eval : ∀ x y : ℂ, eval ![x, y] g = eval ![x, y, 0] A := by
        intro x y
        have h1 : g = eval0 (toZPoly A) := by rw [hAC]; simp [eval0]
        rw [h1, heval0_eq]
        have hcomp : (eval ![x, y]).comp
            (aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℂ)]).toRingHom =
            eval ![x, y, 0] := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; fin_cases i <;> simp
        exact congr_arg (fun f : MvPolynomial (Fin 3) ℂ →+* ℂ ↦ f A) hcomp
      have hroot : ∃ x₀ y₀ : ℂ, (x₀ ≠ 0 ∨ y₀ ≠ 0) ∧ eval ![x₀, y₀] g = 0 := by
        by_cases hx1 : eval ![1, 0] g = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, hx1⟩
        · let q : Polynomial ℂ := aeval ![Polynomial.X, (1 : Polynomial ℂ)] g
          have hq_eval : ∀ x : ℂ, q.eval x = eval ![x, 1] g := by
            intro x; dsimp only [q]
            have hcomp : (Polynomial.evalRingHom x).comp
                (aeval ![Polynomial.X, (1 : Polynomial ℂ)]).toRingHom = eval ![x, 1] := by
              apply MvPolynomial.ringHom_ext
              · intro c; simp
              · intro i; fin_cases i <;> simp
            exact congr_arg (fun f : MvPolynomial (Fin 2) ℂ →+* ℂ ↦ f g) hcomp
          have hq_deg : q.degree ≠ 0 := by
            intro hdeg0
            have hnat := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)
            have hqC := Polynomial.eq_C_of_natDegree_eq_zero hnat
            set c : ℂ := q.coeff 0
            have hc_eq : ∀ x : ℂ, eval ![x, 1] g = c := fun x ↦ by
              rw [← hq_eval, hqC, Polynomial.eval_C]
            let q₁ : Polynomial ℂ := aeval ![(1 : Polynomial ℂ), Polynomial.X] g
            have hq1_eval : ∀ s : ℂ, q₁.eval s = eval ![1, s] g := by
              intro s; dsimp only [q₁]
              have hcomp : (Polynomial.evalRingHom s).comp
                  (aeval ![(1 : Polynomial ℂ), Polynomial.X]).toRingHom = eval ![1, s] := by
                apply MvPolynomial.ringHom_ext
                · intro c; simp
                · intro i; fin_cases i <;> simp
              exact congr_arg (fun f : MvPolynomial (Fin 2) ℂ →+* ℂ ↦ f g) hcomp
            have hagree : ∀ s : ℂ, s ≠ 0 →
                q₁.eval s = (Polynomial.C c * Polynomial.X ^ dA).eval s := by
              intro s hs
              rw [hq1_eval, hg_eval]
              have hscale : eval ![1, s, (0 : ℂ)] A = s ^ dA * eval ![s⁻¹, 1, 0] A := by
                rw [eval_eq', eval_eq', Finset.mul_sum]
                refine Finset.sum_congr rfl fun e he ↦ ?_
                have hdeg : e 0 + e 1 + e 2 = dA := by
                  have h := hA (MvPolynomial.mem_support_iff.mp he)
                  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at h
                  simpa using h
                rw [Fin.prod_univ_three, Fin.prod_univ_three]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul, mul_one]
                by_cases he2 : e 2 = 0
                · rw [he2, pow_zero, mul_one, mul_one]
                  have hsum : e 0 + e 1 = dA := by omega
                  rw [← hsum, pow_add, inv_pow]
                  field_simp [hs]
                · rw [zero_pow he2, mul_zero, mul_zero, mul_zero]
              rw [hscale, ← hg_eval, hc_eq]
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                Polynomial.eval_X]
              ring
            have hpoly_eq : q₁ = Polynomial.C c * Polynomial.X ^ dA := by
              by_contra hne
              have hinf : (Set.univ \ ({(0 : ℂ)} ∪
                  ((q₁ - Polynomial.C c * Polynomial.X ^ dA).roots.toFinset : Set ℂ))).Infinite :=
                Set.infinite_univ.sdiff ((Set.finite_singleton 0).union (Finset.finite_toSet _))
              obtain ⟨s, hs⟩ := hinf.nonempty
              have hs0 : s ≠ 0 := fun h ↦ hs.2 (Or.inl h)
              have hr : (q₁ - Polynomial.C c * Polynomial.X ^ dA).eval s = 0 := by
                simp [hagree s hs0]
              exact hs.2 (Or.inr (Multiset.mem_toFinset.mpr
                ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr hr)))
            have h0 := congr_arg (Polynomial.eval (0 : ℂ)) hpoly_eq
            rw [hq1_eval] at h0
            simp [zero_pow (by omega : dA ≠ 0)] at h0
            exact hx1 h0
          obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root q hq_deg
          exact ⟨x₀, 1, Or.inr one_ne_zero, by rw [← hq_eval]; exact hx₀⟩
      obtain ⟨x₀, y₀, hne0, hg0⟩ := hroot
      have h1 : x₀ ^ m - y₀ ^ m = 0 := by
        have h := congr_arg (eval ![x₀, y₀]) hcoeff1
        simp only [map_mul, map_sub, map_pow, eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, hg0, zero_mul] at h
        exact h.symm
      have h2 : x₀ ^ (m + 1) + 2 * y₀ ^ (m + 1) = 0 := by
        have h := congr_arg (eval ![x₀, y₀]) hcoeff0
        simp only [map_mul, map_add, map_pow, map_ofNat, eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, hg0, zero_mul] at h
        exact h.symm
      have h00 := lemma_5_2_Fm_no_common_root_Linf hm x₀ y₀ h1 h2
      exact hne0.elim (fun h ↦ h h00.1) (fun h ↦ h h00.2)
    have h0cases : (toZPoly G).natDegree = 0 ∨ (toZPoly H).natDegree = 0 := by omega
    rcases h0cases with hdegG | hdegH
    · exact key G H d₁ hd1 hG hZeq hZGne hdegG
    · exact key H G d₂ hd2 hH (by rw [hZeq, mul_comm]) hZHne hdegH

/-! ## 2. Real Saturated Degree-`m` Foliation `foliationFm m lam` -/

/-- Degree-`≤ m` polynomial `p_m(x, y)` in `P_m = p_m + x r_m`. -/
noncomputable def pmPoly (m : ℕ) (lam : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (C (m : ℝ) * X 1 ^ (m - 1) - C (2 * ((m + 1 : ℕ) : ℝ)) * X 1 ^ m) +
    C lam * (X 0 ^ (m - 1) * X 1 -
      C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) * X 0 ^ m -
      C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) * X 0 ^ (m - 1))

/-- Degree-`≤ m` polynomial `q_m(x, y)` in `Q_m = q_m + y r_m`. -/
noncomputable def qmPoly (m : ℕ) (lam : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (C (m : ℝ) * X 0 ^ (m - 1) + C ((m + 1 : ℕ) : ℝ) * X 0 ^ m) +
    C lam * (C ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * X 0 ^ (m - 2) * X 1 ^ 2 -
      C (1 / 2 : ℝ) * X 0 ^ (m - 1) * X 1 -
      C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) * X 0 ^ (m - 2) * X 1)

/-- Homogeneous degree-`m` polynomial `r_m(x, y) = λ x^{m-1} y`. -/
noncomputable def rmPoly (m : ℕ) (lam : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C lam * X 0 ^ (m - 1) * X 1

private lemma totalDegree_C_mul_le {R : Type*} [CommRing R] (c : R) (p : MvPolynomial (Fin 2) R) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  le_trans (totalDegree_mul _ _) (by simp)

private lemma totalDegree_X_pow_le' (i : Fin 2) (n : ℕ) :
    ((X i : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree ≤ n := by
  refine le_trans (totalDegree_pow _ _) ?_
  simp [totalDegree_X]

lemma pmPoly_totalDegree {m : ℕ} (_hm : 2 ≤ m) (lam : ℝ) : (pmPoly m lam).totalDegree ≤ m := by
  unfold pmPoly
  refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_C_mul_le _ _)
        (le_trans (totalDegree_X_pow_le' 1 (m - 1)) (by omega))
    · exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_pow_le' 1 m)
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
    · refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
      · refine le_trans (totalDegree_mul _ _) ?_
        have h1 := totalDegree_X_pow_le' 0 (m - 1)
        have h2 : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simpa using totalDegree_X_pow_le' 1 1
        omega
      · exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_pow_le' 0 m)
    · exact le_trans (totalDegree_C_mul_le _ _)
        (le_trans (totalDegree_X_pow_le' 0 (m - 1)) (by omega))

lemma qmPoly_totalDegree {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) : (qmPoly m lam).totalDegree ≤ m := by
  unfold qmPoly
  refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_C_mul_le _ _)
        (le_trans (totalDegree_X_pow_le' 0 (m - 1)) (by omega))
    · exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_pow_le' 0 m)
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
    · refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
      · refine le_trans (totalDegree_mul _ _) ?_
        have h1 :
            (C ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ (m - 2)).totalDegree ≤
              m - 2 :=
          le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_pow_le' 0 (m - 2))
        have h2 := totalDegree_X_pow_le' 1 2
        omega
      · refine le_trans (totalDegree_mul _ _) ?_
        have h1 : (C (1 / 2 : ℝ) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ (m - 1)).totalDegree ≤ m - 1 :=
          le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_pow_le' 0 (m - 1))
        have h2 : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simpa using totalDegree_X_pow_le' 1 1
        omega
    · refine le_trans (totalDegree_mul _ _) ?_
      have h1 :
          (C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) *
            (X 0 : MvPolynomial (Fin 2) ℝ) ^ (m - 2)).totalDegree ≤ m - 2 :=
        le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_pow_le' 0 (m - 2))
      have h2 : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simpa using totalDegree_X_pow_le' 1 1
      omega

lemma rmPoly_isHomogeneous {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    (rmPoly m lam).IsHomogeneous m := by
  unfold rmPoly
  have h1 : (C lam * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (m - 1)).IsHomogeneous (m - 1) := by
    simpa [zero_add, one_mul] using
      (isHomogeneous_C _ lam).mul ((isHomogeneous_X ℝ (0 : Fin 2)).pow (m - 1))
  simpa [show m - 1 + 1 = m by omega] using h1.mul (isHomogeneous_X ℝ (1 : Fin 2))

/-- The real homogeneous degree-`m` foliation `ℱ_m(λ)` of Section 5. -/
noncomputable def foliationFm (m : ℕ) (hm : 2 ≤ m) (lam : ℝ) : HomogOneForm m where
  A := X 2 * homogenizeC m (qmPoly m lam) + X 1 * homogenizeC m (rmPoly m lam)
  B := -(X 2 * homogenizeC m (pmPoly m lam) + X 0 * homogenizeC m (rmPoly m lam))
  C := X 1 * homogenizeC m (pmPoly m lam) - X 0 * homogenizeC m (qmPoly m lam)
  homA := by
    have hq := isHomogeneous_homogenizeC m (qmPoly m lam) (qmPoly_totalDegree hm lam)
    have hr := isHomogeneous_homogenizeC m (rmPoly m lam)
      (rmPoly_isHomogeneous hm lam).totalDegree_le
    rw [show m + 1 = 1 + m by omega]
    exact ((isHomogeneous_X ℂ (2 : Fin 3)).mul hq).add ((isHomogeneous_X ℂ (1 : Fin 3)).mul hr)
  homB := by
    have hp := isHomogeneous_homogenizeC m (pmPoly m lam) (pmPoly_totalDegree hm lam)
    have hr := isHomogeneous_homogenizeC m (rmPoly m lam)
      (rmPoly_isHomogeneous hm lam).totalDegree_le
    rw [show m + 1 = 1 + m by omega]
    exact (((isHomogeneous_X ℂ (2 : Fin 3)).mul hp).add
      ((isHomogeneous_X ℂ (0 : Fin 3)).mul hr)).neg
  homC := by
    have hp := isHomogeneous_homogenizeC m (pmPoly m lam) (pmPoly_totalDegree hm lam)
    have hq := isHomogeneous_homogenizeC m (qmPoly m lam) (qmPoly_totalDegree hm lam)
    rw [show m + 1 = 1 + m by omega]
    exact ((isHomogeneous_X ℂ (1 : Fin 3)).mul hp).sub ((isHomogeneous_X ℂ (0 : Fin 3)).mul hq)
  euler := by ring

private lemma homogenizeC_coeff_im_zero (d : ℕ) (f : MvPolynomial (Fin 2) ℝ)
    (e : Fin 3 →₀ ℕ) : ((homogenizeC d f).coeff e).im = 0 := by
  classical
  unfold homogenizeC
  rw [MvPolynomial.coeff_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> simp

lemma foliationFm_isReal {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) : (foliationFm m hm lam).IsReal := by
  have hXmul : ∀ (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ),
      (∀ e, (p.coeff e).im = 0) → ∀ e, ((X i * p).coeff e).im = 0 := by
    intro i p hp e
    rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_mul_monomial']
    split_ifs with h
    · simpa using hp (e - Finsupp.single i 1)
    · simp
  have hA : ∀ e, ((foliationFm m hm lam).A.coeff e).im = 0 := fun e ↦ by
    simp only [foliationFm, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Complex.add_im]
    rw [hXmul 2 _ (homogenizeC_coeff_im_zero m _) e,
        hXmul 1 _ (homogenizeC_coeff_im_zero m _) e, add_zero]
  have hB : ∀ e, ((foliationFm m hm lam).B.coeff e).im = 0 := fun e ↦ by
    simp only [foliationFm, AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_add,
      Finsupp.neg_apply, Finsupp.add_apply, Complex.neg_im, Complex.add_im]
    rw [hXmul 2 _ (homogenizeC_coeff_im_zero m _) e,
        hXmul 0 _ (homogenizeC_coeff_im_zero m _) e]
    ring
  have hC : ∀ e, ((foliationFm m hm lam).C.coeff e).im = 0 := fun e ↦ by
    simp only [foliationFm, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, Complex.sub_im]
    rw [hXmul 1 _ (homogenizeC_coeff_im_zero m _) e,
        hXmul 0 _ (homogenizeC_coeff_im_zero m _) e, sub_zero]
  exact ⟨hA, hB, hC⟩

lemma foliationFm_eval_one {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (x y : ℂ) :
    eval ![x, y, 1] (foliationFm m hm lam).A = QmVec m (lam : ℂ) x y ∧
    eval ![x, y, 1] (foliationFm m hm lam).B = -PmVec m (lam : ℂ) x y ∧
    eval ![x, y, 1] (foliationFm m hm lam).C =
      y * PmVec m (lam : ℂ) x y - x * QmVec m (lam : ℂ) x y := by
  have hP : eval ![x, y, 1] (homogenizeC m (pmPoly m lam)) +
      x * eval ![x, y, 1] (homogenizeC m (rmPoly m lam)) = PmVec m (lam : ℂ) x y := by
    rw [eval_homogenizeC_one, eval_homogenizeC_one]
    have hxm : x ^ m = x ^ (m - 1) * x := by rw [← pow_succ, show m - 1 + 1 = m by omega]
    simp only [pmPoly, rmPoly, PmVec, fmDy, eval₂_add, eval₂_sub, eval₂_mul,
      eval₂_pow, eval₂_C, eval₂_X, Complex.coe_algebraMap,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; rw [hxm]; ring
  have hQ : eval ![x, y, 1] (homogenizeC m (qmPoly m lam)) +
      y * eval ![x, y, 1] (homogenizeC m (rmPoly m lam)) = QmVec m (lam : ℂ) x y := by
    rw [eval_homogenizeC_one, eval_homogenizeC_one]
    have hx1 : x ^ (m - 1) = x ^ (m - 2) * x := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [qmPoly, rmPoly, QmVec, fmDx, eval₂_add, eval₂_sub, eval₂_mul,
      eval₂_pow, eval₂_C, eval₂_X, Complex.coe_algebraMap,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; rw [hx1]; field_simp [hm1]; ring
  simp only [foliationFm, map_add, map_sub, map_neg, map_mul, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul]
  refine ⟨hQ, by rw [hP], ?_⟩
  have hp_val : eval ![x, y, 1] (homogenizeC m (pmPoly m lam)) =
      PmVec m (lam : ℂ) x y - x * eval ![x, y, 1] (homogenizeC m (rmPoly m lam)) := by
    linear_combination hP
  have hq_val : eval ![x, y, 1] (homogenizeC m (qmPoly m lam)) =
      QmVec m (lam : ℂ) x y - y * eval ![x, y, 1] (homogenizeC m (rmPoly m lam)) := by
    linear_combination hQ
  rw [hp_val, hq_val]
  ring

lemma foliationFm_eval_Linf {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (X0 Y0 : ℂ) :
    eval ![X0, Y0, 0] (foliationFm m hm lam).A = (lam : ℂ) * X0 ^ (m - 1) * Y0 ^ 2 ∧
    eval ![X0, Y0, 0] (foliationFm m hm lam).B = -((lam : ℂ) * X0 ^ m * Y0) := by
  have hR : eval ![X0, Y0, 0] (homogenizeC m (rmPoly m lam)) =
      (lam : ℂ) * X0 ^ (m - 1) * Y0 := by
    rw [homogenizeC_eq_of_isHomogeneous m (rmPoly m lam)
      (rmPoly_isHomogeneous hm lam).totalDegree_le
      (C (lam : ℂ) * X 0 ^ (m - 1) * X 1)
      (by
        have h1 : (C (lam : ℂ) * (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ (m - 1)).IsHomogeneous
            (m - 1) := by
          simpa [zero_add, one_mul] using
            (isHomogeneous_C _ (lam : ℂ)).mul ((isHomogeneous_X ℂ (0 : Fin 3)).pow (m - 1))
        simpa [show m - 1 + 1 = m by omega] using h1.mul (isHomogeneous_X ℂ (1 : Fin 3)))
      (fun x y ↦ by simp [rmPoly, map_mul, map_pow, eval₂_C, eval₂_X])]
    simp [map_mul, map_pow, eval_C, eval_X]
  simp only [foliationFm, map_add, map_neg, map_mul, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
  rw [hR]
  refine ⟨by ring, ?_⟩
  have hm1 : X0 ^ m = X0 * X0 ^ (m - 1) := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  rw [hm1]; ring

lemma foliationFm_isSaturated {m : ℕ} (hm : 2 ≤ m) {lam : ℝ} (hlam : lam ≠ 0) :
    (foliationFm m hm lam).IsSaturated := by
  intro H hHA hHB _hHC
  by_contra hnu
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hAne : (foliationFm m hm lam).A ≠ 0 := by
    intro h0
    have h1 := congr_arg (eval ![(1 : ℂ), 1, 0]) h0
    rw [(foliationFm_eval_Linf hm lam 1 1).1, map_zero] at h1
    simp [hlamC] at h1
  rcases hHA with ⟨K, hAK⟩
  have hAK_ne : H * K ≠ 0 := hAK ▸ hAne
  obtain ⟨d, _, _, hHhom, _⟩ :=
    isHomogeneous_factors_of_mul (hAK ▸ (foliationFm m hm lam).homA) hAK_ne
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq] at hHhom
    have hHC : H = C (H.coeff 0) := by
      ext e; rw [coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · simp [Ne.symm he]
        by_contra hne'
        have hsum := hHhom hne'
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hsum
        simp at hsum
        apply he; ext i; fin_cases i <;> simp <;> omega
    have hc0 : H.coeff 0 ≠ 0 := fun h0 ↦
      left_ne_zero_of_mul hAK_ne (by rw [hHC, h0, map_zero])
    exact hnu (by rw [hHC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  let h : MvPolynomial (Fin 2) ℂ :=
    aeval ![X (0 : Fin 2), X (1 : Fin 2), (1 : MvPolynomial (Fin 2) ℂ)] H
  have hh_eval : ∀ x y : ℂ, eval ![x, y] h = eval ![x, y, 1] H := by
    intro x y; dsimp only [h]
    have hcomp : (eval ![x, y]).comp
        (aeval ![X (0 : Fin 2), X (1 : Fin 2), (1 : MvPolynomial (Fin 2) ℂ)]).toRingHom =
        eval ![x, y, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; fin_cases i <;> simp
    exact congr_arg (fun f : MvPolynomial (Fin 3) ℂ →+* ℂ ↦ f H) hcomp
  have h_root_sing : ∀ x y : ℂ, eval ![x, y] h = 0 →
      PmVec m (lam : ℂ) x y = 0 ∧ QmVec m (lam : ℂ) x y = 0 := by
    intro x y hxy
    rw [hh_eval] at hxy
    have hA0 : eval ![x, y, 1] (foliationFm m hm lam).A = 0 := by rw [hAK, map_mul, hxy, zero_mul]
    rcases hHB with ⟨L, hBL⟩
    have hB0 : eval ![x, y, 1] (foliationFm m hm lam).B = 0 := by rw [hBL, map_mul, hxy, zero_mul]
    rw [(foliationFm_eval_one hm lam x y).1] at hA0
    rw [(foliationFm_eval_one hm lam x y).2.1, neg_eq_zero] at hB0
    exact ⟨hB0, hA0⟩
  by_cases hy : ∀ e ∈ h.support, e 1 = 0
  · let px : Polynomial ℂ := aeval ![Polynomial.X, (0 : Polynomial ℂ)] h
    have hpx_eval : ∀ x : ℂ, px.eval x = eval ![x, 0] h := by
      intro x; dsimp only [px]
      have hcomp : (Polynomial.evalRingHom x).comp
          (aeval ![Polynomial.X, (0 : Polynomial ℂ)]).toRingHom = eval ![x, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; fin_cases i <;> simp
      exact congr_arg (fun f : MvPolynomial (Fin 2) ℂ →+* ℂ ↦ f h) hcomp
    have hh_indep : ∀ x y : ℂ, eval ![x, y] h = px.eval x := by
      intro x y
      rw [hpx_eval, eval_eq', eval_eq']
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      simp [hy e he]
    by_cases hdeg : px.natDegree = 0
    · have hpxC : px = Polynomial.C (px.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hHZ : H = C (px.coeff 0) * X 2 ^ d := by
        have hdiff : (H - C (px.coeff 0) * X 2 ^ d).IsHomogeneous d :=
          hHhom.sub (by
            simpa [zero_add, one_mul] using (isHomogeneous_C _ (px.coeff 0)).mul
              ((isHomogeneous_X ℂ 2).pow d))
        have h0 := eval_eq_zero_of_eval_one_eq_zero hdiff fun x y ↦ by
          rw [map_sub, ← hh_eval, hh_indep, hpxC, Polynomial.eval_C]; simp
        exact sub_eq_zero.mp h0
      have hA0 : eval ![(1 : ℂ), 1, 0] (foliationFm m hm lam).A = 0 := by
        rw [hAK, hHZ, map_mul, map_mul, map_pow, eval_X]
        simp [zero_pow (by omega : d ≠ 0)]
      rw [(foliationFm_eval_Linf hm lam 1 1).1] at hA0
      simp [hlamC] at hA0
    · obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root px (by
        intro h0
        have hnat := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        exact hdeg hnat)
      have hall : ∀ y : ℂ, PmVec m (lam : ℂ) x₀ y = 0 := fun y ↦
        (h_root_sing x₀ y (by rw [hh_indep]; exact hx₀)).1
      let py0 : Polynomial ℂ :=
        aeval ![Polynomial.C x₀, Polynomial.X]
          (MvPolynomial.map (algebraMap ℝ ℂ) (pmPoly m lam + X 0 * rmPoly m lam))
      have hpy0 : ∀ y : ℂ, py0.eval y = PmVec m (lam : ℂ) x₀ y := by
        intro y; dsimp only [py0, pmPoly, rmPoly, PmVec, fmDy]
        have hxm : x₀ ^ m = x₀ ^ (m - 1) * x₀ := by rw [← pow_succ, show m - 1 + 1 = m by omega]
        simp only [map_add, map_sub, map_mul, map_pow, map_C, map_X,
          aeval_C, aeval_X, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
          Complex.coe_algebraMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; rw [hxm]; ring
      have hpy0_eq : py0 = 0 := Polynomial.funext fun y ↦ by rw [hpy0, hall y, Polynomial.eval_zero]
      have hc_m : py0.coeff m = -(2 * ((m + 1 : ℕ) : ℂ)) := by
        dsimp only [py0, pmPoly, rmPoly]
        simp only [map_add, map_sub, map_mul, map_pow, map_C, map_X,
          aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.coe_algebraMap]
        have hne1 : m ≠ m - 1 := by omega
        have hne2 : m ≠ 1 := by omega
        have hne3 : m ≠ 0 := by omega
        simp only [Polynomial.algebraMap_eq, ← Polynomial.C_pow, ← Polynomial.C_mul,
          ← Polynomial.C_sub, ← Polynomial.C_add,
          Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X,
          ↓reduceIte, hne1, hne2, hne3]
        push_cast; ring
      rw [hpy0_eq, Polynomial.coeff_zero] at hc_m
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hm1)) hc_m.symm
  · push Not at hy
    obtain ⟨e₀, he₀, he₀1⟩ := hy
    let k : ℕ := (h.support.image (fun e ↦ e 1)).max' ⟨e₀ 1, Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩⟩
    have hk_pos : 1 ≤ k := by
      have hle : e₀ 1 ≤ k :=
        Finset.le_max' (h.support.image (fun e ↦ e 1)) (e₀ 1)
          (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩)
      omega
    let leadX : Polynomial ℂ :=
      ∑ e ∈ h.support.filter (fun e ↦ e 1 = k), Polynomial.C (h.coeff e) * Polynomial.X ^ (e 0)
    have hlead_ne : leadX ≠ 0 := by
      have hk_mem : k ∈ h.support.image (fun e ↦ e 1) := Finset.max'_mem _ _
      rcases Finset.mem_image.mp hk_mem with ⟨em, hem, hem1⟩
      intro h0
      have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (em 0)) h0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
      rw [Finset.sum_eq_single em] at hc
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
        simp only [↓reduceIte, mul_one] at hc
        exact MvPolynomial.mem_support_iff.mp hem hc
      · intro e he hne'
        rw [Finset.mem_filter] at he
        have he0_ne : e 0 ≠ em 0 := by
          intro hEq; apply hne'; ext i; fin_cases i
          · exact hEq
          · exact he.2.trans hem1.symm
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, he0_ne.symm]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_filter.mpr ⟨hem, hem1⟩
    let y0 : ℂ := (m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))
    let qmY0 : Polynomial ℂ :=
      ((m + 1 : ℕ) : ℂ) • Polynomial.X ^ m + (m : ℂ) • Polynomial.X ^ (m - 1) +
      Polynomial.C ((lam : ℂ) * y0 * (y0 - 1 / 2)) *
        (Polynomial.X ^ (m - 1) + Polynomial.C ((m : ℂ) / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m - 2))
    have hqmY0_eval : ∀ x : ℂ, qmY0.eval x = QmVec m (lam : ℂ) x y0 := by
      intro x; dsimp only [qmY0, QmVec, fmDx]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_smul, smul_eq_mul]
      have hx1 : x ^ (m - 1) = x ^ (m - 2) * x := by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
      rw [hx1]; ring
    have hqmY0_ne : qmY0 ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff m) h0
      rw [Polynomial.coeff_zero] at hc
      have hm1 : m ≠ m - 1 := by omega
      have hm2 : m ≠ m - 2 := by omega
      simp only [qmY0, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, smul_eq_mul, ↓reduceIte, hm1, hm2, mul_one, mul_zero,
        add_zero, zero_add] at hc
      exact (Nat.cast_ne_zero.mpr (by omega) : ((m + 1 : ℕ) : ℂ) ≠ 0) hc
    let gmP : Polynomial ℂ :=
      Polynomial.C (2 * ((m + 1 : ℕ) : ℂ)) * (2 • Polynomial.X ^ (m + 1) + 1) -
      Polynomial.C (lam : ℂ) * Polynomial.X * (2 • Polynomial.X + 1)
    have hgmP_eval : ∀ t : ℂ, gmP.eval t = gmPoly m (lam : ℂ) t := by
      intro t; dsimp only [gmP, gmPoly]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_smul, Polynomial.eval_one, smul_eq_mul]
      ring
    have hgmP_ne : gmP ≠ 0 := by
      intro h0
      have h1 := congr_arg (Polynomial.eval (0 : ℂ)) h0
      rw [hgmP_eval] at h1
      simp [gmPoly, zero_pow (by omega : m + 1 ≠ 0)] at h1
      exact (Nat.cast_ne_zero.mpr (by omega) : ((m + 1 : ℕ) : ℂ) ≠ 0) (by push_cast; exact h1)
    let badX : Set ℂ :=
      (leadX.roots.toFinset : Set ℂ) ∪ {0, -(m : ℂ) / ((m + 1 : ℕ) : ℂ)} ∪
      (qmY0.roots.toFinset : Set ℂ) ∪ (xParam m '' (gmP.roots.toFinset : Set ℂ))
    have hbad_fin : badX.Finite :=
      (((Finset.finite_toSet _).union (Set.Finite.insert _ (Set.finite_singleton _))).union
        (Finset.finite_toSet _)).union ((Finset.finite_toSet _).image _)
    obtain ⟨x₀, hx₀⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    have hlead_x₀ : leadX.eval x₀ ≠ 0 := fun h0 ↦
      hx₀.2 (Or.inl (Or.inl (Or.inl (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hlead_ne).mpr h0)))))
    have hx₀_ne0 : x₀ ≠ 0 := fun h0 ↦ hx₀.2 (Or.inl (Or.inl (Or.inr (Or.inl h0))))
    have hx₀_nem : x₀ ≠ -(m : ℂ) / ((m + 1 : ℕ) : ℂ) := fun h0 ↦
      hx₀.2 (Or.inl (Or.inl (Or.inr (Or.inr h0))))
    have hqm_x₀ : qmY0.eval x₀ ≠ 0 := fun h0 ↦
      hx₀.2 (Or.inl (Or.inr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqmY0_ne).mpr h0))))
    let py : Polynomial ℂ := aeval ![Polynomial.C x₀, Polynomial.X] h
    have hpy_eval : ∀ y : ℂ, py.eval y = eval ![x₀, y] h := by
      intro y; dsimp only [py]
      have hcomp : (Polynomial.evalRingHom y).comp
          (aeval ![Polynomial.C x₀, Polynomial.X]).toRingHom = eval ![x₀, y] := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; fin_cases i <;> simp
      exact congr_arg (fun f : MvPolynomial (Fin 2) ℂ →+* ℂ ↦ f h) hcomp
    have hpy_coeff_k : py.coeff k = leadX.eval x₀ := by
      dsimp only [py, leadX]
      rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Polynomial.eval_finsetSum]
      rw [← Finset.sum_filter_add_sum_filter_not h.support (fun e ↦ e 1 = k)]
      have hzero : ∑ e ∈ h.support.filter (fun e ↦ ¬ e 1 = k),
          ((algebraMap ℂ (Polynomial ℂ)) (h.coeff e) *
            ∏ i : Fin 2, (![Polynomial.C x₀, Polynomial.X] i) ^ e i).coeff k = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        rw [Finset.mem_filter] at he
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq,
          ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Ne.symm he.2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_filter] at he
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he.2, Polynomial.algebraMap_eq,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hpy_deg : py.degree ≠ 0 := by
      intro h0
      have hnat := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      have hck : py.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hpy_coeff_k] at hck
      exact hlead_x₀ hck
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root py hpy_deg
    have hPQ := h_root_sing x₀ y₀ (by rw [← hpy_eval]; exact hy₀)
    have hKm_zero : KmCof m (lam : ℂ) x₀ y₀ * fmPoly m x₀ y₀ = 0 := by
      rw [← (lemma_5_3_foliation_Fm_cofactor_origin hm).1 (lam : ℂ) x₀ y₀, hPQ.1, hPQ.2]
      ring
    rcases mul_eq_zero.mp hKm_zero with hKm0 | hfm0
    · unfold KmCof at hKm0
      have hy0_eq : y₀ = y0 := by
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 : x₀ + (m : ℂ) / ((m + 1 : ℕ) : ℂ) ≠ 0 := by
          intro heq
          apply hx₀_nem
          linear_combination heq
        rcases mul_eq_zero.mp hKm0 with hleft | hy
        · exfalso
          rcases mul_eq_zero.mp hleft with hleft2 | hx_add
          · rcases mul_eq_zero.mp hleft2 with hlam' | hxp
            · exact (mul_ne_zero hlamC hm1) hlam'
            · exact pow_ne_zero (m - 2) hx₀_ne0 hxp
          · exact h1 hx_add
        · exact sub_eq_zero.mp hy
      rw [hy0_eq, ← hqmY0_eval] at hPQ
      exact hqm_x₀ hPQ.2
    · obtain ⟨h00, _⟩ | ⟨t, hden, hxt, hyt⟩ :=
          lemma_5_2_param_surjective hm x₀ y₀ (Or.inl hx₀_ne0) hfm0
      · exact hx₀_ne0 h00
      · have hPfac := (prop_5_4_param_factorization hm (lam : ℂ) t hden).1
        rw [← hxt, ← hyt, hPQ.1] at hPfac
        have hy_ne : y₀ - y0 ≠ 0 := by
          intro h0
          have heq : y₀ = y0 := sub_eq_zero.mp h0
          rw [heq, ← hqmY0_eval] at hPQ
          exact hqm_x₀ hPQ.2
        have hgm0 : gmPoly m (lam : ℂ) t = 0 := by
          by_cases ht0 : t = 0
          · subst ht0
            have hxt0 : x₀ = -1 := by rw [hxt]; simp [xParam, zero_pow (by omega : m ≠ 0)]
            have hyt0 : y₀ = 0 := by rw [hyt]; simp [yParam]
            have hQ0 : QmVec m (lam : ℂ) (-1) 0 = -((-1 : ℂ) ^ (m - 1)) := by
              unfold QmVec fmDx
              have hm1 : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m - 1) * (-1) := by
                rw [← pow_succ, show m - 1 + 1 = m by omega]
              rw [hm1]; push_cast; ring
            rw [hxt0, hyt0, hQ0] at hPQ
            exact absurd hPQ.2 (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
          · have h1 : -(x₀ ^ (m - 1)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx₀_ne0)
            have h2 : t ^ (m - 1) / (1 + 2 * t ^ (m + 1)) ≠ 0 :=
              div_ne_zero (pow_ne_zero _ ht0) hden
            have hprod : (-(x₀ ^ (m - 1)) * (y₀ - y0) * (t ^ (m - 1) / (1 + 2 * t ^ (m + 1)))) *
                gmPoly m (lam : ℂ) t = 0 := by
              simpa [y0] using hPfac.symm
            exact (mul_eq_zero.mp hprod).resolve_left
              (mul_ne_zero (mul_ne_zero h1 hy_ne) h2)
        have ht_mem : t ∈ gmP.roots.toFinset :=
          Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hgmP_ne).mpr (by rw [Polynomial.IsRoot, hgmP_eval]; exact hgm0))
        exact hx₀.2 (Or.inr ⟨t, ht_mem, hxt.symm⟩)

private lemma FmHom_eval_one (m : ℕ) (x y : ℂ) :
    eval ![x, y, 1] (FmHom m) = fmPoly m x y := by
  simp only [FmHom, fmPoly, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul]
  ring

private lemma FmHom_pderiv_eval_one {m : ℕ} (hm : 2 ≤ m) (x y : ℂ) :
    eval ![x, y, 1] (pderiv 0 (FmHom m)) = fmDx m x y ∧
    eval ![x, y, 1] (pderiv 1 (FmHom m)) = fmDy m x y ∧
    eval ![x, y, 1] (pderiv 2 (FmHom m)) = x ^ m - y ^ m := by
  have h0 : pderiv (0 : Fin 3) (FmHom m) =
      (m : MvPolynomial (Fin 3) ℂ) * X 2 * X 0 ^ (m - 1) +
      ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * X 0 ^ m := by
    unfold FmHom
    rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from rfl]
    simp only [map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      Pi.single_apply, ↓reduceIte, (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (1 : Fin 3) ≠ 0), Nat.add_sub_cancel]
    push_cast; ring
  have h1 : pderiv (1 : Fin 3) (FmHom m) =
      -(m : MvPolynomial (Fin 3) ℂ) * X 2 * X 1 ^ (m - 1) +
      2 * ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℂ) * X 1 ^ m := by
    unfold FmHom
    rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from rfl]
    simp only [map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      Pi.single_apply, ↓reduceIte, (by decide : (2 : Fin 3) ≠ 1),
      (by decide : (0 : Fin 3) ≠ 1), Nat.add_sub_cancel]
    push_cast; ring
  have h2 : pderiv (2 : Fin 3) (FmHom m) = X 0 ^ m - X 1 ^ m := by
    unfold FmHom
    rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from rfl]
    simp only [map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X,
      Pi.single_apply, ↓reduceIte, (by decide : (0 : Fin 3) ≠ 2),
      (by decide : (1 : Fin 3) ≠ 2)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    simp only [fmDx, map_add, map_mul, map_pow, map_natCast, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  · rw [h1]
    simp only [fmDy, map_add, map_neg, map_mul, map_pow, map_natCast, map_ofNat, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  · rw [h2]
    simp only [map_sub, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]

/-- **Lemma 5.3 (Projective Curve Invariance)**: `FmHom m` is invariant under `foliationFm m lam`. -/
theorem foliationFm_invariant_FmHom {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    (foliationFm m hm lam).IsInvariantCurve (FmHom m) := by
  let ω := foliationFm m hm lam
  let F := FmHom m
  have hFhom := FmHom_isHomogeneous hm
  let kmPoly : MvPolynomial (Fin 2) ℝ :=
    C (lam * ((m + 1 : ℕ) : ℝ)) * X 0 ^ (m - 2) *
      (X 0 + C ((m : ℝ) / ((m + 1 : ℕ) : ℝ))) *
      (X 1 - C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))))
  have hkm_deg : kmPoly.totalDegree ≤ m := by
    unfold kmPoly
    have h1 : (C (lam * ((m + 1 : ℕ) : ℝ)) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ (m - 2)).totalDegree ≤
        m - 2 := le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_pow_le' 0 (m - 2))
    have h2 : (X 0 + C ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      le_trans (totalDegree_add _ _) (max_le (by simpa using totalDegree_X_pow_le' 0 1) (by simp))
    have h3 : (X 1 - C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      le_trans (totalDegree_sub _ _) (max_le (by simpa using totalDegree_X_pow_le' 1 1) (by simp))
    refine le_trans (totalDegree_mul _ _) ?_
    refine le_trans (add_le_add (le_trans (totalDegree_mul _ _) (add_le_add h1 h2)) h3) ?_
    omega
  let k1Poly : MvPolynomial (Fin 2) ℝ :=
    -C ((m + 1 : ℕ) : ℝ) * pmPoly m lam +
    C (lam * ((m + 1 : ℕ) : ℝ)) * X 0 ^ (m - 1) *
      (C ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * X 1 -
       C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) * X 0 -
       C ((m : ℝ) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
  let k2Poly : MvPolynomial (Fin 2) ℝ :=
    -C ((m + 1 : ℕ) : ℝ) * qmPoly m lam +
    C (lam * ((m + 1 : ℕ) : ℝ)) * X 0 ^ (m - 2) * X 1 *
      (C ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * X 1 -
       C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) * X 0 -
       C ((m : ℝ) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
  have hk1_deg : k1Poly.totalDegree ≤ m := by
    unfold k1Poly
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · rw [neg_mul, totalDegree_neg]
      exact le_trans (totalDegree_C_mul_le _ _) (pmPoly_totalDegree hm lam)
    · refine le_trans (totalDegree_mul _ _) ?_
      have h1 : (C (lam * ((m + 1 : ℕ) : ℝ)) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ (m - 1)).totalDegree ≤
          m - 1 := le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_pow_le' 0 (m - 1))
      have h2 : (C ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * X 1 -
          C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) * X 0 -
          C ((m : ℝ) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        le_trans (totalDegree_sub _ _) (max_le
          (le_trans (totalDegree_sub _ _) (max_le
            (le_trans (totalDegree_C_mul_le _ _) (by simpa using totalDegree_X_pow_le' 1 1))
            (le_trans (totalDegree_C_mul_le _ _) (by simpa using totalDegree_X_pow_le' 0 1))))
          (by simp))
      omega
  have hk2_deg : k2Poly.totalDegree ≤ m := by
    unfold k2Poly
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · rw [neg_mul, totalDegree_neg]
      exact le_trans (totalDegree_C_mul_le _ _) (qmPoly_totalDegree hm lam)
    · refine le_trans (totalDegree_mul _ _) ?_
      have h1 : (C (lam * ((m + 1 : ℕ) : ℝ)) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ (m - 2) *
          (X 1 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ m - 1 := by
        refine le_trans (totalDegree_mul _ _) ?_
        have ha : (C (lam * ((m + 1 : ℕ) : ℝ)) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ (m - 2)).totalDegree ≤
            m - 2 := le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_pow_le' 0 (m - 2))
        have hb : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simpa using totalDegree_X_pow_le' 1 1
        omega
      have h2 : (C ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * X 1 -
          C ((m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) * X 0 -
          C ((m : ℝ) ^ 2 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        le_trans (totalDegree_sub _ _) (max_le
          (le_trans (totalDegree_sub _ _) (max_le
            (le_trans (totalDegree_C_mul_le _ _) (by simpa using totalDegree_X_pow_le' 1 1))
            (le_trans (totalDegree_C_mul_le _ _) (by simpa using totalDegree_X_pow_le' 0 1))))
          (by simp))
      omega
  have hk1_eval : ∀ x y : ℂ, eval ![x, y, 1] (homogenizeC m k1Poly) =
      -((m + 1 : ℕ) : ℂ) * PmVec m (lam : ℂ) x y + x * KmCof m (lam : ℂ) x y := by
    intro x y
    rw [eval_homogenizeC_one]
    have hx1 : x ^ (m - 1) = x ^ (m - 2) * x := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
    have hx2 : x ^ m = x ^ (m - 2) * x ^ 2 := by rw [← pow_add, show m - 2 + 2 = m by omega]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [k1Poly, pmPoly, PmVec, fmDy, KmCof, eval₂_add, eval₂_sub, eval₂_neg, eval₂_mul,
      eval₂_pow, eval₂_C, eval₂_X, Complex.coe_algebraMap,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    rw [hx1, hx2]
    field_simp [hm1]
    ring
  have hk2_eval : ∀ x y : ℂ, eval ![x, y, 1] (homogenizeC m k2Poly) =
      -((m + 1 : ℕ) : ℂ) * QmVec m (lam : ℂ) x y + y * KmCof m (lam : ℂ) x y := by
    intro x y
    rw [eval_homogenizeC_one]
    have hx1 : x ^ (m - 1) = x ^ (m - 2) * x := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [k2Poly, qmPoly, QmVec, fmDx, KmCof, eval₂_add, eval₂_sub, eval₂_neg, eval₂_mul,
      eval₂_pow, eval₂_C, eval₂_X, Complex.coe_algebraMap,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    rw [hx1]
    field_simp [hm1]
    ring
  have hkm_eval : ∀ x y : ℂ, eval ![x, y, 1] (homogenizeC m kmPoly) = KmCof m (lam : ℂ) x y := by
    intro x y
    rw [eval_homogenizeC_one]
    simp only [kmPoly, KmCof, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      Complex.coe_algebraMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  have heul_aff : ∀ x y : ℂ,
      x * fmDx m x y + y * fmDy m x y + (x ^ m - y ^ m) = ((m + 1 : ℕ) : ℂ) * fmPoly m x y := by
    intro x y
    have h := congr_arg (eval ![x, y, 1]) (prop_5_1_euler_homogeneous F (m + 1) hFhom)
    rw [Fin.sum_univ_three] at h
    simp only [map_add, map_mul, map_natCast, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul] at h
    rw [FmHom_eval_one, (FmHom_pderiv_eval_one hm x y).1, (FmHom_pderiv_eval_one hm x y).2.1,
      (FmHom_pderiv_eval_one hm x y).2.2] at h
    exact h
  have hdeg_LHS : ∀ (P Q : MvPolynomial (Fin 3) ℂ),
      P.IsHomogeneous (m + 1) → Q.IsHomogeneous m → (P * Q).IsHomogeneous (2 * m + 1) := by
    intro P Q hP hQ
    rw [show 2 * m + 1 = (m + 1) + m by omega]
    exact hP.mul hQ
  have hdeg_RHS : ∀ K : MvPolynomial (Fin 2) ℝ, K.totalDegree ≤ m →
      (homogenizeC m K * F).IsHomogeneous (2 * m + 1) := by
    intro K hK
    rw [show 2 * m + 1 = m + (m + 1) by omega]
    exact (isHomogeneous_homogenizeC m K hK).mul hFhom
  have hp0_hom : (pderiv (0 : Fin 3) F).IsHomogeneous m := by
    have := MvPolynomial.IsHomogeneous.pderiv (i := (0 : Fin 3)) hFhom
    simpa [Nat.add_sub_cancel] using this
  have hp1_hom : (pderiv (1 : Fin 3) F).IsHomogeneous m := by
    have := MvPolynomial.IsHomogeneous.pderiv (i := (1 : Fin 3)) hFhom
    simpa [Nat.add_sub_cancel] using this
  have hp2_hom : (pderiv (2 : Fin 3) F).IsHomogeneous m := by
    have := MvPolynomial.IsHomogeneous.pderiv (i := (2 : Fin 3)) hFhom
    simpa [Nat.add_sub_cancel] using this
  refine ⟨⟨homogenizeC m k1Poly, ?_⟩, ⟨homogenizeC m k2Poly, ?_⟩, ⟨homogenizeC m kmPoly, ?_⟩⟩
  · rw [mul_comm F]
    have hD : (ω.B * pderiv 2 F - ω.C * pderiv 1 F - homogenizeC m k1Poly * F).IsHomogeneous
        (2 * m + 1) :=
      ((hdeg_LHS ω.B _ ω.homB hp2_hom).sub (hdeg_LHS ω.C _ ω.homC hp1_hom)).sub
        (hdeg_RHS k1Poly hk1_deg)
    refine sub_eq_zero.mp (eval_eq_zero_of_eval_one_eq_zero hD fun x y ↦ ?_)
    dsimp only [F]
    simp only [map_sub, map_mul, (foliationFm_eval_one hm lam x y).2.1,
      (foliationFm_eval_one hm lam x y).2.2, (FmHom_pderiv_eval_one hm x y).2.1,
      (FmHom_pderiv_eval_one hm x y).2.2, hk1_eval, FmHom_eval_one]
    have hcof := (lemma_5_3_foliation_Fm_cofactor_origin hm).1 (lam : ℂ) x y
    have heul := heul_aff x y
    linear_combination -PmVec m (lam : ℂ) x y * heul + x * hcof
  · rw [mul_comm F]
    have hD : (ω.C * pderiv 0 F - ω.A * pderiv 2 F - homogenizeC m k2Poly * F).IsHomogeneous
        (2 * m + 1) :=
      ((hdeg_LHS ω.C _ ω.homC hp0_hom).sub (hdeg_LHS ω.A _ ω.homA hp2_hom)).sub
        (hdeg_RHS k2Poly hk2_deg)
    refine sub_eq_zero.mp (eval_eq_zero_of_eval_one_eq_zero hD fun x y ↦ ?_)
    dsimp only [F]
    simp only [map_sub, map_mul, (foliationFm_eval_one hm lam x y).1,
      (foliationFm_eval_one hm lam x y).2.2, (FmHom_pderiv_eval_one hm x y).1,
      (FmHom_pderiv_eval_one hm x y).2.2, hk2_eval, FmHom_eval_one]
    have hcof := (lemma_5_3_foliation_Fm_cofactor_origin hm).1 (lam : ℂ) x y
    have heul := heul_aff x y
    linear_combination -QmVec m (lam : ℂ) x y * heul + y * hcof
  · rw [mul_comm F]
    have hD : (ω.A * pderiv 1 F - ω.B * pderiv 0 F - homogenizeC m kmPoly * F).IsHomogeneous
        (2 * m + 1) :=
      ((hdeg_LHS ω.A _ ω.homA hp1_hom).sub (hdeg_LHS ω.B _ ω.homB hp0_hom)).sub
        (hdeg_RHS kmPoly hkm_deg)
    refine sub_eq_zero.mp (eval_eq_zero_of_eval_one_eq_zero hD fun x y ↦ ?_)
    dsimp only [F]
    simp only [map_sub, map_mul, (foliationFm_eval_one hm lam x y).1,
      (foliationFm_eval_one hm lam x y).2.1, (FmHom_pderiv_eval_one hm x y).1,
      (FmHom_pderiv_eval_one hm x y).2.1, hkm_eval, FmHom_eval_one]
    have hcof := (lemma_5_3_foliation_Fm_cofactor_origin hm).1 (lam : ℂ) x y
    linear_combination hcof

/-! ## 3. Non-Dicriticality on `L_∞` and Smooth Singularities via Algebraic Resonance Avoidance -/

lemma foliationFm_Linf_empty {m : ℕ} (hm : 2 ≤ m) {lam : ℝ} (hlam : lam ≠ 0)
    (p : Fin 3 → ℂ) (hp_ne : p ≠ 0) (hp2 : p 2 = 0)
    (hF : eval p (FmHom m) = 0) (hA : eval p (foliationFm m hm lam).A = 0) : False := by
  have hXY : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hp_ne; ext i; fin_cases i <;> [exact h.1; exact h.2; exact hp2]
  have hp_eq : p = ![p 0, p 1, 0] := by ext i; fin_cases i <;> simp [hp2]
  rw [hp_eq] at hF hA
  have hF' : p 0 ^ (m + 1) + 2 * p 1 ^ (m + 1) = 0 := by
    simpa [FmHom, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, zero_add] using hF
  rw [(foliationFm_eval_Linf hm lam (p 0) (p 1)).1] at hA
  have hdisj := lemma_5_3_Linf_disjoint hm (lam : ℂ) (p 0) (p 1)
    (Complex.ofReal_ne_zero.mpr hlam) hXY hF'
  have h0 : (lam : ℂ) * p 0 ^ (m - 1) * p 1 = 0 := by
    by_cases hp1 : p 1 = 0
    · simp [hp1]
    · exact (mul_eq_zero.mp (by linear_combination hA :
        ((lam : ℂ) * p 0 ^ (m - 1) * p 1) * p 1 = 0)).resolve_right hp1
  exact hdisj h0

/-- **Proposition 5.4 (Algebraic Resonance Avoidance)**: For every `m ≥ 2`, there exists
`lam ∈ (0, 2(m + 1))` such that at **every** smooth singularity `(x₀, y₀) ∈ C_m \ {(0, 0)}`
of `𝒳_m(λ)`, the Jacobian determinant is nonzero (`jacDet ≠ 0`) and the eigenvalue ratio
`ρ = μ_tang / μ_norm` satisfies `ρ ∉ ℚ_{≥ 0}`. -/
theorem exists_good_lam_smooth_nondicritical {m : ℕ} (hm : 2 ≤ m) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 2 * ((m + 1 : ℕ) : ℝ) ∧
      ∀ t : ℂ, 1 + 2 * t ^ (m + 1) ≠ 0 → gmPoly m (lam : ℂ) t = 0 →
        KmTilde m (xParam m t) (yParam m t) ≠ 0 ∧
        (∀ q : ℚ, 0 ≤ q →
          divYm m (xParam m t) (yParam m t) / KmTilde m (xParam m t) (yParam m t) - 1 ≠ (q : ℂ)) := by
  let S : Polynomial ℂ := 1 + 2 • Polynomial.X ^ (m + 1)
  let Xn : Polynomial ℂ := Polynomial.X ^ m - 1
  let Dpoly : Polynomial ℂ :=
    ((m + 1 : ℕ) : ℂ) •
      (((m + 1 : ℕ) : ℂ) • Polynomial.X * Xn ^ 2 +
        ((m : ℂ) • Polynomial.X - Polynomial.C ((m : ℂ) / 2)) * Xn * S -
        Polynomial.C ((m : ℂ) ^ 2 / (2 * ((m + 1 : ℕ) : ℂ))) * S ^ 2)
  let Npoly : Polynomial ℂ :=
    S * ((Polynomial.C (((m : ℂ) - 1) / 2) - Polynomial.X) * Xn +
      Polynomial.C ((m : ℂ) ^ 2 / (2 * ((m + 1 : ℕ) : ℂ))) * S)
  have hS_deg : S.degree ≠ 0 := by
    intro h0
    have hnat := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have hc : S.coeff (m + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [S, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_smul,
      Polynomial.coeff_X_pow, ↓reduceIte] at hc
    have hm0 : (m + 1 : ℕ) ≠ 0 := by omega
    simp [hm0] at hc
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root S hS_deg
  have hSω : S.eval ω = 0 := hω
  have hω_eq : 2 * ω ^ (m + 1) + 1 = 0 := by
    simpa [S, smul_eq_mul, add_comm] using hω
  have hω_ne : ω ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : m + 1 ≠ 0)] at hω_eq; norm_num at hω_eq
  have hωm_ne : ω ^ m - 1 ≠ 0 := by
    intro h0
    have h1 : ω ^ m = 1 := sub_eq_zero.mp h0
    have h2 : 2 * ω + 1 = 0 := by rw [pow_succ, h1, one_mul] at hω_eq; exact hω_eq
    have hω_val : ω = -(1 : ℂ) / 2 := by linear_combination h2 / 2
    have hnorm := congr_arg norm h1
    rw [norm_pow, norm_one, hω_val] at hnorm
    have : ‖-(1 : ℂ) / 2‖ = 1 / 2 := by norm_num
    rw [this] at hnorm
    have hlt : ((1 : ℝ) / 2) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ω : Dpoly.eval ω ≠ 0 := by
    simp only [Dpoly, Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      hSω, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero, smul_eq_mul]
    have hXn : Xn.eval ω = ω ^ m - 1 := by simp [Xn]
    rw [hXn]
    exact mul_ne_zero hm1 (mul_ne_zero (mul_ne_zero hm1 hω_ne) (pow_ne_zero 2 hωm_ne))
  have hD_ne : Dpoly ≠ 0 := fun h0 ↦ hD_ω (by rw [h0, Polynomial.eval_zero])
  have hN_ne : Npoly ≠ 0 := by
    intro h0
    have hmul0 : S * ((Polynomial.C (((m : ℂ) - 1) / 2) - Polynomial.X) * Xn +
        Polynomial.C ((m : ℂ) ^ 2 / (2 * ((m + 1 : ℕ) : ℂ))) * S) = 0 := h0
    have hS_ne : S ≠ 0 := by
      intro hs
      have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (m + 1)) hs
      have hm0 : (m + 1 : ℕ) ≠ 0 := by omega
      simp only [S, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_smul,
        Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_zero, hm0, zero_add] at hc
      norm_num at hc
    have hfac0 := (mul_eq_zero.mp hmul0).resolve_left hS_ne
    have hev := congr_arg (Polynomial.eval ω) hfac0
    simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    rw [hSω, mul_zero, add_zero] at hev
    have hXn : Xn.eval ω = ω ^ m - 1 := by simp [Xn]
    rw [hXn] at hev
    have hdiff : ((m : ℂ) - 1) / 2 - ω ≠ 0 := by
      intro heq
      have hω_re : ω = ((m : ℂ) - 1) / 2 := by linear_combination -heq
      have hpos : (0 : ℝ) < 2 * (((m : ℝ) - 1) / 2) ^ (m + 1) + 1 := by
        have : (0 : ℝ) ≤ ((m : ℝ) - 1) / 2 := by
          have : (2 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        positivity
      have heqC : ((2 * (((m : ℝ) - 1) / 2) ^ (m + 1) + 1 : ℝ) : ℂ) = 0 := by
        push_cast; rw [← hω_re]; exact hω_eq
      have heqR : (2 * (((m : ℝ) - 1) / 2) ^ (m + 1) + 1 : ℝ) = 0 :=
        Complex.ofReal_eq_zero.mp heqC
      linarith
    exact (mul_ne_zero hdiff hωm_ne) hev
  let Pq (q : ℚ) : Polynomial ℂ :=
    Npoly - Polynomial.C ((q : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)) * Dpoly
  have hPq_ne : ∀ q : ℚ, 0 ≤ q → Pq q ≠ 0 := by
    intro q _hq h0
    by_cases hqm : (q : ℂ) = 1 / ((m + 1 : ℕ) : ℂ)
    · dsimp only [Pq] at h0
      rw [hqm, sub_self, Polynomial.C_0, zero_mul, sub_zero] at h0
      exact hN_ne h0
    · have hev := congr_arg (Polynomial.eval ω) h0
      simp only [Pq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_zero] at hev
      have hNω : Npoly.eval ω = 0 := by simp [Npoly, hSω]
      rw [hNω, zero_sub, neg_eq_zero] at hev
      exact (mul_ne_zero (sub_ne_zero.mpr hqm) hD_ω) hev
  let lamOf (t : ℂ) : ℝ :=
    (2 * ((m + 1 : ℕ) : ℂ) * (2 * t ^ (m + 1) + 1) / (t * (2 * t + 1))).re
  let badT_q (q : ℚ) : Set ℂ :=
    if hq : 0 ≤ q then ((Pq q).roots.toFinset : Set ℂ) else ∅
  let E : Set ℝ :=
    (lamOf '' (Dpoly.roots.toFinset : Set ℂ)) ∪
    ⋃ q : ℚ, lamOf '' (badT_q q)
  have hE_count : E.Countable := by
    refine Set.Countable.union ((Finset.countable_toSet _).image _) ?_
    refine Set.countable_iUnion fun q ↦ ?_
    by_cases hq : 0 ≤ q
    · simp only [badT_q, hq, ↓reduceDIte]
      exact (Finset.countable_toSet _).image _
    · simp [badT_q, hq]
  obtain ⟨lam, hlam_mem, hlam_notE⟩ :=
    (prop_5_4_and_theorem_1_3_part2 hm).2 (2 * ((m + 1 : ℕ) : ℝ)) (by positivity) E hE_count
  refine ⟨lam, hlam_mem.1, hlam_mem.2, fun t hden hgm ↦ ?_⟩
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlam_mem.1)
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0] at hgm
    simp only [gmPoly, zero_pow (by omega : m + 1 ≠ 0), mul_zero, zero_mul, sub_zero,
      mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hgm
    rcases hgm with h | h
    · exact hm1 h
    · norm_num at h
  have h2t1 : 2 * t + 1 ≠ 0 := by
    intro h0
    unfold gmPoly at hgm
    rw [h0, mul_zero, sub_zero] at hgm
    have hS0 : 2 * t ^ (m + 1) + 1 = 0 :=
      (mul_eq_zero.mp hgm).resolve_left (mul_ne_zero (by norm_num) hm1)
    rw [add_comm] at hS0
    exact hden hS0
  have hlam_eq : lam = lamOf t := by
    have hgm' : (lam : ℂ) * (t * (2 * t + 1)) = 2 * ((m + 1 : ℕ) : ℂ) * (2 * t ^ (m + 1) + 1) := by
      unfold gmPoly at hgm; linear_combination -hgm
    have hlamC : (lam : ℂ) =
        2 * ((m + 1 : ℕ) : ℂ) * (2 * t ^ (m + 1) + 1) / (t * (2 * t + 1)) := by
      rw [eq_div_iff (mul_ne_zero ht0 h2t1)]
      exact hgm'
    dsimp only [lamOf]
    rw [← hlamC, Complex.ofReal_re]
  have hS_eq : S.eval t = 1 + 2 * t ^ (m + 1) := by simp [S]
  have hXn_eq : Xn.eval t = t ^ m - 1 := by simp [Xn]
  have hD_rel : (1 + 2 * t ^ (m + 1)) ^ 2 *
      (((m + 1 : ℕ) : ℂ) * KmTilde m (xParam m t) (yParam m t)) =
      (xParam m t) ^ (m - 2) * Dpoly.eval t := by
    have h2m_ne : (2 : ℂ) ^ m - 1 ≠ 0 := by
      intro h0
      have hn := congr_arg norm (sub_eq_zero.mp h0)
      simp only [norm_pow, Complex.norm_ofNat, norm_one] at hn
      have hgt : (1 : ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hK := (prop_5_4_div_and_asymp hm (xParam m t) t 1 2 one_ne_zero (by norm_num)
      (by norm_num) h2m_ne).2.1
    change KmTilde m (xParam m t) (t * xParam m t) = _ at hK
    have hy_eq : yParam m t = t * xParam m t := rfl
    have hinner : (1 + 2 * t ^ (m + 1)) ^ 2 *
        (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * t * xParam m t ^ 2 +
          ((m : ℂ) * t - (m : ℂ) / 2) * xParam m t -
          (m : ℂ) ^ 2 / (2 * ((m + 1 : ℕ) : ℂ)))) = Dpoly.eval t := by
      simp only [Dpoly, Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        smul_eq_mul, hS_eq, hXn_eq, xParam]
      set d : ℂ := 1 + 2 * t ^ (m + 1)
      set u : ℂ := t ^ m - 1
      set M : ℂ := ((m + 1 : ℕ) : ℂ)
      have hd : d ≠ 0 := hden
      have hM : M ≠ 0 := hm1
      field_simp [hd, hM]
    rw [hy_eq, hK, ← hinner]
    ring
  have hN_rel : (1 + 2 * t ^ (m + 1)) ^ 2 *
      (((m + 1 : ℕ) : ℂ) * divYm m (xParam m t) (yParam m t) -
        ((m + 2 : ℕ) : ℂ) * KmTilde m (xParam m t) (yParam m t)) =
      (xParam m t) ^ (m - 2) * Npoly.eval t := by
    have h2m_ne : (2 : ℂ) ^ m - 1 ≠ 0 := by
      intro h0
      have hn := congr_arg norm (sub_eq_zero.mp h0)
      simp only [norm_pow, Complex.norm_ofNat, norm_one] at hn
      have hgt : (1 : ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hN := (prop_5_4_div_and_asymp hm (xParam m t) t 1 2 one_ne_zero (by norm_num)
      (by norm_num) h2m_ne).2.2.1
    have hy_eq : yParam m t = t * xParam m t := rfl
    have hinner : (1 + 2 * t ^ (m + 1)) ^ 2 *
        ((((m : ℂ) - 1) / 2 - t) * xParam m t + (m : ℂ) ^ 2 / (2 * ((m + 1 : ℕ) : ℂ))) =
        Npoly.eval t := by
      simp only [Npoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, hS_eq, hXn_eq, xParam]
      set d : ℂ := 1 + 2 * t ^ (m + 1)
      set u : ℂ := t ^ m - 1
      set M : ℂ := ((m + 1 : ℕ) : ℂ)
      have hd : d ≠ 0 := hden
      have hM : M ≠ 0 := hm1
      field_simp [hd, hM]
    rw [hy_eq, hN, ← hinner]
    ring
  have hx_ne : xParam m t ≠ 0 := by
    intro h0
    unfold xParam at h0
    have htm : t ^ m = 1 := sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hden)
    have hgm' : 2 * ((m + 1 : ℕ) : ℂ) * (2 * t + 1) - (lam : ℂ) * t * (2 * t + 1) = 0 := by
      unfold gmPoly at hgm
      rw [pow_succ, htm, one_mul] at hgm
      exact hgm
    have hfac : (2 * ((m + 1 : ℕ) : ℂ) - (lam : ℂ) * t) * (2 * t + 1) = 0 := by
      linear_combination hgm'
    have ht_val : (lam : ℂ) * t = 2 * ((m + 1 : ℕ) : ℂ) := by
      have := (mul_eq_zero.mp hfac).resolve_right h2t1
      linear_combination -this
    have ht_real : t = ((2 * ((m + 1 : ℕ) : ℝ) / lam : ℝ) : ℂ) := by
      push_cast at ht_val ⊢
      rw [eq_div_iff hlam_ne, mul_comm]
      exact ht_val
    have hnorm := congr_arg norm htm
    rw [norm_pow, norm_one, ht_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by positivity) hlam_mem.1)] at hnorm
    have hgt1 : 1 < 2 * ((m + 1 : ℕ) : ℝ) / lam := by
      rw [one_lt_div hlam_mem.1]; exact hlam_mem.2
    have hpow_gt : 1 < (2 * ((m + 1 : ℕ) : ℝ) / lam) ^ m := one_lt_pow₀ hgt1 (by omega)
    linarith
  have hD_t : Dpoly.eval t ≠ 0 := fun h0 ↦
    hlam_notE (Or.inl ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr h0),
      hlam_eq.symm⟩)
  have hKm_ne : KmTilde m (xParam m t) (yParam m t) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero] at hD_rel
    exact (mul_ne_zero (pow_ne_zero _ hx_ne) hD_t) hD_rel.symm
  refine ⟨hKm_ne, fun q hq hrho ↦ ?_⟩
  have hPq_t : (Pq q).eval t = 0 := by
    have hrat : divYm m (xParam m t) (yParam m t) =
        ((q : ℂ) + 1) * KmTilde m (xParam m t) (yParam m t) := by
      have hdiv : divYm m (xParam m t) (yParam m t) / KmTilde m (xParam m t) (yParam m t) =
          (q : ℂ) + 1 := by linear_combination hrho
      exact (div_eq_iff hKm_ne).mp hdiv
    have h1 : ((m + 1 : ℕ) : ℂ) * divYm m (xParam m t) (yParam m t) -
        ((m + 2 : ℕ) : ℂ) * KmTilde m (xParam m t) (yParam m t) =
        ((q : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)) *
          (((m + 1 : ℕ) : ℂ) * KmTilde m (xParam m t) (yParam m t)) := by
      rw [hrat]
      have hcast : ((m + 2 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [hm1]
      ring
    have h2 : (xParam m t) ^ (m - 2) * (Pq q).eval t = 0 := by
      simp only [Pq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      rw [mul_sub, ← hN_rel, ← mul_assoc, mul_comm ((xParam m t) ^ (m - 2)), mul_assoc, ← hD_rel]
      rw [h1]
      ring
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hx_ne)
  exact hlam_notE (Or.inr (Set.mem_iUnion.mpr ⟨q, t, by
    simp only [badT_q, hq, ↓reduceDIte]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hPq_ne q hq)).mpr hPq_t), hlam_eq.symm⟩))

end LogarithmicRigidity
