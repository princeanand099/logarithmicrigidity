/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section3AlgebraicCoreA

/-!
# Section3AlgebraicCore

Supporting lemmas for `Section3AlgebraicCore`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 3. Homogeneous 3-Variable Lift and Full Deduction of `ω.IsLogarithmic` -/

/-- Dehomogenization of `ℂ[X, Y, Z]` at `X_2 = 1` into `ℂ[x, y]`. -/
noncomputable def dehomogZ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![X 0, X 1, 1]

lemma dehomogZ_pderiv0 (P : MvPolynomial (Fin 3) ℂ) :
    dehomogZ (pderiv 0 P) = pderiv 0 (dehomogZ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogZ]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul dehomogZ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ha]
    fin_cases j <;> simp [dehomogZ]

lemma dehomogZ_pderiv1 (P : MvPolynomial (Fin 3) ℂ) :
    dehomogZ (pderiv 1 P) = pderiv 1 (dehomogZ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogZ]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul dehomogZ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ha]
    fin_cases j <;> simp [dehomogZ]

/-- Homogenization of `f ∈ ℂ[x, y]` of degree `≤ d` into `ℂ[X, Y, Z]`. -/
noncomputable def homogC3 (d : ℕ) (f : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ e ∈ f.support,
    monomial
      (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (d - (e 0 + e 1)))
      (f.coeff e)

lemma homogC3_isHomogeneous (d : ℕ) (f : MvPolynomial (Fin 2) ℂ) (hdeg : f.totalDegree ≤ d) :
    (homogC3 d f).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have he_le : e 0 + e 1 ≤ d := by
    have h1 : e.sum (fun _ n ↦ n) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
    have hsum : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  refine isHomogeneous_monomial _ ?_
  change (Finsupp.single (0 : Fin 3) (e 0) + Finsupp.single 1 (e 1) +
    Finsupp.single 2 (d - (e 0 + e 1))).sum (fun _ n ↦ n) = d
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
  omega

lemma dehomogZ_homogC3 (d : ℕ) (f : MvPolynomial (Fin 2) ℂ) :
    dehomogZ (homogC3 d f) = f := by
  unfold homogC3
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [dehomogZ, aeval_monomial, algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, add_zero, zero_add]
  have hmon : monomial e (f.coeff e) = C (f.coeff e) * (X 0 ^ e 0 * X 1 ^ e 1) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  exact hmon.symm

lemma coeff_dehomogZ_of_homog {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (a b : ℕ) :
    (dehomogZ P).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      if a + b ≤ d then
        P.coeff (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 (d - (a + b)))
      else 0 := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
  have hterm : ∀ e ∈ P.support,
      (dehomogZ (monomial e (P.coeff e))).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        if e 0 = a ∧ e 1 = b then P.coeff e else 0 := by
    intro e _
    have hde : dehomogZ (monomial e (P.coeff e)) =
        monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (P.coeff e) := by
      simp only [dehomogZ, aeval_monomial, algebraMap_eq]
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero, add_zero, zero_add]
    rw [hde, coeff_monomial]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h1
      have h1' := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1
      simp at h0 h1'; exact ⟨h0, h1'⟩
    · exfalso; apply h1
      ext i; fin_cases i <;> simp [h2.1, h2.2]
    · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hle : a + b ≤ d
  · simp only [hle, ↓reduceIte]
    set e₀ : Fin 3 →₀ ℕ :=
      Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 (d - (a + b))
    by_cases hmem : e₀ ∈ P.support
    · rw [Finset.sum_eq_single e₀]
      · simp [e₀]
      · intro e he hne
        have he_sum : e 0 + e 1 + e 2 = d := by
          have hwt := hP (mem_support_iff.mp he)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_three] at hwt
          simpa using hwt
        split_ifs with hab
        · exfalso; apply hne
          ext i; fin_cases i <;> simp [e₀, hab.1, hab.2] ; omega
        · rfl
      · intro hnot; exact absurd hmem hnot
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have he_sum : e 0 + e 1 + e 2 = d := by
        have hwt := hP (mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hwt
        simpa using hwt
      split_ifs with hab
      · exfalso; apply hmem
        have heq : e = e₀ := by ext i; fin_cases i <;> simp [e₀, hab.1, hab.2] ; omega
        rwa [← heq]
      · rfl
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he_sum : e 0 + e 1 + e 2 = d := by
      have hwt := hP (mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hwt
      simpa using hwt
    split_ifs with hab
    · omega
    · rfl

lemma homogC3_dehomogZ {d : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) :
    homogC3 d (dehomogZ P) = P := by
  ext e
  unfold homogC3
  rw [coeff_sum]
  by_cases hsum : e 0 + e 1 + e 2 = d
  · set e2 : Fin 2 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)
    have hcoeff : (dehomogZ P).coeff e2 = P.coeff e := by
      rw [coeff_dehomogZ_of_homog hP (e 0) (e 1), ite_eq_left (by omega)]
      congr 1; ext i; fin_cases i <;> simp [Fin.ext_iff] ; omega
    by_cases hmem : e2 ∈ (dehomogZ P).support
    · rw [Finset.sum_eq_single e2]
      · rw [coeff_monomial]
        have heq : Finsupp.single (0 : Fin 3) (e2 0) + Finsupp.single 1 (e2 1) +
            Finsupp.single 2 (d - (e2 0 + e2 1)) = e := by
          ext i; fin_cases i <;> simp [e2] ; omega
        rw [heq]; simp only [↓reduceIte, hcoeff]
      · intro b _ hne
        rw [coeff_monomial]
        have hne' : Finsupp.single (0 : Fin 3) (b 0) + Finsupp.single 1 (b 1) +
            Finsupp.single 2 (d - (b 0 + b 1)) ≠ e := by
          intro hEq; apply hne
          have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) hEq
          have h1 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) hEq
          simp at h0 h1; ext i; fin_cases i <;> simp [e2, h0, h1]
        simp only [hne', ↓reduceIte]
      · intro hnot; exact absurd hmem hnot
    · have h0 : P.coeff e = 0 := by rw [← hcoeff]; exact notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [coeff_monomial]
      split_ifs with hEq
      · exfalso; apply hmem
        have hb_eq : b = e2 := by
          have h0' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) hEq
          have h1' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) hEq
          simp at h0' h1'; ext i; fin_cases i <;> simp [e2, h0', h1']
        rwa [← hb_eq]
      · rfl
  · have hP0 : P.coeff e = 0 := by
      by_contra hne
      have hwt := hP hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hwt
      simp at hwt; omega
    rw [hP0]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [coeff_monomial]
    split_ifs with hEq
    · exfalso
      have hb_le : b 0 + b 1 ≤ d := by
        have hcb : (dehomogZ P).coeff (Finsupp.single 0 (b 0) + Finsupp.single 1 (b 1)) ≠ 0 := by
          have hb_fmt : Finsupp.single (0 : Fin 2) (b 0) + Finsupp.single 1 (b 1) = b := by
            ext i; fin_cases i <;> simp
          rw [hb_fmt]; exact mem_support_iff.mp hb
        rw [coeff_dehomogZ_of_homog hP (b 0) (b 1)] at hcb
        by_contra hgt; simp [hgt] at hcb
      have h0' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) hEq
      have h1' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) hEq
      have h2' := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) hEq
      simp at h0' h1' h2'; omega
    · rfl

lemma dehomogZ_totalDegree_le {d : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) :
    (dehomogZ P).totalDegree ≤ d := by
  rw [totalDegree]
  refine Finset.sup_le fun b hb ↦ ?_
  have hcb : (dehomogZ P).coeff (Finsupp.single 0 (b 0) + Finsupp.single 1 (b 1)) ≠ 0 := by
    have hb_fmt : Finsupp.single (0 : Fin 2) (b 0) + Finsupp.single 1 (b 1) = b := by
      ext i; fin_cases i <;> simp
    rw [hb_fmt]; exact mem_support_iff.mp hb
  rw [coeff_dehomogZ_of_homog hP (b 0) (b 1)] at hcb
  have hle : b 0 + b 1 ≤ d := by by_contra hgt; simp [hgt] at hcb
  have hsum : b.sum (fun _ n ↦ n) = b 0 + b 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  omega

lemma dehomogZ_totalDegree_eq_of_not_dvd_X2 {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (hndvd : ¬ (X (2 : Fin 3) ∣ P)) :
    (dehomogZ P).totalDegree = d := by
  apply le_antisymm (dehomogZ_totalDegree_le hP)
  by_contra hlt
  push Not at hlt
  apply hndvd
  have hX2 : ∀ e ∈ P.support, 1 ≤ e 2 := by
    intro e he
    by_contra h0
    have he2 : e 2 = 0 := by omega
    have he_sum : e 0 + e 1 + e 2 = d := by
      have hwt := hP (mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hwt
      simpa using hwt
    have he01 : e 0 + e 1 = d := by omega
    have hc : (dehomogZ P).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) ≠ 0 := by
      rw [coeff_dehomogZ_of_homog hP (e 0) (e 1), ite_eq_left (by omega)]
      have heq : Finsupp.single (0 : Fin 3) (e 0) + Finsupp.single 1 (e 1) +
          Finsupp.single 2 (d - (e 0 + e 1)) = e := by
        ext i; fin_cases i <;> simp ; omega
      rw [heq]; exact mem_support_iff.mp he
    have hmem : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) ∈ (dehomogZ P).support :=
      mem_support_iff.mpr hc
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hmem
    have hsum' : (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1)).sum (fun _ n ↦ n) =
        e 0 + e 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp
    change (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1)).sum (fun _ n ↦ n) ≤
      (dehomogZ P).totalDegree at hle
    omega
  refine ⟨∑ e ∈ P.support, monomial (e - Finsupp.single 2 1) (P.coeff e), ?_⟩
  conv_lhs => rw [P.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h1 := hX2 e he
  rw [X, monomial_mul_monomial, one_mul]
  have hsub : e = Finsupp.single (2 : Fin 3) 1 + (e - Finsupp.single 2 1) := by
    apply Finsupp.ext; intro i; fin_cases i <;> simp ; omega
  rw [← hsub]

lemma dehomogZ_dvd_iff_of_homog {dF dG : ℕ} {F G : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous dF) (hG : G.IsHomogeneous dG)
    (hndvd : ¬ (X (2 : Fin 3) ∣ F))
    (hdvd : dehomogZ F ∣ dehomogZ G) : F ∣ G := by
  rcases hdvd with ⟨h, hh⟩
  by_cases hG0 : G = 0
  · rw [hG0]; exact dvd_zero F
  · have hdeF_deg : (dehomogZ F).totalDegree = dF :=
      dehomogZ_totalDegree_eq_of_not_dvd_X2 hF hndvd
    have hdeF_ne : dehomogZ F ≠ 0 := by
      intro h0
      have hF0 : F = 0 := by rw [← homogC3_dehomogZ hF, h0]; simp [homogC3]
      exact hndvd (by rw [hF0]; exact dvd_zero _)
    by_cases hh0 : h = 0
    · rw [hh0, mul_zero] at hh
      have hG0' : G = 0 := by rw [← homogC3_dehomogZ hG, hh]; simp [homogC3]
      exact absurd hG0' hG0
    · have hdeg_sum : dF + h.totalDegree ≤ dG := by
        have h1 : (dehomogZ F * h).totalDegree = (dehomogZ F).totalDegree + h.totalDegree := by
          -- Over a field ℂ, totalDegree of product of nonzero polynomials equals sum of totalDegrees
          have hle := totalDegree_mul (dehomogZ F) h
          refine le_antisymm hle ?_
          -- Obtain max-degree homogeneous parts
          have hexF : ∃ e ∈ (dehomogZ F).support, e 0 + e 1 = (dehomogZ F).totalDegree := by
            have hne : (dehomogZ F).support.Nonempty := support_nonempty.mpr hdeF_ne
            obtain ⟨e, he, hmax⟩ := Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hne
            refine ⟨e, he, le_antisymm ?_ ?_⟩
            · have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
              have hs : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              change e.sum (fun _ n ↦ n) ≤ (dehomogZ F).totalDegree at this
              omega
            · rw [totalDegree]
              refine Finset.sup_le fun s hs ↦ ?_
              have hs' : s.sum (fun _ n ↦ n) = s 0 + s 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              have := hmax s hs
              omega
          have hexH : ∃ e ∈ h.support, e 0 + e 1 = h.totalDegree := by
            have hne : h.support.Nonempty := support_nonempty.mpr hh0
            obtain ⟨e, he, hmax⟩ := Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hne
            refine ⟨e, he, le_antisymm ?_ ?_⟩
            · have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
              have hs : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              change e.sum (fun _ n ↦ n) ≤ h.totalDegree at this
              omega
            · rw [totalDegree]
              refine Finset.sup_le fun s hs ↦ ?_
              have hs' : s.sum (fun _ n ↦ n) = s 0 + s 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              have := hmax s hs
              omega
          let SF := (dehomogZ F).support.filter (fun s ↦ s 0 + s 1 = (dehomogZ F).totalDegree)
          let SH := h.support.filter (fun s ↦ s 0 + s 1 = h.totalDegree)
          have hSF : SF.Nonempty := by
            obtain ⟨e, he, hdeg⟩ := hexF; exact ⟨e, Finset.mem_filter.mpr ⟨he, hdeg⟩⟩
          have hSH : SH.Nonempty := by
            obtain ⟨e, he, hdeg⟩ := hexH; exact ⟨e, Finset.mem_filter.mpr ⟨he, hdeg⟩⟩
          obtain ⟨eF, heF, hmaxF⟩ := Finset.exists_max_image SF (fun s ↦ s 0) hSF
          obtain ⟨eH, heH, hmaxH⟩ := Finset.exists_max_image SH (fun s ↦ s 0) hSH
          have heF_mem := (Finset.mem_filter.mp heF).1
          have heF_deg := (Finset.mem_filter.mp heF).2
          have heH_mem := (Finset.mem_filter.mp heH).1
          have heH_deg := (Finset.mem_filter.mp heH).2
          have hcoeff_prod : (dehomogZ F * h).coeff (eF + eH) =
              (dehomogZ F).coeff eF * h.coeff eH := by
            rw [coeff_mul, Finset.sum_eq_single (eF, eH)]
            · intro x hx hne
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
              by_cases hx1 : x.1 ∈ (dehomogZ F).support
              · by_cases hx2 : x.2 ∈ h.support
                · have hd1 : x.1 0 + x.1 1 ≤ (dehomogZ F).totalDegree := by
                    have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hx1
                    have hs : x.1.sum (fun _ n ↦ n) = x.1 0 + x.1 1 := by
                      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
                    change x.1.sum (fun _ n ↦ n) ≤ (dehomogZ F).totalDegree at this; omega
                  have hd2 : x.2 0 + x.2 1 ≤ h.totalDegree := by
                    have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hx2
                    have hs : x.2.sum (fun _ n ↦ n) = x.2 0 + x.2 1 := by
                      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
                    change x.2.sum (fun _ n ↦ n) ≤ h.totalDegree at this; omega
                  have hsum0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx
                  have hsum1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
                  simp at hsum0 hsum1
                  have heq1 : x.1 0 + x.1 1 = (dehomogZ F).totalDegree := by omega
                  have heq2 : x.2 0 + x.2 1 = h.totalDegree := by omega
                  have hle1 := hmaxF x.1 (Finset.mem_filter.mpr ⟨hx1, heq1⟩)
                  have hle2 := hmaxH x.2 (Finset.mem_filter.mpr ⟨hx2, heq2⟩)
                  exfalso; apply hne
                  have hx10 : x.1 0 = eF 0 := by omega
                  have hx11 : x.1 1 = eF 1 := by omega
                  have hx20 : x.2 0 = eH 0 := by omega
                  have hx21 : x.2 1 = eH 1 := by omega
                  refine Prod.ext ?_ ?_
                  · ext i; fin_cases i <;> assumption
                  · ext i; fin_cases i <;> assumption
                · rw [notMem_support_iff.mp hx2, mul_zero]
              · rw [notMem_support_iff.mp hx1, zero_mul]
            · intro hnot; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot; exact (hnot rfl).elim
          have hne_c : (dehomogZ F * h).coeff (eF + eH) ≠ 0 := by
            rw [hcoeff_prod]
            exact mul_ne_zero (mem_support_iff.mp heF_mem) (mem_support_iff.mp heH_mem)
          have hmem_p : eF + eH ∈ (dehomogZ F * h).support := mem_support_iff.mpr hne_c
          have hsup := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hmem_p
          have hs : (eF + eH).sum (fun _ n ↦ n) = (eF 0 + eF 1) + (eH 0 + eH 1) := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp only [Finsupp.add_apply]; omega
          change (eF + eH).sum (fun _ n ↦ n) ≤ (dehomogZ F * h).totalDegree at hsup
          omega
        have h2 := dehomogZ_totalDegree_le hG
        rw [hh, h1, hdeF_deg] at h2
        exact h2
      let H : MvPolynomial (Fin 3) ℂ := homogC3 (dG - dF) h
      have hH_hom : H.IsHomogeneous (dG - dF) := homogC3_isHomogeneous (dG - dF) h (by omega)
      have hFH_hom : (F * H).IsHomogeneous dG := by
        have := hF.mul hH_hom
        rwa [show dF + (dG - dF) = dG by omega] at this
      have hde_eq : dehomogZ (F * H) = dehomogZ G := by
        rw [map_mul, dehomogZ_homogC3, ← hh]
      refine ⟨H, ?_⟩
      rw [← homogC3_dehomogZ hG, ← hde_eq, homogC3_dehomogZ hFH_hom]

lemma dehomogZ_irreducible {d : ℕ} {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous d) (hd : 0 < d) (hIrred : Irreducible F)
    (hndvd : ¬ (X (2 : Fin 3) ∣ F)) : Irreducible (dehomogZ F) := by
  have hdeF_deg : (dehomogZ F).totalDegree = d :=
    dehomogZ_totalDegree_eq_of_not_dvd_X2 hF hndvd
  have hdeF_ne : dehomogZ F ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hdeF_deg; omega
  refine ⟨?_, ?_⟩
  · intro hu
    have ⟨_, hC⟩ := eq_C_of_isUnit_mvPoly hu
    rw [hC, totalDegree_C] at hdeF_deg; omega
  · intro u v huv
    have hu_ne : u ≠ 0 := fun h0 ↦ hdeF_ne (by rw [huv, h0, zero_mul])
    have hv_ne : v ≠ 0 := fun h0 ↦ hdeF_ne (by rw [huv, h0, mul_zero])
    let U := homogC3 u.totalDegree u
    let V := homogC3 v.totalDegree v
    have hU_hom : U.IsHomogeneous u.totalDegree := homogC3_isHomogeneous _ u le_rfl
    have hV_hom : V.IsHomogeneous v.totalDegree := homogC3_isHomogeneous _ v le_rfl
    have hdeg_le : d ≤ u.totalDegree + v.totalDegree := by
      rw [← hdeF_deg, huv]; exact totalDegree_mul u v
    -- Actually u.totalDegree + v.totalDegree = d because U * V has dehomogZ = u * v = dehomogZ F
    have hUV_hom : (U * V).IsHomogeneous (u.totalDegree + v.totalDegree) := hU_hom.mul hV_hom
    have hUV_de : dehomogZ (U * V) = dehomogZ F := by
      rw [map_mul, dehomogZ_homogC3, dehomogZ_homogC3, huv]
    have hFX : F * X (2 : Fin 3) ^ (u.totalDegree + v.totalDegree - d) = U * V := by
      have hL_hom : (F * X (2 : Fin 3) ^ (u.totalDegree + v.totalDegree - d)).IsHomogeneous
          (u.totalDegree + v.totalDegree) := by
        have hX := (isHomogeneous_X ℂ (2 : Fin 3)).pow (u.totalDegree + v.totalDegree - d)
        simpa [show d + (u.totalDegree + v.totalDegree - d) = u.totalDegree + v.totalDegree
          by omega] using hF.mul hX
      rw [← homogC3_dehomogZ hL_hom, ← homogC3_dehomogZ hUV_hom]
      congr 1
      rw [hUV_de, map_mul, map_pow]
      have hX2 : dehomogZ (X (2 : Fin 3)) = 1 := by simp [dehomogZ]
      rw [hX2, one_pow, mul_one]
    have hU_ndvd : ¬ (X (2 : Fin 3) ∣ U) := by
      intro hX2
      have hlt : u.totalDegree < u.totalDegree := by
        -- U has a term with e 2 = 0 (from a max-degree term of u)
        have hne : u.support.Nonempty := support_nonempty.mpr hu_ne
        obtain ⟨e, he, hmax⟩ := Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hne
        have he_deg : e 0 + e 1 = u.totalDegree := by
          apply le_antisymm
          · have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
            have hs : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
            change e.sum (fun _ n ↦ n) ≤ u.totalDegree at this; omega
          · rw [totalDegree]; refine Finset.sup_le fun s hs ↦ ?_
            have hs' : s.sum (fun _ n ↦ n) = s 0 + s 1 := by
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
            have := hmax s hs; omega
        rcases hX2 with ⟨W, hW⟩
        have hc := congr_arg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1))) hW
        have hR : (X (2 : Fin 3) * W).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = 0 := by
          rw [X, coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [coeff_monomial]
          split_ifs with hx1
          · exfalso
            have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) hx
            rw [← hx1] at this; simp at this
          · simp
        have hL : U.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = u.coeff e := by
          have := coeff_dehomogZ_of_homog hU_hom (e 0) (e 1)
          rw [dehomogZ_homogC3, ite_eq_left (by omega), show u.totalDegree - (e 0 + e 1) = 0 by omega,
            Finsupp.single_zero, add_zero] at this
          have he_fmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
            ext i; fin_cases i <;> simp
          rw [he_fmt] at this; exact this.symm
        rw [hL, hR] at hc
        exact absurd hc (mem_support_iff.mp he)
      omega
    have hV_ndvd : ¬ (X (2 : Fin 3) ∣ V) := by
      intro hX2
      have hne : v.support.Nonempty := support_nonempty.mpr hv_ne
      obtain ⟨e, he, hmax⟩ := Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hne
      have he_deg : e 0 + e 1 = v.totalDegree := by
        apply le_antisymm
        · have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) he
          have hs : e.sum (fun _ n ↦ n) = e 0 + e 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          change e.sum (fun _ n ↦ n) ≤ v.totalDegree at this; omega
        · rw [totalDegree]; refine Finset.sup_le fun s hs ↦ ?_
          have hs' : s.sum (fun _ n ↦ n) = s 0 + s 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          have := hmax s hs; omega
      rcases hX2 with ⟨W, hW⟩
      have hc := congr_arg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1))) hW
      have hR : (X (2 : Fin 3) * W).coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = 0 := by
        rw [X, coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_monomial]
        split_ifs with hx1
        · exfalso
          have := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) hx
          rw [← hx1] at this; simp at this
        · simp
      have hL : V.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) = v.coeff e := by
        have := coeff_dehomogZ_of_homog hV_hom (e 0) (e 1)
        rw [dehomogZ_homogC3, ite_eq_left (by omega), show v.totalDegree - (e 0 + e 1) = 0 by omega,
          Finsupp.single_zero, add_zero] at this
        have he_fmt : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
          ext i; fin_cases i <;> simp
        rw [he_fmt] at this; exact this.symm
      rw [hL, hR] at hc
      exact absurd hc (mem_support_iff.mp he)
    have hX2_prime : Prime (X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) := prime_X_fin3 2
    have hdiff0 : u.totalDegree + v.totalDegree - d = 0 := by
      by_contra hpos
      have hdvd_UV : X (2 : Fin 3) ∣ U * V := by
        rw [← hFX]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ hpos) _
      exact (hX2_prime.dvd_or_dvd hdvd_UV).elim hU_ndvd hV_ndvd
    rw [hdiff0, pow_zero, mul_one] at hFX
    rcases hIrred.isUnit_or_isUnit hFX with hUu | hVu
    · left
      have h1 : IsUnit (dehomogZ U) := hUu.map dehomogZ.toRingHom
      rwa [dehomogZ_homogC3] at h1
    · right
      have h1 : IsUnit (dehomogZ V) := hVu.map dehomogZ.toRingHom
      rwa [dehomogZ_homogC3] at h1

/-- Coordinate-swap automorphism `(X 0 ↔ X 2)` on `MvPolynomial (Fin 3) ℂ`. -/
noncomputable def swap02Mv3 : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 3) 2)

lemma swap02Mv3_pderiv (i : Fin 3) (P : MvPolynomial (Fin 3) ℂ) :
    pderiv (Equiv.swap (0 : Fin 3) 2 i) (swap02Mv3 P) = swap02Mv3 (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [swap02Mv3]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul swap02Mv3, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ha]
    have hX : swap02Mv3 (X j) = X (Equiv.swap (0 : Fin 3) 2 j) := by
      simp [swap02Mv3, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [hX]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Equiv.swap (0 : Fin 3) 2 i ≠ Equiv.swap (0 : Fin 3) 2 j :=
        (Equiv.swap (0 : Fin 3) 2).injective.ne hij
      rw [pderiv_X_of_ne (Ne.symm hij), pderiv_X_of_ne (Ne.symm hne)]; simp

lemma swap02Mv3_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d) :
    (swap02Mv3 P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hwt : e 0 + e 1 + e 2 = d := by
    have h := hP (mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at h
    simpa using h
  simp only [swap02Mv3, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]
  refine isHomogeneous_monomial _ ?_
  change (Finsupp.mapDomain (Equiv.swap (0 : Fin 3) 2) e).sum (fun _ n ↦ n) = d
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  exact hwt

/-- Homogeneous 3-variable constant-residue theorem:
if `Fi` is irreducible homogeneous of degree `di > 0`, `P, Q` are homogeneous of the same
degree `dp`, `Fi ∤ Q`, and `Fi ∣ ((Q ∂_a P - P ∂_a Q) ∂_b Fi - (Q ∂_b P - P ∂_b Q) ∂_a Fi)`
for all `a, b : Fin 3`, then `∃ c : ℂ, Fi ∣ (P - C c * Q)`. -/
theorem homog_const_of_jacobian_dvd {di dp : ℕ} {Fi P Q : MvPolynomial (Fin 3) ℂ}
    (hdi : 0 < di) (hFi_hom : Fi.IsHomogeneous di) (hFi_irred : Irreducible Fi)
    (hP_hom : P.IsHomogeneous dp) (hQ_hom : Q.IsHomogeneous dp)
    (hndvdQ : ¬ (Fi ∣ Q))
    (hjac : ∀ a b : Fin 3,
      Fi ∣ ((Q * pderiv a P - P * pderiv a Q) * pderiv b Fi -
            (Q * pderiv b P - P * pderiv b Q) * pderiv a Fi)) :
    ∃ c : ℂ, Fi ∣ (P - C c * Q) := by
  have hcase_not_X2 : ∀ (Fi' P' Q' : MvPolynomial (Fin 3) ℂ),
      Fi'.IsHomogeneous di → Irreducible Fi' →
      P'.IsHomogeneous dp → Q'.IsHomogeneous dp →
      ¬ (X (2 : Fin 3) ∣ Fi') → ¬ (Fi' ∣ Q') →
      Fi' ∣ ((Q' * pderiv 0 P' - P' * pderiv 0 Q') * pderiv 1 Fi' -
             (Q' * pderiv 1 P' - P' * pderiv 1 Q') * pderiv 0 Fi') →
      ∃ c : ℂ, Fi' ∣ (P' - C c * Q') := by
    intro Fi' P' Q' hFi' hIr' hP' hQ' hnotX2 hnotQ' hj'
    have hf_irred : Irreducible (dehomogZ Fi') := dehomogZ_irreducible hFi' hdi hIr' hnotX2
    have hq_ndvd : ¬ (dehomogZ Fi' ∣ dehomogZ Q') := fun hd ↦
      hnotQ' (dehomogZ_dvd_iff_of_homog hFi' hQ' hnotX2 hd)
    have hjac2 : dehomogZ Fi' ∣
        ((dehomogZ Q' * pderiv 0 (dehomogZ P') - dehomogZ P' * pderiv 0 (dehomogZ Q')) *
            pderiv 1 (dehomogZ Fi') -
         (dehomogZ Q' * pderiv 1 (dehomogZ P') - dehomogZ P' * pderiv 1 (dehomogZ Q')) *
            pderiv 0 (dehomogZ Fi')) := by
      rcases hj' with ⟨w, hw⟩
      refine ⟨dehomogZ w, ?_⟩
      have hm := congr_arg dehomogZ hw
      simp only [map_sub, map_mul, dehomogZ_pderiv0, dehomogZ_pderiv1] at hm
      exact hm
    obtain ⟨c, hc⟩ := exists_const_sub_mul_dvd_of_jacobian_dvd hf_irred hq_ndvd hjac2
    have hCQ' : (C c * Q').IsHomogeneous dp := by simpa [zero_add] using (isHomogeneous_C _ c).mul hQ'
    refine ⟨c, dehomogZ_dvd_iff_of_homog hFi' (hP'.sub hCQ') hnotX2 ?_⟩
    simpa [map_sub, map_mul, dehomogZ] using hc
  by_cases hX2 : X (2 : Fin 3) ∣ Fi
  · -- Swap X 0 ↔ X 2: since X 2 ∣ Fi and Fi is irreducible, Fi = u * X 2, so swap02Mv3 Fi = u * X 0
    -- is NOT divisible by X 2!
    have hX2_sw : ¬ (X (2 : Fin 3) ∣ swap02Mv3 Fi) := by
      rcases hX2 with ⟨u, hu⟩
      have hu_unit : IsUnit u := (hFi_irred.isUnit_or_isUnit hu).resolve_left
        (prime_X_fin3 2).not_isUnit
      obtain ⟨hc_ne, hu_eq⟩ := eq_C_of_isUnit_mvPoly hu_unit
      have hFi_sw : swap02Mv3 Fi = X (0 : Fin 3) * C (u.coeff 0) := by
        rw [hu, map_mul, hu_eq]
        simp [swap02Mv3, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      intro hd
      rw [hFi_sw] at hd
      have hX2_prime : Prime (X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) := prime_X_fin3 2
      rcases hX2_prime.dvd_or_dvd hd with h0 | hC
      · rcases h0 with ⟨w, hw⟩
        have hev := congr_arg (eval ![1, 0, 0]) hw
        simp at hev
      · rcases hC with ⟨w, hw⟩
        have hev := congr_arg (eval ![0, 0, 0]) hw
        simp at hev
        exact hc_ne hev
    have hIr_sw : Irreducible (swap02Mv3 Fi) :=
      (MulEquiv.irreducible_iff swap02Mv3.toMulEquiv).mpr hFi_irred
    have hnotQ_sw : ¬ (swap02Mv3 Fi ∣ swap02Mv3 Q) := by
      rintro ⟨w, hw⟩
      exact hndvdQ ⟨swap02Mv3.symm w, by have := congr_arg swap02Mv3.symm hw; simpa using this⟩
    have hjac_sw : swap02Mv3 Fi ∣
        ((swap02Mv3 Q * pderiv 0 (swap02Mv3 P) - swap02Mv3 P * pderiv 0 (swap02Mv3 Q)) *
            pderiv 1 (swap02Mv3 Fi) -
         (swap02Mv3 Q * pderiv 1 (swap02Mv3 P) - swap02Mv3 P * pderiv 1 (swap02Mv3 Q)) *
            pderiv 0 (swap02Mv3 Fi)) := by
      have h2 := fun g ↦ swap02Mv3_pderiv 2 g
      have h1 := fun g ↦ swap02Mv3_pderiv 1 g
      simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide)
        (show (1 : Fin 3) ≠ 2 by decide)] at h2 h1
      rw [h2 P, h2 Q, h2 Fi, h1 P, h1 Q, h1 Fi]
      rcases hjac 2 1 with ⟨w, hw⟩
      refine ⟨swap02Mv3 w, ?_⟩
      have hm := congr_arg swap02Mv3 hw
      simp only [map_sub, map_mul] at hm
      exact hm
    obtain ⟨c, w, hw⟩ := hcase_not_X2 (swap02Mv3 Fi) (swap02Mv3 P) (swap02Mv3 Q)
      (swap02Mv3_isHomogeneous hFi_hom) hIr_sw
      (swap02Mv3_isHomogeneous hP_hom) (swap02Mv3_isHomogeneous hQ_hom)
      hX2_sw hnotQ_sw hjac_sw
    refine ⟨c, swap02Mv3.symm w, ?_⟩
    have hb := congr_arg swap02Mv3.symm hw
    simp only [map_sub, map_mul, AlgEquiv.symm_apply_apply] at hb
    have hCc : swap02Mv3.symm (C c) = C c := by
      rw [← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
    rw [hCc] at hb
    exact hb
  · exact hcase_not_X2 Fi P Q hFi_hom hFi_irred hP_hom hQ_hom hX2 hndvdQ (hjac 0 1)

/-- **Pillar A (Algebraic Core of Theorem 1.1)**:
If `ω : HomogOneForm m` is saturated, `F = ∏_{i : Fin k} F_i` is squarefree homogeneous of
degree `m + 2` with irreducible homogeneous factors `F_i` of degree `d_i > 0`, `ω.IsInvariantCurve F`,
and `ω.IsClosedDiv F` (`d(ω / F) = 0`), then `ω.IsLogarithmic k F_i d_i`. -/
theorem isLogarithmic_of_isClosedDiv {m : ℕ} (ω : HomogOneForm m) (hsat : ω.IsSaturated)
    (F : MvPolynomial (Fin 3) ℂ) (hF_hom : F.IsHomogeneous (m + 2))
    (hF_ne : F ≠ 0) (hF_sqf : Squarefree F)
    (hinv : ω.IsInvariantCurve F) (hcl : ω.IsClosedDiv F)
    (k : ℕ) (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ)
    (h_irred : ∀ i, Irreducible (F_i i))
    (h_hom : ∀ i, (F_i i).IsHomogeneous (d_i i))
    (h_deg_pos : ∀ i, 0 < d_i i)
    (h_prod : F = ∏ i : Fin k, F_i i) :
    ω.IsLogarithmic k F_i d_i := by
  classical
  let Fhat : Fin k → MvPolynomial (Fin 3) ℂ := fun i ↦ ∏ j ∈ Finset.univ.erase i, F_i j
  have hF_split : ∀ i : Fin k, F = F_i i * Fhat i := fun i ↦ by
    rw [h_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hFhat_ndvd : ∀ i : Fin k, ¬ (F_i i ∣ Fhat i) := by
    intro i hd
    have hsq : F_i i * F_i i ∣ F := by
      rw [hF_split i]
      exact mul_dvd_mul_left (F_i i) hd
    exact (h_irred i).not_isUnit (hF_sqf (F_i i) hsq)
  -- Sum of degrees ∑ d_i = m + 2
  have hsum_deg : ∑ i : Fin k, d_i i = m + 2 := by
    have hprod_hom : F.IsHomogeneous (∑ i : Fin k, d_i i) := by
      rw [h_prod]
      exact IsHomogeneous.prod Finset.univ F_i d_i (fun i _ ↦ h_hom i)
    -- Two homogeneous degrees of a nonzero polynomial must be equal
    obtain ⟨e, he⟩ := support_nonempty.mpr hF_ne
    have h1 := hF_hom (mem_support_iff.mp he)
    have h2 := hprod_hom (mem_support_iff.mp he)
    omega
  -- For each i, Fhat i is homogeneous of degree m + 2 - d_i i
  have hFhat_hom : ∀ i : Fin k, (Fhat i).IsHomogeneous (m + 2 - d_i i) := by
    intro i
    have h1 : (Fhat i).IsHomogeneous (∑ j ∈ Finset.univ.erase i, d_i j) :=
      IsHomogeneous.prod (Finset.univ.erase i) F_i d_i (fun j _ ↦ h_hom j)
    have hdeg_eq : ∑ j ∈ Finset.univ.erase i, d_i j = m + 2 - d_i i := by
      have hadd := Finset.add_sum_erase Finset.univ d_i (Finset.mem_univ i)
      omega
    rwa [hdeg_eq] at h1
  -- For each i, some partial derivative ∂_r (F_i i) is not divisible by F_i i
  have hex_r : ∀ i : Fin k, ∃ r : Fin 3, ¬ (F_i i ∣ pderiv r (F_i i)) := by
    intro i
    by_contra hnot
    push Not at hnot
    -- If F_i i divides ∂_s (F_i i), since deg(∂_s F_i) = d_i - 1 < d_i, ∂_s F_i = 0!
    have hpd_zero : ∀ s : Fin 3, pderiv s (F_i i) = 0 := fun s ↦
      eq_zero_of_homog_dvd_lt (h_hom i) (isHomogeneous_pderiv_fin3 (h_hom i) s)
        (by have := h_deg_pos i; omega) (hnot s)
    have heul := prop_5_1_euler_homogeneous (F_i i) (d_i i) (h_hom i)
    simp only [hpd_zero, mul_zero, Finset.sum_const_zero] at heul
    have hdi_ne : ((d_i i : ℕ) : MvPolynomial (Fin 3) ℂ) ≠ 0 := by
      intro h0
      have hc := congr_arg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff 0) h0
      simp only [AddMonoidAlgebra.coeff_zero] at hc
      have h1 : (((d_i i : ℕ) : MvPolynomial (Fin 3) ℂ)).coeff 0 = (d_i i : ℂ) := by
        rw [← C_eq_coe_nat, coeff_C]; simp
      rw [h1] at hc
      exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (h_deg_pos i))) hc
    exact mul_ne_zero hdi_ne (h_irred i).ne_zero heul.symm
  -- For each i, extract the constant residue λ_i ∈ ℂ such that F_i ∣ (ω_s - λ_i Fhat_i ∂_s F_i)
  have hex_lam : ∀ i : Fin k, ∃ lam_i : ℂ, ∀ s : Fin 3,
      F_i i ∣ (ω.comp s - C lam_i * Fhat i * pderiv s (F_i i)) := by
    intro i
    obtain ⟨r, hr⟩ := hex_r i
    have hFi_prime : Prime (F_i i) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (h_irred i)
    let P := ω.comp r
    let Q := Fhat i * pderiv r (F_i i)
    have hndvdQ : ¬ (F_i i ∣ Q) := fun h ↦
      (hFi_prime.dvd_or_dvd h).elim (hFhat_ndvd i) hr
    have hQ_hom : Q.IsHomogeneous (m + 1) := by
      have hpd_hom : (pderiv r (F_i i)).IsHomogeneous (d_i i - 1) :=
        isHomogeneous_pderiv_fin3 (h_hom i) r
      have hmul := (hFhat_hom i).mul hpd_hom
      have hdi_le : d_i i ≤ m + 2 := by
        have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d_i j)) (Finset.mem_univ i)
        omega
      have hdi_pos := h_deg_pos i
      rwa [show (m + 2 - d_i i) + (d_i i - 1) = m + 1 by omega] at hmul
    have hjac := isClosedDiv_imp_jacobian_dvd (hF_split i) (h_irred i) (hFhat_ndvd i) hinv hcl r
    obtain ⟨c, hc⟩ := homog_const_of_jacobian_dvd (h_deg_pos i) (h_hom i) (h_irred i)
      (ω.comp_isHomogeneous r) hQ_hom hndvdQ hjac
    refine ⟨c, fun s ↦ ?_⟩
    -- From invariance: Q * ω_s ≡ P * Fhat i * ∂_s F_i (mod F_i i)
    have hinv_s : F_i i ∣ (Q * ω.comp s - P * Fhat i * pderiv s (F_i i)) := by
      have h1 : F ∣ (ω.comp r * pderiv s F - ω.comp s * pderiv r F) :=
        ω.isInvariantCurve_comp hinv r s
      have h2 : F_i i ∣ (ω.comp r * pderiv s F - ω.comp s * pderiv r F) :=
        dvd_trans ⟨Fhat i, hF_split i⟩ h1
      rcases h2 with ⟨T, hT⟩
      have hds : pderiv s F = Fhat i * pderiv s (F_i i) + F_i i * pderiv s (Fhat i) := by
        rw [hF_split i, Derivation.leibniz]; ring
      have hdr : pderiv r F = Fhat i * pderiv r (F_i i) + F_i i * pderiv r (Fhat i) := by
        rw [hF_split i, Derivation.leibniz]; ring
      rw [hds, hdr] at hT
      refine ⟨ω.comp r * pderiv s (Fhat i) - ω.comp s * pderiv r (Fhat i) - T, ?_⟩
      dsimp only [P, Q]; linear_combination -hT
    have hcomb : F_i i ∣ Q * (ω.comp s - C c * Fhat i * pderiv s (F_i i)) := by
      rcases hc with ⟨u, hu⟩
      rcases hinv_s with ⟨v, hv⟩
      refine ⟨v + u * Fhat i * pderiv s (F_i i), ?_⟩
      linear_combination hv + Fhat i * pderiv s (F_i i) * hu
    exact (hFi_prime.dvd_or_dvd hcomb).resolve_left hndvdQ
  choose lam hlam using hex_lam
  -- Define remainder ω̃_s = ω_s - ∑ i, C (lam i) * Fhat i * ∂_s (F_i i), show F ∣ ω̃_s, hence ω̃_s = 0!
  have hcomp_eq : ∀ s : Fin 3,
      ω.comp s = ∑ i : Fin k, C (lam i) * Fhat i * pderiv s (F_i i) := by
    intro s
    set rem := ω.comp s - ∑ i : Fin k, C (lam i) * Fhat i * pderiv s (F_i i)
    have hrem_dvd_i : ∀ i : Fin k, F_i i ∣ rem := by
      intro i
      have hsum_split : ∑ j : Fin k, C (lam j) * Fhat j * pderiv s (F_i j) =
          C (lam i) * Fhat i * pderiv s (F_i i) +
          ∑ j ∈ Finset.univ.erase i, C (lam j) * Fhat j * pderiv s (F_i j) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have herase_dvd : F_i i ∣
          ∑ j ∈ Finset.univ.erase i, C (lam j) * Fhat j * pderiv s (F_i j) := by
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hFi_dvd_Fhatj : F_i i ∣ Fhat j :=
          Finset.dvd_prod_of_mem F_i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hFi_dvd_Fhatj _) _
      have hrew : rem = (ω.comp s - C (lam i) * Fhat i * pderiv s (F_i i)) -
          ∑ j ∈ Finset.univ.erase i, C (lam j) * Fhat j * pderiv s (F_i j) := by
        dsimp only [rem]; rw [hsum_split]; ring
      rw [hrew]
      exact dvd_sub (hlam i s) herase_dvd
    -- Since F = ∏ F_i is squarefree, F_i are pairwise non-associated primes, so F ∣ rem
    have hF_dvd_rem : F ∣ rem := by
      rw [h_prod]
      have hprod_dvd : ∀ S : Finset (Fin k), (∏ i ∈ S, F_i i) ∣ rem := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha]
          rcases ih with ⟨w, hw⟩
          have hFa_ndvd_S : ¬ (F_i a ∣ ∏ j ∈ S, F_i j) := by
            intro h
            have hS_dvd : (∏ j ∈ S, F_i j) ∣ Fhat a :=
              Finset.prod_dvd_prod_of_subset S (Finset.univ.erase a) F_i (fun j hj ↦
                Finset.mem_erase.mpr ⟨fun hja ↦ ha (hja ▸ hj), Finset.mem_univ j⟩)
            exact hFhat_ndvd a (dvd_trans h hS_dvd)
          have hFa_prime : Prime (F_i a) :=
            UniqueFactorizationMonoid.irreducible_iff_prime.mp (h_irred a)
          have hFa_dvd_w : F_i a ∣ w :=
            (hFa_prime.dvd_or_dvd (hw ▸ hrem_dvd_i a)).resolve_left hFa_ndvd_S
          rcases hFa_dvd_w with ⟨u, hu⟩
          exact ⟨u, by rw [hw, hu]; ring⟩
      exact hprod_dvd Finset.univ
    -- rem is homogeneous of degree m + 1, while F is homogeneous of degree m + 2 > m + 1 ⇒ rem = 0
    have hrem_hom : rem.IsHomogeneous (m + 1) := by
      refine (ω.comp_isHomogeneous s).sub (IsHomogeneous.sum _ _ _ fun i _ ↦ ?_)
      have hpd_hom : (pderiv s (F_i i)).IsHomogeneous (d_i i - 1) :=
        isHomogeneous_pderiv_fin3 (h_hom i) s
      have h1 := ((isHomogeneous_C _ (lam i)).mul (hFhat_hom i)).mul hpd_hom
      have hdi_le : d_i i ≤ m + 2 := by
        have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d_i j)) (Finset.mem_univ i)
        omega
      have hdi_pos := h_deg_pos i
      rwa [show 0 + (m + 2 - d_i i) + (d_i i - 1) = m + 1 by omega] at h1
    have hrem0 : rem = 0 :=
      eq_zero_of_homog_dvd_lt hF_hom hrem_hom (by omega) hF_dvd_rem
    exact sub_eq_zero.mp hrem0
  refine ⟨lam, ?_, ?_, hcomp_eq 0, hcomp_eq 1, hcomp_eq 2⟩
  · -- ∀ i, lam i ≠ 0 (from saturation)
    intro i hlam0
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
  · -- ∑ i, lam i * d_i i = 0 (from Euler's identity)
    have heul : C (∑ i : Fin k, lam i * (d_i i : ℂ)) * F = 0 := by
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

end LogarithmicRigidity
