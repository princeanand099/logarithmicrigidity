/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.FormalBlowupCore

/-!
# Finite-Degree-in-`X₁` Shift `shiftX1` and Blow-Up Substitution

Defines `polyAt` and `shiftX1` for power series of bounded `X₁`-degree, proving ring
homomorphism properties, coordinate-derivative equivariance, polynomial evaluation compatibility,
blow-up substitution identities (`blow_subst_shiftX1_eq`, `coeff_subst_X0_only`), and
`X₁ - R` divisibility.
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-! ## Finite-Degree-in-`X₁` Shift `shiftX1` and Blow-Up Substitution -/

noncomputable def polyAt (d : ℕ) (f : MvPowerSeries (Fin 2) ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + d + 1),
    Polynomial.C (coeff (Finsupp.single 0 n + Finsupp.single 1 k) f) * Polynomial.X ^ k

noncomputable def shiftX1 (ζ : ℂ) (d : ℕ) (f : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  fun e ↦ ((polyAt d f (e 0)).comp (Polynomial.X + Polynomial.C ζ)).coeff (e 1)

lemma coeff_shiftX1 (ζ : ℂ) (d : ℕ) (f : MvPowerSeries (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    coeff e (shiftX1 ζ d f) =
      ((polyAt d f (e 0)).comp (Polynomial.X + Polynomial.C ζ)).coeff (e 1) := rfl

lemma polyAt_add (d : ℕ) (f g : MvPowerSeries (Fin 2) ℂ) (n : ℕ) :
    polyAt d (f + g) n = polyAt d f n + polyAt d g n := by
  simp only [polyAt, map_add, add_mul, Finset.sum_add_distrib]

lemma polyAt_C_mul (d : ℕ) (c : ℂ) (f : MvPowerSeries (Fin 2) ℂ) (n : ℕ) :
    polyAt d (C c * f) n = Polynomial.C c * polyAt d f n := by
  simp only [polyAt, coeff_C_mul, Polynomial.C_mul, Finset.mul_sum, mul_assoc]

lemma polyAt_neg (d : ℕ) (f : MvPowerSeries (Fin 2) ℂ) (n : ℕ) :
    polyAt d (-f) n = -polyAt d f n := by
  simp only [polyAt, map_neg, neg_mul, Finset.sum_neg_distrib]

lemma shiftX1_add (ζ : ℂ) (d : ℕ) (f g : MvPowerSeries (Fin 2) ℂ) :
    shiftX1 ζ d (f + g) = shiftX1 ζ d f + shiftX1 ζ d g := by
  ext e; simp only [coeff_shiftX1, polyAt_add, Polynomial.add_comp, Polynomial.coeff_add, map_add]

lemma shiftX1_neg (ζ : ℂ) (d : ℕ) (f : MvPowerSeries (Fin 2) ℂ) :
    shiftX1 ζ d (-f) = -shiftX1 ζ d f := by
  ext e; simp only [coeff_shiftX1, polyAt_neg, Polynomial.neg_comp, Polynomial.coeff_neg, map_neg]

lemma shiftX1_sub (ζ : ℂ) (d : ℕ) (f g : MvPowerSeries (Fin 2) ℂ) :
    shiftX1 ζ d (f - g) = shiftX1 ζ d f - shiftX1 ζ d g := by
  rw [sub_eq_add_neg, shiftX1_add, shiftX1_neg, ← sub_eq_add_neg]

lemma shiftX1_C_mul (ζ : ℂ) (d : ℕ) (c : ℂ) (f : MvPowerSeries (Fin 2) ℂ) :
    shiftX1 ζ d (C c * f) = C c * shiftX1 ζ d f := by
  ext e
  rw [coeff_shiftX1, coeff_C_mul, coeff_shiftX1, polyAt_C_mul, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.coeff_C_mul]

lemma polyAt_eq_of_le {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (f : MvPowerSeries (Fin 2) ℂ)
    (hf : ∀ e, e 0 + d₁ < e 1 → coeff e f = 0) (n : ℕ) :
    polyAt d₂ f n = polyAt d₁ f n := by
  ext k
  simp only [polyAt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk1 : k < n + d₁ + 1
  · have hk2 : k < n + d₂ + 1 := by omega
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ by simp at h; omega),
        Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ by simp at h; omega)]
  · have hR : ∑ x ∈ Finset.range (n + d₁ + 1),
        coeff (Finsupp.single 0 n + Finsupp.single 1 x) f * (if k = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_range] at hx; simp [show k ≠ x by omega]
    have hL : ∑ x ∈ Finset.range (n + d₂ + 1),
        coeff (Finsupp.single 0 n + Finsupp.single 1 x) f * (if k = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hkx : k = x
        · subst hkx
          have hzero : coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k) f = 0 :=
            hf _ (by simp; omega)
          rw [hzero, zero_mul]
        · simp [hkx]
    rw [hL, hR]

lemma shiftX1_eq_of_le {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (ζ : ℂ) (f : MvPowerSeries (Fin 2) ℂ)
    (hf : ∀ e, e 0 + d₁ < e 1 → coeff e f = 0) :
    shiftX1 ζ d₂ f = shiftX1 ζ d₁ f := by
  ext e; simp only [coeff_shiftX1, polyAt_eq_of_le hd f hf]

lemma shiftX1_mul {d₁ d₂ : ℕ} (ζ : ℂ) (f g : MvPowerSeries (Fin 2) ℂ)
    (hf : ∀ e, e 0 + d₁ < e 1 → coeff e f = 0)
    (hg : ∀ e, e 0 + d₂ < e 1 → coeff e g = 0) :
    shiftX1 ζ (d₁ + d₂) (f * g) = shiftX1 ζ d₁ f * shiftX1 ζ d₂ g := by
  classical
  have hpoly : ∀ n : ℕ, polyAt (d₁ + d₂) (f * g) n =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, polyAt d₁ f ab.1 * polyAt d₂ g ab.2 := by
    intro n
    ext k
    simp only [polyAt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < n + (d₁ + d₂) + 1
    · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm]) (fun hm ↦ by simp at hm; omega)]
      simp only [↓reduceIte, mul_one, coeff_mul]
      simp_rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      have hL_sum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal
            (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k), coeff x.1 f * coeff x.2 g =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).sigma
              (fun _ ↦ Finset.HasAntidiagonal.antidiagonal k),
            coeff (Finsupp.single 0 x.1.1 + Finsupp.single 1 x.2.1) f *
            coeff (Finsupp.single 0 x.1.2 + Finsupp.single 1 x.2.2) g := by
        refine Finset.sum_bij (fun x _ ↦ ⟨(x.1 0, x.2 0), (x.1 1, x.2 1)⟩) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
            Finset.HasAntidiagonal.mem_antidiagonal]
          have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx
          have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hx
          simp at h0 h1; exact ⟨h0, h1⟩
        · intro x _ y _ hxy
          have h1 := (Sigma.mk.inj hxy).1
          have h2 := eq_of_heq (Sigma.mk.inj hxy).2
          have h01 := (Prod.mk.inj h1).1
          have h02 := (Prod.mk.inj h1).2
          have h11 := (Prod.mk.inj h2).1
          have h12 := (Prod.mk.inj h2).2
          refine Prod.ext ?_ ?_
          · ext i; fin_cases i <;> [exact h01; exact h11]
          · ext i; fin_cases i <;> [exact h02; exact h12]
        · intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hab
          rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
            Finset.HasAntidiagonal.mem_antidiagonal] at hab
          refine ⟨(Finsupp.single 0 a + Finsupp.single 1 c,
                   Finsupp.single 0 b + Finsupp.single 1 d), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]
            ext i; fin_cases i <;> simp [hab.1, hab.2]
          · simp
        · intro x _
          rw [← fin2_finsupp_eq x.1, ← fin2_finsupp_eq x.2]
      rw [hL_sum, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ Finset.sum_congr rfl fun ⟨c, d⟩ hcd ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab hcd
      by_cases hc : c < a + d₁ + 1
      · rw [Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx.symm]) (fun hm ↦ by simp at hm; omega)]
        simp only [↓reduceIte, mul_one]
        by_cases hd : d < b + d₂ + 1
        · rw [Finset.sum_eq_single d (fun x _ hx ↦ by simp [hx.symm]) (fun hm ↦ by simp at hm; omega)]
          simp
        · have hz : coeff (Finsupp.single (0 : Fin 2) b + Finsupp.single 1 d) g = 0 :=
            hg _ (by simp; omega)
          have hsum0 : (∑ x ∈ Finset.range (b + d₂ + 1),
              coeff (Finsupp.single 0 b + Finsupp.single 1 x) g * (if d = x then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; simp [show d ≠ x by omega]
          rw [hz, hsum0, mul_zero]
      · have hz : coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 c) f = 0 :=
          hf _ (by simp; omega)
        have hsum0 : (∑ x ∈ Finset.range (a + d₁ + 1),
            coeff (Finsupp.single 0 a + Finsupp.single 1 x) f * (if c = x then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; simp [show c ≠ x by omega]
        rw [hz, hsum0, zero_mul, zero_mul]
    · have hk_ge : n + (d₁ + d₂) < k := by omega
      have hL0 : ∑ x ∈ Finset.range (n + (d₁ + d₂) + 1),
          coeff (Finsupp.single 0 n + Finsupp.single 1 x) (f * g) * (if k = x then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; simp [show k ≠ x by omega]
      rw [hL0]
      symm
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun cd hcd ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hcd
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hcases : (ab.1 + d₁ + 1 ≤ cd.1) ∨ (ab.2 + d₂ + 1 ≤ cd.2) := by omega
      rcases hcases with h1 | h2
      · have h0 : (∑ x ∈ Finset.range (ab.1 + d₁ + 1),
            coeff (Finsupp.single 0 ab.1 + Finsupp.single 1 x) f * (if cd.1 = x then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; simp [show cd.1 ≠ x by omega]
        rw [h0, zero_mul]
      · have h0 : (∑ x ∈ Finset.range (ab.2 + d₂ + 1),
            coeff (Finsupp.single 0 ab.2 + Finsupp.single 1 x) g * (if cd.2 = x then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; simp [show cd.2 ≠ x by omega]
        rw [h0, mul_zero]
  ext e
  rw [coeff_shiftX1, hpoly (e 0), Polynomial.sum_comp, Polynomial.finsetSum_coeff, coeff_mul]
  have hR : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e,
      coeff x.1 (shiftX1 ζ d₁ f) * coeff x.2 (shiftX1 ζ d₂ g) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (e 0),
        ((polyAt d₁ f ab.1).comp (Polynomial.X + Polynomial.C ζ) *
         (polyAt d₂ g ab.2).comp (Polynomial.X + Polynomial.C ζ)).coeff (e 1) := by
    simp_rw [Polynomial.coeff_mul, coeff_shiftX1]
    have hsig :
        (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (e 0)).sigma
            (fun _ ↦ Finset.HasAntidiagonal.antidiagonal (e 1)),
          ((polyAt d₁ f x.1.1).comp (Polynomial.X + Polynomial.C ζ)).coeff x.2.1 *
          ((polyAt d₂ g x.1.2).comp (Polynomial.X + Polynomial.C ζ)).coeff x.2.2) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (e 0),
          ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal (e 1),
            ((polyAt d₁ f ab.1).comp (Polynomial.X + Polynomial.C ζ)).coeff cd.1 *
            ((polyAt d₂ g ab.2).comp (Polynomial.X + Polynomial.C ζ)).coeff cd.2 :=
      Finset.sum_sigma _ _ _
    rw [← hsig]
    refine Finset.sum_bij (fun x _ ↦ ⟨(x.1 0, x.2 0), (x.1 1, x.2 1)⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.HasAntidiagonal.mem_antidiagonal]
      have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hx
      have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hx
      simp at h0 h1; exact ⟨h0, h1⟩
    · intro x _ y _ hxy
      have h1 := (Sigma.mk.inj hxy).1
      have h2 := eq_of_heq (Sigma.mk.inj hxy).2
      have h01 := (Prod.mk.inj h1).1
      have h02 := (Prod.mk.inj h1).2
      have h11 := (Prod.mk.inj h2).1
      have h12 := (Prod.mk.inj h2).2
      refine Prod.ext ?_ ?_
      · ext i; fin_cases i <;> [exact h01; exact h11]
      · ext i; fin_cases i <;> [exact h02; exact h12]
    · intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hab
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.HasAntidiagonal.mem_antidiagonal] at hab
      refine ⟨(Finsupp.single 0 a + Finsupp.single 1 c,
               Finsupp.single 0 b + Finsupp.single 1 d), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext i; fin_cases i <;> simp [hab.1, hab.2]
      · simp
    · intro x _; simp
  rw [hR]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [Polynomial.mul_comp]

lemma psDeriv0_shiftX1 (ζ : ℂ) (d : ℕ) (f : MvPowerSeries (Fin 2) ℂ) :
    psDeriv 0 (shiftX1 ζ d f) = shiftX1 ζ (d + 1) (psDeriv 0 f) := by
  ext e
  rw [coeff_psDeriv, coeff_shiftX1, coeff_shiftX1]
  have hpoly : polyAt (d + 1) (psDeriv 0 f) (e 0) =
      Polynomial.C ((e 0 + 1 : ℕ) : ℂ) * polyAt d f (e 0 + 1) := by
    simp only [polyAt, coeff_psDeriv, Polynomial.C_mul, Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr (by congr 1; omega) fun k _ ↦ ?_
    have hidx : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 k + Finsupp.single 0 1 =
        Finsupp.single 0 (e 0 + 1) + Finsupp.single 1 k := by
      ext i; fin_cases i <;> simp
    have h0 : ((Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 0) = e 0 := by
      simp
    rw [h0, hidx]
  rw [hpoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul]
  congr 1
  simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, add_zero]

lemma psDeriv1_shiftX1 (ζ : ℂ) (d : ℕ) (f : MvPowerSeries (Fin 2) ℂ)
    (hf : ∀ e, e 0 + d < e 1 → coeff e f = 0) :
    psDeriv 1 (shiftX1 ζ d f) = shiftX1 ζ d (psDeriv 1 f) := by
  ext e
  rw [coeff_psDeriv, coeff_shiftX1, coeff_shiftX1]
  have hderiv_comp : ((polyAt d f (e 0)).comp (Polynomial.X + Polynomial.C ζ)).derivative =
      (polyAt d f (e 0)).derivative.comp (Polynomial.X + Polynomial.C ζ) := by
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul]
  have hcoeff : ((e 1 + 1 : ℕ) : ℂ) *
      ((polyAt d f (e 0)).comp (Polynomial.X + Polynomial.C ζ)).coeff (e 1 + 1) =
      ((polyAt d f (e 0)).derivative.comp (Polynomial.X + Polynomial.C ζ)).coeff (e 1) := by
    rw [← hderiv_comp, Polynomial.coeff_derivative]; push_cast; ring
  have he0 : ((e + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) = e 0 := by simp
  have he1 : ((e + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = e 1 + 1 := by simp
  rw [he0, he1, hcoeff]
  have hpoly : (polyAt d f (e 0)).derivative = polyAt d (psDeriv 1 f) (e 0) := by
    ext k
    rw [Polynomial.coeff_derivative]
    simp only [polyAt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, coeff_psDeriv]
    by_cases hk : k < e 0 + d + 1
    · conv_rhs =>
        rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
          (fun hm ↦ by simp at hm; omega)]
      simp only [↓reduceIte, mul_one]
      by_cases hk1 : k + 1 < e 0 + d + 1
      · conv_lhs =>
          rw [Finset.sum_eq_single (k + 1) (fun b _ hb ↦ by simp [hb.symm])
            (fun hm ↦ by simp at hm; omega)]
        simp only [↓reduceIte, mul_one]
        have hadd : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 k + Finsupp.single 1 1 =
            Finsupp.single 0 (e 0) + Finsupp.single 1 (k + 1) := by
          ext i; fin_cases i <;> simp
        have h1 : ((Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1) = k := by
          simp
        rw [h1, hadd]; push_cast; ring
      · have hzero : (∑ x ∈ Finset.range (e 0 + d + 1),
            coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 x) f *
              (if k + 1 = x then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            rw [Finset.mem_range] at hx; simp [show k + 1 ≠ x by omega]
        rw [hzero, zero_mul]
        have hlt : ((Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 k + Finsupp.single 1 1 :
              Fin 2 →₀ ℕ) 0) + d <
            ((Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 k + Finsupp.single 1 1 :
              Fin 2 →₀ ℕ) 1) := by
          simp; omega
        rw [hf _ hlt, mul_zero]
    · have hL0 : (∑ x ∈ Finset.range (e 0 + d + 1),
          coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 x) f *
            (if k + 1 = x then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_range] at hx; simp [show k + 1 ≠ x by omega]
      have hR0 : (∑ x ∈ Finset.range (e 0 + d + 1),
          ((((Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 x : Fin 2 →₀ ℕ) 1) + 1 : ℕ) : ℂ) *
            coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 x + Finsupp.single 1 1) f *
            (if k = x then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [Finset.mem_range] at hx; simp [show k ≠ x by omega]
      rw [hL0, hR0, zero_mul]
  rw [hpoly]

lemma shiftX1_mvPolyToPowerSeries (ζ : ℂ) (d : ℕ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : ∀ e ∈ P.support, e 1 ≤ e 0 + d) :
    shiftX1 ζ d (mvPolyToPowerSeries P) =
      mvPolyToPowerSeries
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1] P) := by
  classical
  have hmono : ∀ (m : Fin 2 →₀ ℕ) (c : ℂ), m 1 ≤ m 0 + d →
      shiftX1 ζ d (mvPolyToPowerSeries (MvPolynomial.monomial m c)) =
        mvPolyToPowerSeries
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
            (MvPolynomial.monomial m c)) := by
    intro m c hm
    have hpoly : ∀ n : ℕ, polyAt d (mvPolyToPowerSeries (MvPolynomial.monomial m c)) n =
        if n = m 0 then Polynomial.C c * Polynomial.X ^ (m 1) else 0 := by
      intro n
      ext k
      simp only [polyAt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hn : n = m 0
      · subst hn
        simp only [↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hk : k = m 1
        · subst hk
          rw [Finset.sum_eq_single (m 1) (fun b _ hb ↦ by simp [hb.symm])
            (fun hnot ↦ by simp at hnot; omega)]
          simp only [↓reduceIte, mul_one]
          change (MvPolynomial.monomial m c).coeff
            (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)) = c
          rw [MvPolynomial.coeff_monomial, fin2_finsupp_eq m]; simp
        · simp only [hk, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hkx : k = x
          · subst hkx
            have hne : m ≠ Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 k := by
              intro hEq
              have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
              simp at this
              exact hk this.symm
            have hc0 : coeff (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 k)
                (mvPolyToPowerSeries (MvPolynomial.monomial m c)) = 0 := by
              change (MvPolynomial.monomial m c).coeff _ = 0
              rw [MvPolynomial.coeff_monomial]; simp [hne]
            rw [hc0, zero_mul]
          · simp [hkx]
      · simp only [hn, ↓reduceIte, Polynomial.coeff_zero]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hkx : k = x
        · subst hkx
          have hne : m ≠ Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k := by
            intro hEq
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
            simp at this
            exact hn this.symm
          have hc0 : coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k)
              (mvPolyToPowerSeries (MvPolynomial.monomial m c)) = 0 := by
            change (MvPolynomial.monomial m c).coeff _ = 0
            rw [MvPolynomial.coeff_monomial]; simp [hne]
          rw [hc0, zero_mul]
        · simp [hkx]
    let ψ : Fin 2 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
    have haeval : MvPolynomial.aeval ψ (MvPolynomial.monomial m c) =
        MvPolynomial.C c * MvPolynomial.X 0 ^ (m 0) *
          (MvPolynomial.C ζ + MvPolynomial.X 1) ^ (m 1) := by
      rw [MvPolynomial.aeval_monomial,
        fin2_finsupp_prod m (fun s k ↦ (ψ s) ^ k) (fun _ ↦ pow_zero _)]
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
      ring
    ext e
    rw [coeff_shiftX1, hpoly (e 0)]
    change _ = (MvPolynomial.aeval ψ (MvPolynomial.monomial m c)).coeff e
    rw [haeval]
    have hexp : (MvPolynomial.C ζ + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ (m 1) =
        ∑ j ∈ Finset.range (m 1 + 1),
          MvPolynomial.C (((m 1).choose j : ℂ) * ζ ^ (m 1 - j)) * MvPolynomial.X 1 ^ j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_eq_coe_nat]
      ring
    have hexp_p : (Polynomial.C c * (Polynomial.X + Polynomial.C ζ) ^ (m 1) : Polynomial ℂ) =
        ∑ j ∈ Finset.range (m 1 + 1),
          Polynomial.C (c * (((m 1).choose j : ℂ) * ζ ^ (m 1 - j))) * Polynomial.X ^ j := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast]
      ring
    have hterm : ∀ j : ℕ, MvPolynomial.C c * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ (m 0) *
        (MvPolynomial.C (((m 1).choose j : ℂ) * ζ ^ (m 1 - j)) * MvPolynomial.X 1 ^ j) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 j)
          (c * (((m 1).choose j : ℂ) * ζ ^ (m 1 - j))) := by
      intro j
      ext a
      rw [mul_assoc, mul_left_comm ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ m 0),
        ← mul_assoc, ← MvPolynomial.C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hX : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ m 0 * MvPolynomial.X 1 ^ j).coeff a =
          if Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 j = a then 1 else 0 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
          MvPolynomial.monomial_mul_monomial, one_pow, one_pow, one_mul,
          MvPolynomial.coeff_monomial]
        have hadd : m 0 • Finsupp.single (0 : Fin 2) 1 + j • Finsupp.single 1 1 =
            Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 j := by
          ext i; fin_cases i <;> simp
        rw [hadd]
      rw [hX]; split_ifs <;> simp
    by_cases hn : e 0 = m 0
    · simp only [hn, ↓reduceIte]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, hexp_p,
        Polynomial.finsetSum_coeff]
      rw [hexp, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [hterm j, MvPolynomial.coeff_monomial]
      split_ifs with hej h1 h1
      · simp
      · exfalso; apply h1; ext i; fin_cases i <;> simp [hn, hej]
      · exfalso; apply hej
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1
        simp at this; exact this.symm
      · simp
    · simp only [hn, ↓reduceIte, Polynomial.zero_comp, Polynomial.coeff_zero]
      rw [hexp, Finset.mul_sum, MvPolynomial.coeff_sum]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hterm j, MvPolynomial.coeff_monomial]
      have hne' : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 j ≠ e := by
        intro hEq; apply hn
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
        simp at this; exact this.symm
      simp [hne']
  have hps0 : mvPolyToPowerSeries 0 = 0 := mvPolyToPSAlgHom.map_zero
  have hps_add : ∀ x y : MvPolynomial (Fin 2) ℂ,
      mvPolyToPowerSeries (x + y) = mvPolyToPowerSeries x + mvPolyToPowerSeries y :=
    fun x y ↦ mvPolyToPSAlgHom.map_add x y
  rw [P.as_sum]
  have hL : shiftX1 ζ d
        (mvPolyToPowerSeries (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m))) =
      ∑ m ∈ P.support, shiftX1 ζ d (mvPolyToPowerSeries (MvPolynomial.monomial m (P.coeff m))) := by
    induction P.support using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, hps0]
      ext e; simp [coeff_shiftX1, polyAt]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hps_add, shiftX1_add, ih]
  have hR : mvPolyToPowerSeries
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
          (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m))) =
      ∑ m ∈ P.support, mvPolyToPowerSeries
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ + MvPolynomial.X 1]
          (MvPolynomial.monomial m (P.coeff m))) := by
    rw [map_sum]
    induction P.support using Finset.induction with
    | empty => simp only [Finset.sum_empty, hps0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hps_add, ih]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun m hm ↦ hmono m (P.coeff m) (hP m hm)

lemma blow_subst_shiftX1_eq (g : MvPowerSeries (Fin 2) ℂ) (ν : ℕ)
    (hmin : ∀ d : Fin 2 →₀ ℕ, totalDeg d < ν → coeff d g = 0)
    (ζ : ℂ) (w : MvPowerSeries (Fin 2) ℂ)
    (hw0 : constantCoeff w = 0) (hw_only : ∀ e, e 1 ≠ 0 → coeff e w = 0) :
    let gTilde : MvPowerSeries (Fin 2) ℂ := fun e ↦
      if e 1 ≤ e 0 + ν then
        coeff (Finsupp.single 0 (e 0 + ν - e 1) + Finsupp.single 1 (e 1)) g
      else 0
    subst ![X 0, X 0 * (C ζ + w)] g =
      X 0 ^ ν * subst ![X 0, w] (shiftX1 ζ ν gTilde) := by
  classical
  intro gTilde
  let Φ₁ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, X 0 * (C ζ + w)]
  let Φ₂ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, w]
  have hsub1 : HasSubst Φ₁ :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j <;> simp [Φ₁, map_mul, constantCoeff_X]
  have hsub2 : HasSubst Φ₂ :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j
      · exact constantCoeff_X 0
      · exact hw0
  have hw_pow_only : ∀ k : ℕ, ∀ a : Fin 2 →₀ ℕ, a 1 ≠ 0 → coeff a ((C ζ + w) ^ k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro a ha
      rw [pow_zero, coeff_one]
      have hne : a ≠ 0 := fun h ↦ ha (by rw [h]; rfl)
      simp [hne]
    | succ m ih =>
      intro a ha
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
      simp at h1
      by_cases hx1 : x.1 1 ≠ 0
      · rw [ih x.1 hx1, zero_mul]
      · have hx2 : x.2 1 ≠ 0 := by omega
        have hne0 : x.2 ≠ 0 := fun h ↦ hx2 (by rw [h]; rfl)
        have hc : coeff x.2 (C ζ + w) = 0 := by
          rw [map_add, coeff_C]; simp [hne0, hw_only x.2 hx2]
        rw [hc, mul_zero]
  have hw_only_pow : ∀ k : ℕ, ∀ a : Fin 2 →₀ ℕ, a 1 ≠ 0 → coeff a (w ^ k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro a ha
      rw [pow_zero, coeff_one]
      have hne : a ≠ 0 := fun h ↦ ha (by rw [h]; rfl)
      simp [hne]
    | succ m ih =>
      intro a ha
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx
      simp at h1
      by_cases hx1 : x.1 1 ≠ 0
      · rw [ih x.1 hx1, zero_mul]
      · rw [hw_only x.2 (by omega), mul_zero]
  ext e
  change coeff e (subst Φ₁ g) = coeff e (X 0 ^ ν * subst Φ₂ (shiftX1 ζ ν gTilde))
  by_cases he1 : e 1 ≠ 0
  · have hL : coeff e (subst Φ₁ g) = 0 := by
      rw [coeff_subst hsub1]
      refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
      rw [fin2_finsupp_prod d (fun s m ↦ (Φ₁ s) ^ m) (fun _ ↦ pow_zero _)]
      simp only [Φ₁, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      have hprod : X 0 ^ d 0 * (X 0 ^ d 1 * (C ζ + w) ^ d 1) =
          X 0 ^ (d 0 + d 1) * (C ζ + w) ^ d 1 := by rw [pow_add]; ring
      rw [hprod, coeff_X0_pow_mul']
      split_ifs with hle
      · have h1 : (e - Finsupp.single (0 : Fin 2) (d 0 + d 1)) 1 ≠ 0 := by simp [he1]
        rw [hw_pow_only (d 1) _ h1, smul_zero]
      · simp
    have hR : coeff e (X 0 ^ ν * subst Φ₂ (shiftX1 ζ ν gTilde)) = 0 := by
      rw [coeff_X0_pow_mul']
      split_ifs with hle
      · rw [coeff_subst hsub2]
        refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
        rw [fin2_finsupp_prod d (fun s m ↦ (Φ₂ s) ^ m) (fun _ ↦ pow_zero _)]
        simp only [Φ₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [coeff_X0_pow_mul']
        split_ifs with hle2
        · have h1 : ((e - Finsupp.single (0 : Fin 2) ν) -
              Finsupp.single (0 : Fin 2) (d 0)) 1 ≠ 0 := by
            simp [he1]
          rw [hw_only_pow (d 1) _ h1, smul_zero]
        · simp
      · rfl
    rw [hL, hR]
  · push Not at he1
    have he_eq : e = Finsupp.single 0 (e 0) := by ext i; fin_cases i <;> simp [he1]
    rw [he_eq]
    set n := e 0
    by_cases hlt : n < ν
    · have hL : coeff (Finsupp.single 0 n) (subst Φ₁ g) = 0 := by
        rw [coeff_subst hsub1]
        refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
        by_cases hd : totalDeg d < ν
        · rw [hmin d hd, zero_smul]
        · rw [fin2_finsupp_prod d (fun s m ↦ (Φ₁ s) ^ m) (fun _ ↦ pow_zero _)]
          simp only [Φ₁, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
          have hprod : X 0 ^ d 0 * (X 0 ^ d 1 * (C ζ + w) ^ d 1) =
              X 0 ^ (d 0 + d 1) * (C ζ + w) ^ d 1 := by rw [pow_add]; ring
          rw [hprod, coeff_X0_pow_mul']
          simp only [Finsupp.single_apply, Fin.isValue, ↓reduceIte]
          have hnot : ¬ (d 0 + d 1 ≤ n) := by simp only [totalDeg] at hd; omega
          simp [hnot]
      have hR : coeff (Finsupp.single 0 n) (X 0 ^ ν * subst Φ₂ (shiftX1 ζ ν gTilde)) = 0 := by
        rw [coeff_X0_pow_mul']
        simp only [Finsupp.single_apply, Fin.isValue, ↓reduceIte]
        simp [show ¬ (ν ≤ n) by omega]
      rw [hL, hR]
    · have hge : ν ≤ n := by omega
      rw [coeff_X0_pow_mul']
      simp only [Finsupp.single_apply, Fin.isValue, ↓reduceIte, hge]
      have hsub_eq : Finsupp.single (0 : Fin 2) n - Finsupp.single 0 ν =
          Finsupp.single 0 (n - ν) := by
        ext i; fin_cases i <;> simp
      rw [hsub_eq, coeff_subst hsub1, coeff_subst hsub2]
      have hL_fin :
          ∑ᶠ d : Fin 2 →₀ ℕ,
            coeff d g • coeff (Finsupp.single 0 n)
              (d.prod fun s m ↦ (Φ₁ s) ^ m) =
          ∑ m ∈ Finset.range (n - ν + 1), ∑ k ∈ Finset.range (m + ν + 1),
            coeff (Finsupp.single 0 (m + ν - k) + Finsupp.single 1 k) g *
              coeff (Finsupp.single 0 (n - ν - m)) ((C ζ + w) ^ k) := by
        let S_L : Finset (Fin 2 →₀ ℕ) :=
          ((Finset.range (n - ν + 1)).sigma (fun m ↦ Finset.range (m + ν + 1))).image
            (fun p ↦ Finsupp.single (0 : Fin 2) (p.1 + ν - p.2) + Finsupp.single 1 p.2)
        have hsupp : Function.support (fun d : Fin 2 →₀ ℕ ↦
            coeff d g • coeff (Finsupp.single 0 n)
              (d.prod fun s m ↦ (Φ₁ s) ^ m)) ⊆ (S_L : Set (Fin 2 →₀ ℕ)) := by
          intro d hd
          rw [Function.mem_support] at hd
          have hdg : coeff d g ≠ 0 := fun h0 ↦ hd (by rw [h0, zero_smul])
          have hd_ge : ν ≤ totalDeg d := by
            by_contra hlt'; exact hdg (hmin d (by omega))
          rw [fin2_finsupp_prod d (fun s m ↦ (Φ₁ s) ^ m) (fun _ ↦ pow_zero _)] at hd
          simp only [Φ₁, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow] at hd
          have hprod : X 0 ^ d 0 * (X 0 ^ d 1 * (C ζ + w) ^ d 1) =
              X 0 ^ (d 0 + d 1) * (C ζ + w) ^ d 1 := by rw [pow_add]; ring
          rw [hprod, coeff_X0_pow_mul'] at hd
          simp only [Finsupp.single_apply, Fin.isValue, ↓reduceIte] at hd
          have hd_le : d 0 + d 1 ≤ n := by
            by_contra hnot; simp [hnot] at hd
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨⟨d 0 + d 1 - ν, d 1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
            (by dsimp only; simp only [totalDeg] at hd_ge; omega),
            Finset.mem_range.mpr (by dsimp only; simp only [totalDeg] at hd_ge; omega)⟩, ?_⟩
          ext i; fin_cases i <;> (simp only [totalDeg] at hd_ge; simp; try omega)
        rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image]
        · rw [Finset.sum_sigma']
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
          set d := Finsupp.single (0 : Fin 2) (p.1 + ν - p.2) + Finsupp.single 1 p.2
          rw [fin2_finsupp_prod d (fun s m ↦ (Φ₁ s) ^ m) (fun _ ↦ pow_zero _)]
          simp only [Φ₁, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
          have hprod : X 0 ^ d 0 * (X 0 ^ d 1 * (C ζ + w) ^ d 1) =
              X 0 ^ (d 0 + d 1) * (C ζ + w) ^ d 1 := by rw [pow_add]; ring
          rw [hprod, coeff_X0_pow_mul']
          have hd01 : d 0 + d 1 = p.1 + ν := by simp [d]; omega
          have hd1 : d 1 = p.2 := by simp [d]
          rw [hd01, hd1]
          simp only [Finsupp.single_apply, Fin.isValue, ↓reduceIte,
            show p.1 + ν ≤ n by omega, smul_eq_mul]
          have hsub_n : Finsupp.single (0 : Fin 2) n - Finsupp.single 0 (p.1 + ν) =
              Finsupp.single 0 (n - ν - p.1) := by
            ext i; fin_cases i <;> (simp; try omega)
          rw [hsub_n]
        · intro p₁ hp₁ p₂ hp₂ hEq
          rcases p₁ with ⟨a₁, b₁⟩
          rcases p₂ with ⟨a₂, b₂⟩
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
          dsimp only at hp₁ hp₂
          have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
            zero_ne_one, one_ne_zero, add_zero, zero_add] at h0 h1
          simp only [Sigma.mk.injEq, heq_eq_eq]
          exact ⟨by omega, h1⟩
      have hR_fin :
          ∑ᶠ d : Fin 2 →₀ ℕ,
            coeff d (shiftX1 ζ ν gTilde) • coeff (Finsupp.single 0 (n - ν))
              (d.prod fun s m ↦ (Φ₂ s) ^ m) =
          ∑ m ∈ Finset.range (n - ν + 1), ∑ k ∈ Finset.range (m + ν + 1),
            coeff (Finsupp.single 0 (m + ν - k) + Finsupp.single 1 k) g *
              coeff (Finsupp.single 0 (n - ν - m)) ((C ζ + w) ^ k) := by
        let S_R : Finset (Fin 2 →₀ ℕ) :=
          ((Finset.range (n - ν + 1)).sigma (fun m ↦ Finset.range (m + ν + 1))).image
            (fun p ↦ Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2)
        have hsupp : Function.support (fun d : Fin 2 →₀ ℕ ↦
            coeff d (shiftX1 ζ ν gTilde) • coeff (Finsupp.single 0 (n - ν))
              (d.prod fun s m ↦ (Φ₂ s) ^ m)) ⊆ (S_R : Set (Fin 2 →₀ ℕ)) := by
          intro d hd
          rw [Function.mem_support] at hd
          have hd_c : coeff d (shiftX1 ζ ν gTilde) ≠ 0 := fun h0 ↦ hd (by rw [h0, zero_smul])
          rw [coeff_shiftX1] at hd_c
          have hdeg_d1 : d 1 ≤ d 0 + ν := by
            by_contra hgt
            have hdeg_p : (polyAt ν gTilde (d 0)).natDegree ≤ d 0 + ν := by
              refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
              rw [Finset.fold_max_le]
              refine ⟨by omega, fun k hk ↦ ?_⟩
              rw [Finset.mem_range] at hk
              exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ k) (by omega)
            have hdeg_comp :
                ((polyAt ν gTilde (d 0)).comp (Polynomial.X + Polynomial.C ζ)).natDegree ≤
                d 0 + ν := by
              refine le_trans Polynomial.natDegree_comp_le ?_
              simpa using hdeg_p
            exact hd_c (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
          rw [fin2_finsupp_prod d (fun s m ↦ (Φ₂ s) ^ m) (fun _ ↦ pow_zero _)] at hd
          simp only [Φ₂, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
          rw [coeff_X0_pow_mul'] at hd
          simp only [Finsupp.single_apply, Fin.isValue, ↓reduceIte] at hd
          have hd0_le : d 0 ≤ n - ν := by by_contra hnot; simp [hnot] at hd
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨⟨d 0, d 1⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_range.mpr (by dsimp only; omega),
             Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
          ext i; fin_cases i <;> simp
        rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image]
        · rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          have hterm_eq : ∀ j ∈ Finset.range (m + ν + 1),
              coeff (Finsupp.single 0 m + Finsupp.single 1 j) (shiftX1 ζ ν gTilde) •
                coeff (Finsupp.single 0 (n - ν))
                  ((Finsupp.single (0 : Fin 2) m + Finsupp.single 1 j).prod
                    fun s r ↦ (Φ₂ s) ^ r) =
              ((polyAt ν gTilde m).comp (Polynomial.X + Polynomial.C ζ)).coeff j *
                coeff (Finsupp.single 0 (n - ν - m)) (w ^ j) := by
            intro j _
            rw [coeff_shiftX1,
              fin2_finsupp_prod (Finsupp.single 0 m + Finsupp.single 1 j)
                (fun s r ↦ (Φ₂ s) ^ r) (fun _ ↦ pow_zero _)]
            simp only [Φ₂, Matrix.cons_val_zero, Matrix.cons_val_one,
              Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
              zero_ne_one, one_ne_zero, add_zero, zero_add]
            rw [coeff_X0_pow_mul']
            simp only [Finsupp.single_apply, Fin.isValue, ↓reduceIte, show m ≤ n - ν by omega,
              smul_eq_mul]
            have hsub_m : Finsupp.single (0 : Fin 2) (n - ν) - Finsupp.single 0 m =
                Finsupp.single 0 (n - ν - m) := by
              ext i; fin_cases i <;> simp
            rw [hsub_m]
          rw [Finset.sum_congr rfl hterm_eq]
          set P := polyAt ν gTilde m
          have hP_comp : P.comp (Polynomial.X + Polynomial.C ζ) =
              ∑ k ∈ Finset.range (m + ν + 1),
                Polynomial.C (P.coeff k) * (Polynomial.X + Polynomial.C ζ) ^ k := by
            conv_lhs => rw [Polynomial.as_sum_range' P (m + ν + 1) (by
              refine lt_of_le_of_lt
                (le_trans (Polynomial.natDegree_sum_le _ _) ?_) (Nat.lt_succ_self _)
              rw [Finset.fold_max_le]
              refine ⟨by omega, fun k hk ↦ ?_⟩
              rw [Finset.mem_range] at hk
              exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ k) (by omega))]
            simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
            simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.X_pow_comp]
          rw [hP_comp]
          simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hPk : P.coeff k = coeff (Finsupp.single 0 (m + ν - k) + Finsupp.single 1 k) g := by
            simp only [P, polyAt, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow]
            rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
              (fun hnot ↦ by simp at hnot; omega)]
            simp only [↓reduceIte, mul_one]
            change (if (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 ≤
                (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k : Fin 2 →₀ ℕ) 0 + ν then
              coeff (Finsupp.single 0
                ((Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k : Fin 2 →₀ ℕ) 0 + ν -
                  (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1) +
                Finsupp.single 1
                  ((Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1)) g
              else 0) = _
            simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
              zero_ne_one, one_ne_zero, add_zero, zero_add, show k ≤ m + ν by omega]
          rw [hPk]
          have hbin1 : ((Polynomial.X + Polynomial.C ζ) ^ k : Polynomial ℂ) =
              ∑ j ∈ Finset.range (m + ν + 1),
                Polynomial.C (if j ≤ k then ((k.choose j : ℂ) * ζ ^ (k - j)) else 0) *
                  Polynomial.X ^ j := by
            rw [add_pow]
            have hsub : Finset.range (k + 1) ⊆ Finset.range (m + ν + 1) := by
              intro j hj; rw [Finset.mem_range] at hj ⊢; omega
            rw [← Finset.sum_subset hsub (fun j hj hnot ↦ by
              rw [Finset.mem_range] at hj hnot
              simp [show ¬ (j ≤ k) by omega])]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            simp only [show j ≤ k by omega, ↓reduceIte]
            rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast]
            ring
          have hbin2 : (C ζ + w) ^ k =
              ∑ j ∈ Finset.range (m + ν + 1),
                C (if j ≤ k then ((k.choose j : ℂ) * ζ ^ (k - j)) else 0) * w ^ j := by
            rw [add_comm, add_pow]
            have hsub : Finset.range (k + 1) ⊆ Finset.range (m + ν + 1) := by
              intro j hj; rw [Finset.mem_range] at hj ⊢; omega
            rw [← Finset.sum_subset hsub (fun j hj hnot ↦ by
              rw [Finset.mem_range] at hj hnot
              simp [show ¬ (j ≤ k) by omega])]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            simp only [show j ≤ k by omega, ↓reduceIte]
            simp only [map_mul, map_pow, map_natCast]
            ring
          rw [hbin1, hbin2]
          simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (fun hnot ↦ absurd hj hnot)]
          simp only [↓reduceIte, mul_one, coeff_C_mul]
          ring
        · intro p₁ _ p₂ _ hEq
          rcases p₁ with ⟨a₁, b₁⟩
          rcases p₂ with ⟨a₂, b₂⟩
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
          simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
            zero_ne_one, one_ne_zero, add_zero, zero_add] at h0 h1
          simp only [Sigma.mk.injEq, heq_eq_eq]
          exact ⟨h0, h1⟩
      rw [hL_fin, hR_fin]

lemma coeff_subst_X0_only {f w : MvPowerSeries (Fin 2) ℂ}
    (hw0 : constantCoeff w = 0) (hw_only : ∀ e, e 1 ≠ 0 → coeff e w = 0)
    (k : ℕ) :
    evalU0 (subst ![X 0, w + X 1] f) k = evalU0 f k := by
  classical
  let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, w + X 1]
  have hsub : HasSubst Φ :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j
      · exact constantCoeff_X 0
      · simp [Φ, map_add, hw0, constantCoeff_X]
  have hw_X0 : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ w := by
    rw [X0_dvd_iff]
    intro r
    rcases r with _ | r
    · simpa [evalU0, coeff_zero_eq_constantCoeff] using hw0
    · exact hw_only _ (by simp)
  have hpow_evalU0 : ∀ n : ℕ, ∀ r : ℕ,
      evalU0 ((w + X 1) ^ n) r = if r = n then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro r
      rw [pow_zero]
      change coeff (Finsupp.single 1 r) (1 : MvPowerSeries (Fin 2) ℂ) = _
      rw [coeff_one]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; have := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) h1; simpa using this
      · exfalso; apply h1; subst h2; ext i; fin_cases i <;> simp
      · rfl
    | succ m ih =>
      intro r
      rw [pow_succ, mul_add]
      have h1 : evalU0 ((w + X 1) ^ m * w) r = 0 :=
        (X0_dvd_iff _).mp (dvd_mul_of_dvd_right hw_X0 _) r
      rw [evalU0, map_add]
      change evalU0 ((w + X 1) ^ m * w) r + evalU0 ((w + X 1) ^ m * X 1) r = _
      rw [h1, zero_add, mul_comm]
      rcases r with _ | r
      · simp only [Nat.zero_ne_add_one, ↓reduceIte]
        have h0 : evalU0 (X 1 * (w + X 1) ^ m) 0 = constantCoeff (X 1 * (w + X 1) ^ m) := by
          simp [evalU0, coeff_zero_eq_constantCoeff]
        rw [h0, map_mul, constantCoeff_X, zero_mul]
      · rw [evalU0_X1_mul _ (r + 1) (by omega), Nat.add_sub_cancel, ih r]
        split_ifs with h1 h2 h2 <;> first | rfl | omega
  change coeff (Finsupp.single 1 k) (subst Φ f) = evalU0 f k
  rw [coeff_subst hsub]
  rw [finsum_eq_single _ (Finsupp.single 1 k)]
  · rw [fin2_finsupp_prod _ (fun s m ↦ (Φ s) ^ m) (fun _ ↦ pow_zero _)]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finsupp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, pow_zero, one_mul, smul_eq_mul]
    change coeff (Finsupp.single 1 k) f * evalU0 ((w + X 1) ^ k) k = _
    rw [hpow_evalU0 k k]; simp; rfl
  · intro d hd
    rw [fin2_finsupp_prod d (fun s m ↦ (Φ s) ^ m) (fun _ ↦ pow_zero _)]
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hd0 : d 0 = 0
    · rw [hd0, pow_zero, one_mul]
      change coeff d f • evalU0 ((w + X 1) ^ d 1) k = 0
      rw [hpow_evalU0 (d 1) k]
      have hne : k ≠ d 1 := by
        intro hEq; apply hd; ext i; fin_cases i <;> simp [hd0, hEq]
      simp [hne]
    · have hX0 : (X 0 : MvPowerSeries (Fin 2) ℂ) ∣ X 0 ^ d 0 * (w + X 1) ^ d 1 :=
        dvd_mul_of_dvd_left (dvd_pow_self _ hd0) _
      have hz : coeff (Finsupp.single 1 k) (X 0 ^ d 0 * (w + X 1) ^ d 1) = 0 :=
        (X0_dvd_iff _).mp hX0 k
      rw [hz, smul_zero]

lemma subst_X0_only_self {w : MvPowerSeries (Fin 2) ℂ}
    (_hw0 : constantCoeff w = 0) (hw_only : ∀ e, e 1 ≠ 0 → coeff e w = 0)
    (q : MvPowerSeries (Fin 2) ℂ) (hq0 : constantCoeff q = 0) :
    subst ![X 0, q] w = w := by
  let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, q]
  have hsub : HasSubst Φ :=
    hasSubst_of_constantCoeff_zero fun j ↦ by fin_cases j <;> [exact constantCoeff_X 0; exact hq0]
  ext e
  change coeff e (subst Φ w) = coeff e w
  rw [coeff_subst hsub]
  by_cases he1 : e 1 ≠ 0
  · rw [hw_only e he1]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    by_cases hd1 : d 1 ≠ 0
    · rw [hw_only d hd1, zero_smul]
    · push Not at hd1
      rw [fin2_finsupp_prod d (fun s m ↦ (Φ s) ^ m) (fun _ ↦ pow_zero _)]
      simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one,
        hd1, pow_zero, mul_one, X_pow_eq, coeff_monomial]
      have hne : e ≠ Finsupp.single (0 : Fin 2) (d 0) := fun h ↦ he1 (by rw [h]; simp)
      simp [hne]
  · push Not at he1
    have he_eq : e = Finsupp.single 0 (e 0) := by ext i; fin_cases i <;> simp [he1]
    rw [he_eq, finsum_eq_single _ (Finsupp.single 0 (e 0))]
    · rw [fin2_finsupp_prod _ (fun s m ↦ (Φ s) ^ m) (fun _ ↦ pow_zero _)]
      simp [Φ, X_pow_eq]
    · intro d hd
      by_cases hd1 : d 1 ≠ 0
      · rw [hw_only d hd1, zero_smul]
      · push Not at hd1
        rw [fin2_finsupp_prod d (fun s m ↦ (Φ s) ^ m) (fun _ ↦ pow_zero _)]
        simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one,
          hd1, pow_zero, mul_one, X_pow_eq, coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) (e 0) ≠ Finsupp.single 0 (d 0) := by
          intro hEq; apply hd
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
          simp at h0; ext i; fin_cases i <;> simp [hd1, h0]
        simp [hne]

lemma subst_X1_sub_R_dvd {g R : MvPowerSeries (Fin 2) ℂ}
    (hR0 : constantCoeff R = 0) (hR_only : ∀ e, e 1 ≠ 0 → coeff e R = 0)
    (hvan : subst ![X 0, R] g = 0) :
    (X 1 - R) ∣ g := by
  let Φ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, X 1 + R]
  let Ψ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, X 1 - R]
  let Φ0 : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![X 0, 0]
  have hΦ0 : ∀ j, constantCoeff (Φ j) = 0 := fun j ↦ by
    fin_cases j <;> simp [Φ, map_add, constantCoeff_X, hR0]
  have hΨ0 : ∀ j, constantCoeff (Ψ j) = 0 := fun j ↦ by
    fin_cases j <;> simp [Ψ, map_sub, constantCoeff_X, hR0]
  have hsubΦ := hasSubst_of_constantCoeff_zero hΦ0
  have hsubΨ := hasSubst_of_constantCoeff_zero hΨ0
  have hsubV0 : HasSubst Φ0 :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j <;> [exact constantCoeff_X 0; exact map_zero _]
  have hX1_dvd : (X 1 : MvPowerSeries (Fin 2) ℂ) ∣ subst Φ g := by
    rw [X1_dvd_iff]
    intro k
    have hV0_eq : evalV0 (subst Φ g) k =
        coeff (Finsupp.single 0 k) (subst Φ0 (subst Φ g)) := by
      rw [coeff_subst hsubV0, finsum_eq_single _ (Finsupp.single 0 k)]
      · rw [fin2_finsupp_prod _ (fun s m ↦ (Φ0 s) ^ m) (fun _ ↦ pow_zero _)]
        simp [Φ0, evalV0, X_pow_eq]
      · intro d hd
        rw [fin2_finsupp_prod d (fun s m ↦ (Φ0 s) ^ m) (fun _ ↦ pow_zero _)]
        simp only [Φ0, Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases hd1 : d 1 = 0
        · rw [hd1, pow_zero, mul_one, X_pow_eq, coeff_monomial]
          have hne' : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single 0 (d 0) := by
            intro hEq; apply hd
            have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq; simp at this
            ext i; fin_cases i <;> simp [hd1, this]
          simp [hne']
        · rw [zero_pow hd1, mul_zero, map_zero, smul_zero]
    rw [hV0_eq, subst_comp_subst_apply hsubΦ hsubV0]
    have hfun : (fun s : Fin 2 ↦ subst Φ0 (Φ s)) = ![X 0, R] := by
      funext j; fin_cases j
      · simp [Φ, Φ0, subst_X hsubV0]
      · change subst Φ0 (X 1 + R) = R
        rw [← MvPowerSeries.coe_substAlgHom (R := ℂ) hsubV0, map_add, substAlgHom_X,
          MvPowerSeries.coe_substAlgHom (R := ℂ) hsubV0]
        change 0 + subst ![X 0, 0] R = R
        rw [zero_add, subst_X0_only_self hR0 hR_only 0 (map_zero _)]
    rw [hfun, hvan, map_zero]
  rcases hX1_dvd with ⟨u, hu⟩
  have hΨΦ : (fun s : Fin 2 ↦ subst Ψ (Φ s)) = X := by
    funext j; fin_cases j
    · simp [Φ, Ψ, subst_X hsubΨ]
    · change subst Ψ (X 1 + R) = X 1
      rw [← MvPowerSeries.coe_substAlgHom (R := ℂ) hsubΨ, map_add, substAlgHom_X,
        MvPowerSeries.coe_substAlgHom (R := ℂ) hsubΨ]
      change (X 1 - R) + subst ![X 0, X 1 - R] R = X 1
      rw [subst_X0_only_self hR0 hR_only (X 1 - R) (by simp [map_sub, constantCoeff_X, hR0])]
      ring
  refine ⟨subst Ψ u, ?_⟩
  have h1 := congr_arg (substAlgHom (R := ℂ) hsubΨ) hu
  rw [map_mul, substAlgHom_X, MvPowerSeries.coe_substAlgHom (R := ℂ) hsubΨ] at h1
  change subst Ψ (subst Φ g) = (X 1 - R) * subst Ψ u at h1
  rw [subst_comp_subst_apply hsubΦ hsubΨ, hΨΦ, subst_self_eq] at h1
  exact h1

lemma coeff_eq_zero_of_blowX_pow_dvd {P : MvPolynomial (Fin 2) ℂ} {k : ℕ}
    {Q : MvPolynomial (Fin 2) ℂ}
    (h : MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] P =
      MvPolynomial.X 0 ^ k * Q)
    (d : Fin 2 →₀ ℕ) (hd : totalDeg d < k) :
    P.coeff d = 0 := by
  have hX0 : mvPolyToPSAlgHom (MvPolynomial.X 0) = X 0 := by
    ext e; change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 0)
    rw [MvPolynomial.coeff_X, coeff_X_eq]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  have hX1 : mvPolyToPSAlgHom (MvPolynomial.X 1) = X 1 := by
    ext e; change (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).coeff e = coeff e (X 1)
    rw [MvPolynomial.coeff_X, coeff_X_eq]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  have hps : subst ![X 0, X 0 * X 1] (mvPolyToPowerSeries P) =
      X 0 ^ k * mvPolyToPowerSeries Q := by
    rw [subst_mvPolyToPowerSeries ![X 0, X 0 * X 1]
      (fun j ↦ by fin_cases j <;> simp [map_mul, constantCoeff_X]) P]
    have hL : MvPolynomial.eval₂ (algebraMap ℂ (MvPowerSeries (Fin 2) ℂ)) ![X 0, X 0 * X 1] P =
        mvPolyToPowerSeries
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] P) := by
      change MvPolynomial.aeval ![X 0, X 0 * X 1] P =
        mvPolyToPSAlgHom
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] P)
      have hcomp : mvPolyToPSAlgHom.comp
          (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]) =
          MvPolynomial.aeval ![X 0, X 0 * X 1] := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
        fin_cases i
        · simpa using hX0
        · change mvPolyToPSAlgHom (MvPolynomial.X 0 * MvPolynomial.X 1) = X 0 * X 1
          rw [map_mul, hX0, hX1]
      exact (congr_arg (fun f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ ↦ f P)
        hcomp).symm
    rw [hL, h]
    change mvPolyToPSAlgHom (MvPolynomial.X 0 ^ k * Q) = _
    rw [map_mul, map_pow, hX0]; rfl
  set e₀ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (d 0 + d 1) + Finsupp.single 1 (d 1)
  have h1 := congr_arg (coeff e₀) hps
  have hR : coeff e₀ (X 0 ^ k * mvPolyToPowerSeries Q) = 0 := by
    rw [coeff_X0_pow_mul']
    have hlt : ¬ (k ≤ e₀ 0) := by
      simp only [e₀, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero, add_zero]
      simp only [totalDeg] at hd; omega
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hlt)]
  let gTilde : MvPowerSeries (Fin 2) ℂ := fun e ↦
    if e 1 ≤ e 0 + 0 then
      coeff (Finsupp.single 0 (e 0 + 0 - e 1) + Finsupp.single 1 (e 1))
        (mvPolyToPowerSeries P)
    else 0
  have hL0 : subst ![X 0, X 0 * X 1] (mvPolyToPowerSeries P) = X 0 ^ 0 * gTilde :=
    blowX_factor (mvPolyToPowerSeries P) 0 (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _))
  rw [pow_zero, one_mul] at hL0
  have hL := congr_arg (coeff e₀) hL0
  rw [hL, hR] at h1
  have he₀0 : e₀ 0 = d 0 + d 1 := by simp [e₀]
  have he₀1 : e₀ 1 = d 1 := by simp [e₀]
  change (if e₀ 1 ≤ e₀ 0 + 0 then
    coeff (Finsupp.single (0 : Fin 2) (e₀ 0 + 0 - e₀ 1) + Finsupp.single 1 (e₀ 1))
      (mvPolyToPowerSeries P) else 0) = 0 at h1
  rw [he₀0, he₀1, ite_eq_left_iff.mpr (fun h' ↦ absurd (by omega : d 1 ≤ d 0 + d 1 + 0) h'),
    show d 0 + d 1 + 0 - d 1 = d 0 by omega, ← fin2_finsupp_eq d] at h1
  exact h1

end LogarithmicRigidity
