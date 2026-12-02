/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackBoundCore

/-!
# Section 4: Generic Shear, Weighted Bézout Bound, and Harnack Inequality
-/

namespace LogarithmicRigidity

open MvPolynomial

section FieldBezout

variable {K : Type*} [Field K]

/-! ## 4. Generic Shear, Weighted Bézout Bound, and Harnack's Inequality -/

/-- Real shear `K`-algebra endomorphism `x ↦ x + c * y, y ↦ y` on `K[x, y]`. -/
noncomputable def shearMv2 (c : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (fun i : Fin 2 ↦
    if i = 0 then MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 else MvPolynomial.X 1)

lemma shearMv2_eval (c : K) (F : MvPolynomial (Fin 2) K) (u v : K) :
    MvPolynomial.eval ![u, v] (shearMv2 c F) = MvPolynomial.eval ![u + c * v, v] F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [shearMv2]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i <;> simp [shearMv2]

lemma shearMv2_comp (c₁ c₂ : K) (F : MvPolynomial (Fin 2) K) :
    shearMv2 c₂ (shearMv2 c₁ F) = shearMv2 (c₁ + c₂) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [shearMv2]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · rw [map_mul, map_mul, map_mul, hp]
      congr 1
      simp only [shearMv2, MvPolynomial.aeval_X, ↓reduceIte, map_add, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        show (1 : Fin 2) ≠ 0 by decide]
      ring
    · rw [map_mul, map_mul, map_mul, hp]
      simp [shearMv2]

lemma shearMv2_zero (F : MvPolynomial (Fin 2) K) : shearMv2 0 F = F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [shearMv2]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp]
    fin_cases i <;> simp [shearMv2]

/-- `shearMv2 c` as an `K`-algebra equivalence with inverse `shearMv2 (-c)`. -/
noncomputable def shearMv2Equiv (c : K) : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (shearMv2 c) (shearMv2 (-c))
    (AlgHom.ext fun F ↦ by
      change shearMv2 c (shearMv2 (-c) F) = F
      rw [shearMv2_comp, neg_add_cancel, shearMv2_zero])
    (AlgHom.ext fun F ↦ by
      change shearMv2 (-c) (shearMv2 c F) = F
      rw [shearMv2_comp, add_neg_cancel, shearMv2_zero])

lemma shearMv2_totalDegree_le (c : K) (F : MvPolynomial (Fin 2) K) :
    (shearMv2 c F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) ?_
  rw [Finset.sup_le_iff]
  intro m hm
  have hm_deg : m 0 + m 1 ≤ F.totalDegree := by
    have h1 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    exact h1
  have hmon : shearMv2 c (MvPolynomial.monomial m (F.coeff m)) =
      MvPolynomial.C (F.coeff m) *
        (MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1) ^ (m 0) *
        MvPolynomial.X 1 ^ (m 1) := by
    rw [shearMv2, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp [MvPolynomial.algebraMap_eq, mul_assoc]
  rw [hmon]
  have hlin : (MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_of_eq (MvPolynomial.totalDegree_X 0)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  refine le_trans (add_le_add (MvPolynomial.totalDegree_mul _ _) (MvPolynomial.totalDegree_pow _ _)) ?_
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X, mul_one]
  have hpow : ((MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) K) ^ m 0).totalDegree ≤ m 0 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by nlinarith)
  omega

lemma shearMv2_totalDegree (c : K) (F : MvPolynomial (Fin 2) K) :
    (shearMv2 c F).totalDegree = F.totalDegree :=
  le_antisymm (shearMv2_totalDegree_le c F)
    (by simpa [shearMv2_comp, add_neg_cancel, shearMv2_zero] using
      shearMv2_totalDegree_le (-c) (shearMv2 c F))

lemma shearMv2_pderiv0 (c : K) (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv 0 (shearMv2 c F) = shearMv2 c (MvPolynomial.pderiv 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [shearMv2]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp]
      have hX0 : shearMv2 c (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 := by
        simp [shearMv2]
      rw [hX0]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        ↓reduceIte, MvPolynomial.pderiv_C, show (1 : Fin 2) ≠ 0 by decide,
        show (0 : Fin 2) ≠ 1 by decide, mul_zero, zero_mul, add_zero, zero_add,
        map_one, map_zero, mul_one]
    · simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp]
      have hX1 : shearMv2 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [shearMv2]
      rw [hX1]
      simp only [MvPolynomial.pderiv_X, Pi.single_apply, show (1 : Fin 2) ≠ 0 by decide,
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_add, add_zero, map_zero]

lemma shearMv2_pderiv1 (c : K) (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv 1 (shearMv2 c F) =
      MvPolynomial.C c * shearMv2 c (MvPolynomial.pderiv 0 F) +
      shearMv2 c (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [shearMv2]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    fin_cases i
    · simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp]
      have hX0 : shearMv2 c (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 := by
        simp [shearMv2]
      rw [hX0]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        ↓reduceIte, MvPolynomial.pderiv_C, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, mul_zero, zero_mul, zero_add,
        add_zero, map_one, map_zero, mul_one]
      ring
    · simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp]
      have hX1 : shearMv2 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [shearMv2]
      rw [hX1]
      simp only [MvPolynomial.pderiv_X, Pi.single_apply, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
        mul_zero, zero_add, add_zero, map_one, map_zero, mul_one]
      ring

lemma shearMv2_jacobian (c : K) (F G : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv 0 (shearMv2 c F) * MvPolynomial.pderiv 1 (shearMv2 c G) -
    MvPolynomial.pderiv 1 (shearMv2 c F) * MvPolynomial.pderiv 0 (shearMv2 c G) =
      shearMv2 c (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
        MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) := by
  rw [shearMv2_pderiv0, shearMv2_pderiv1, shearMv2_pderiv0, shearMv2_pderiv1,
    map_sub, map_mul, map_mul]
  ring

/-- Top homogeneous part of `F` evaluated at `(t, 1)` as a univariate polynomial in `t`. -/
noncomputable def topHomPoly (F : MvPolynomial (Fin 2) K) (d : ℕ) : Polynomial K :=
  ∑ m ∈ F.support.filter (fun m ↦ m 0 + m 1 = d),
    Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

lemma topHomPoly_ne_zero {F : MvPolynomial (Fin 2) K} (hF : F ≠ 0) :
    topHomPoly F F.totalDegree ≠ 0 := by
  classical
  -- Pick `m₀ ∈ F.support` realizing `F.totalDegree`.
  have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨m₀, hm₀_mem, hm₀_deg⟩ :=
    Finset.exists_mem_eq_sup F.support hne (fun m ↦ m.sum fun _ e ↦ e)
  have hm₀_sum : m₀ 0 + m₀ 1 = F.totalDegree := by
    rw [MvPolynomial.totalDegree, hm₀_deg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hm₀_filt : m₀ ∈ F.support.filter (fun m ↦ m 0 + m 1 = F.totalDegree) :=
    Finset.mem_filter.mpr ⟨hm₀_mem, hm₀_sum⟩
  intro h0
  have hc := congr_arg (fun P : Polynomial K ↦ P.coeff (m₀ 0)) h0
  rw [Polynomial.coeff_zero, topHomPoly, Polynomial.finsetSum_coeff] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hc
    exact MvPolynomial.mem_support_iff.mp hm₀_mem hc
  · intro m hm hne_m
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hm_sum : m 0 + m 1 = F.totalDegree := (Finset.mem_filter.mp hm).2
    have hneq : m₀ 0 ≠ m 0 := by
      intro heq
      apply hne_m; ext i; fin_cases i
      · exact heq.symm
      · omega
    simp [hneq]
  · intro hnot; exact absurd hm₀_filt hnot

/-- The `y^d`-coefficient of `mv2RealToPolyY (shearMv2 c F)` (when `F.totalDegree ≤ d`)
is the constant polynomial `C ((topHomPoly F d).eval c)`. -/
lemma mv2RealToPolyY_shearMv2_coeff_top {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.totalDegree ≤ d) (c : K) :
    (mv2RealToPolyY (shearMv2 c F)).coeff d = Polynomial.C ((topHomPoly F d).eval c) := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum, map_sum, Polynomial.finsetSum_coeff, topHomPoly, Polynomial.eval_finset_sum,
    map_sum]
  rw [← Finset.sum_filter_add_sum_filter_not F.support (fun m ↦ m 0 + m 1 = d)]
  have hzero : ∑ m ∈ F.support.filter (fun m ↦ ¬ m 0 + m 1 = d),
      (mv2RealToPolyY (shearMv2 c (MvPolynomial.monomial m (F.coeff m)))).coeff d = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_mem := (Finset.mem_filter.mp hm).1
    have hm_ne := (Finset.mem_filter.mp hm).2
    have hm_le : m 0 + m 1 ≤ d := by
      have h1 := le_trans (MvPolynomial.le_totalDegree hm_mem) hF
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    have hlt : m 0 + m 1 < d := lt_of_le_of_ne hm_le hm_ne
    have hmon_deg : (shearMv2 c (MvPolynomial.monomial m (F.coeff m))).totalDegree ≤ m 0 + m 1 := by
      refine le_trans (shearMv2_totalDegree_le c _) ?_
      refine le_trans (MvPolynomial.totalDegree_monomial_le m (F.coeff m)) ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      exact le_rfl
    rcases mv2RealToPolyY_coeff_natDegree_le (le_trans hmon_deg (le_refl _)) d with hle | h0
    · omega
    · exact h0
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_sum : m 0 + m 1 = d := (Finset.mem_filter.mp hm).2
  have hmon : mv2RealToPolyY (shearMv2 c (MvPolynomial.monomial m (F.coeff m))) =
      Polynomial.C (Polynomial.C (F.coeff m)) *
        ((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ (m 0) *
          Polynomial.X ^ (m 1)) := by
    rw [shearMv2, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      MvPolynomial.algebraMap_eq, map_mul, map_pow, map_add, mv2RealToPolyY,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
  rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', if_pos (by omega : m 1 ≤ d),
    show d - m 1 = m 0 by omega]
  rw [add_pow, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl,
      mul_one]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, map_mul, map_pow]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      show Polynomial.C (Polynomial.X ^ k * Polynomial.C c ^ (m 0 - k)) * Polynomial.X ^ (m 0 - k) *
          ((Nat.choose (m 0) k : ℕ) : Polynomial (Polynomial K)) =
        Polynomial.C (((Nat.choose (m 0) k : ℕ) : Polynomial K) *
          (Polynomial.X ^ k * Polynomial.C c ^ (m 0 - k))) * Polynomial.X ^ (m 0 - k) by
        simp only [map_mul, map_natCast]; ring]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Relating `(f.comp (X + C (C y₀))).coeff 0` and its derivative and `coeff 1` to `F`, `∂_x F`, `∂_y F`. -/
lemma mv2RealToPolyY_shift_eval (F : MvPolynomial (Fin 2) K) (x₀ y₀ : K) :
    let fs := (mv2RealToPolyY F).comp (Polynomial.X + Polynomial.C (Polynomial.C y₀))
    (fs.coeff 0).eval x₀ = MvPolynomial.eval ![x₀, y₀] F ∧
    (Polynomial.derivative (fs.coeff 0)).eval x₀ =
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 F) ∧
    (fs.coeff 1).eval x₀ = MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simp [mv2RealToPolyY, Polynomial.C_comp]
  | add p q hp hq =>
    rcases hp with ⟨hp0, hpx, hpy⟩
    rcases hq with ⟨hq0, hqx, hqy⟩
    simp only [map_add, Polynomial.add_comp, Polynomial.coeff_add, Polynomial.eval_add,
      Polynomial.derivative_add, hp0, hpx, hpy, hq0, hqx, hqy, and_self]
  | mul_X p i hp =>
    rcases hp with ⟨hp0, hpx, hpy⟩
    fin_cases i
    · -- `p * X 0`
      dsimp only
      have hmul : (mv2RealToPolyY (p * MvPolynomial.X 0)).comp
          (Polynomial.X + Polynomial.C (Polynomial.C y₀)) =
          ((mv2RealToPolyY p).comp (Polynomial.X + Polynomial.C (Polynomial.C y₀))) *
            Polynomial.C Polynomial.X := by
        simp [mv2RealToPolyY, Polynomial.mul_comp, Polynomial.C_comp]
      rw [hmul, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.derivative_mul,
        Polynomial.derivative_X]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        mul_one, map_mul, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        MvPolynomial.eval_X, Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_add, map_add,
        map_one, map_zero]
      refine ⟨by rw [hp0], ?_, ?_⟩
      · rw [hpx, hp0]; ring
      · rw [hpy]; ring
    · -- `p * X 1`
      dsimp only
      have hmul : (mv2RealToPolyY (p * MvPolynomial.X 1)).comp
          (Polynomial.X + Polynomial.C (Polynomial.C y₀)) =
          ((mv2RealToPolyY p).comp (Polynomial.X + Polynomial.C (Polynomial.C y₀))) *
            (Polynomial.X + Polynomial.C (Polynomial.C y₀)) := by
        simp [mv2RealToPolyY, Polynomial.mul_comp, Polynomial.X_comp]
      rw [hmul, mul_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_mul_X_zero, zero_add, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
        Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
        show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
        ↓reduceIte, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
        smul_eq_mul, mul_one, map_one, map_zero, zero_add]
      refine ⟨by rw [hp0], by rw [hpx]; ring, by rw [hp0, hpy]; ring⟩

/-- **Weighted Bézout Intersection Bound with Tangency**:
For an irreducible `F ∈ K[x, y]` of degree `dF ≥ 1` and a nonzero `G ∈ K[x, y]` of degree
`dG ≥ 1` not divisible by `F`, any finite set `S` of common zeros of `F` and `G` and any
subset `T ⊆ S` of tangent/singular common zeros (where `F_x G_y - F_y G_x = 0`) satisfy
`S.card + T.card ≤ dF * dG`. -/
theorem bezout_weighted_count_le [Infinite K] {F G : MvPolynomial (Fin 2) K}
    (hF_irr : Irreducible F) (hG_ne : G ≠ 0) (hnot_dvd : ¬ (F ∣ G))
    (hF_deg : 1 ≤ F.totalDegree) (hG_deg : 1 ≤ G.totalDegree)
    (S T : Finset (K × K)) (hTS : T ⊆ S)
    (hS : ∀ p ∈ S, MvPolynomial.eval ![p.1, p.2] F = 0 ∧ MvPolynomial.eval ![p.1, p.2] G = 0)
    (hT : ∀ p ∈ T, MvPolynomial.eval ![p.1, p.2]
      (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
       MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) = 0) :
    S.card + T.card ≤ F.totalDegree * G.totalDegree := by
  classical
  set dF := F.totalDegree
  set dG := G.totalDegree
  -- Step 1: Choose a generic shear `c : ℝ` such that:
  -- (a) `u(p) = p.1 - c * p.2` is injective on `S`,
  -- (b) `(topHomPoly F dF).eval c ≠ 0`, and
  -- (c) `(topHomPoly G dG).eval c ≠ 0`.
  let badPairs : Finset K :=
    (S ×ˢ S).image fun pq ↦ if pq.1.2 ≠ pq.2.2 then (pq.1.1 - pq.2.1) / (pq.1.2 - pq.2.2) else 0
  let badF : Finset K := (topHomPoly F dF).roots.toFinset
  let badG : Finset K := (topHomPoly G dG).roots.toFinset
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (badPairs ∪ badF ∪ badG)
  have hc_pairs : c ∉ badPairs := fun h ↦ hc (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hc_F : (topHomPoly F dF).eval c ≠ 0 := by
    intro h0
    apply hc
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (topHomPoly_ne_zero hF_irr.ne_zero)).mpr h0)
  have hc_G : (topHomPoly G dG).eval c ≠ 0 := by
    intro h0
    apply hc
    refine Finset.mem_union_right _ ?_
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (topHomPoly_ne_zero hG_ne)).mpr h0)
  have hu_inj : Set.InjOn (fun p : K × K ↦ p.1 - c * p.2) (S : Set (K × K)) := by
    intro p hp q hq heq
    by_contra hne
    by_cases hy : p.2 = q.2
    · have hx : p.1 = q.1 := by linear_combination heq + c * hy
      exact hne (Prod.ext hx hy)
    · apply hc_pairs
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      rw [if_pos hy]
      have hsub : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hy
      dsimp only at heq
      rw [div_eq_iff hsub]
      linear_combination heq
  -- Step 2: Apply `shearMv2 c` to `F` and `G` and form the Sylvester resultant `R ∈ ℝ[x]`.
  set F₁ := shearMv2 c F
  set G₁ := shearMv2 c G
  have hF₁_deg : F₁.totalDegree = dF := shearMv2_totalDegree c F
  have hG₁_deg : G₁.totalDegree = dG := shearMv2_totalDegree c G
  set f := mv2RealToPolyY F₁
  set g := mv2RealToPolyY G₁
  set R : Polynomial K := (sylvesterMat dF dG f g).det
  have hf_bound : ∀ k, (f.coeff k).natDegree + k ≤ dF ∨ f.coeff k = 0 :=
    mv2RealToPolyY_coeff_natDegree_le (le_of_eq hF₁_deg)
  have hg_bound : ∀ k, (g.coeff k).natDegree + k ≤ dG ∨ g.coeff k = 0 :=
    mv2RealToPolyY_coeff_natDegree_le (le_of_eq hG₁_deg)
  have hf_top : f.coeff dF = Polynomial.C ((topHomPoly F dF).eval c) :=
    mv2RealToPolyY_shearMv2_coeff_top (le_refl dF) c
  have hg_top : g.coeff dG = Polynomial.C ((topHomPoly G dG).eval c) :=
    mv2RealToPolyY_shearMv2_coeff_top (le_refl dG) c
  have hf_zero : ∀ k, dF < k → f.coeff k = 0 := fun k hk ↦ by
    rcases hf_bound k with h | h
    · omega
    · exact h
  have hg_zero : ∀ k, dG < k → g.coeff k = 0 := fun k hk ↦ by
    rcases hg_bound k with h | h
    · omega
    · exact h
  have hR_deg : R.natDegree ≤ dF * dG :=
    sylvesterMat_det_natDegree_le hf_bound hg_bound
  -- Step 3: Prove `R ≠ 0` (if `R = 0`, kernel over `FractionRing ℝ[x]` gives `A₀ F₁ + B₀ G₁ = 0`
  -- with `B₀ ≠ 0` and `y`-degree `< dF`, contradicting `F₁` irreducible & `¬ F₁ ∣ G₁`).
  have hR_ne : R ≠ 0 := by
    intro hR0
    let KF := FractionRing (Polynomial K)
    let ι : Polynomial K →+* KF := algebraMap (Polynomial K) KF
    have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial K) KF
    let fK : Polynomial KF := f.map ι
    let gK : Polynomial KF := g.map ι
    have hdetK : (sylvesterMat dF dG fK gK).det = 0 := by
      have hmap : ι.mapMatrix (sylvesterMat dF dG f g) = sylvesterMat dF dG fK gK := by
        ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvesterMat]
        split_ifs <;> simp [fK, gK, Polynomial.coeff_map]
      rw [← hmap, ← RingHom.map_det, show (sylvesterMat dF dG f g).det = R from rfl, hR0, map_zero]
    -- Transpose has det 0, so there is a nonzero row vector `v` with `v * sylvesterMat = 0`.
    have hdetT : (sylvesterMat dF dG fK gK).transpose.det = 0 := by
      rw [Matrix.det_transpose]; exact hdetK
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    let AK : Polynomial KF := ∑ i : Fin dG, Polynomial.C (v ⟨i.1, by omega⟩) * Polynomial.X ^ (dG - 1 - i.1)
    let BK : Polynomial KF := ∑ i : Fin dF, Polynomial.C (v ⟨dG + i.1, by omega⟩) * Polynomial.X ^ (dF - 1 - i.1)
    have hAB_ne : AK ≠ 0 ∨ BK ≠ 0 := by
      by_contra h0; push Not at h0
      apply hv_ne; funext idx
      by_cases hlt : idx.1 < dG
      · have h1 := congr_arg (fun P : Polynomial KF ↦ P.coeff (dG - 1 - idx.1)) h0.1
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at h1
        rw [Finset.sum_eq_single (⟨idx.1, hlt⟩ : Fin dG)] at h1
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h1; exact h1
        · intro i _ hi; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            show dG - 1 - idx.1 ≠ dG - 1 - i.1 by intro h; apply hi; ext; dsimp; omega]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have h1 := congr_arg (fun P : Polynomial KF ↦ P.coeff (dF - 1 - (idx.1 - dG))) h0.2
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at h1
        rw [Finset.sum_eq_single (⟨idx.1 - dG, by omega⟩ : Fin dF)] at h1
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at h1
          have heq : (⟨dG + (idx.1 - dG), by omega⟩ : Fin (dF + dG)) = idx := by ext; dsimp; omega
          rwa [heq] at h1
        · intro i _ hi; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            show dF - 1 - (idx.1 - dG) ≠ dF - 1 - i.1 by intro h; apply hi; ext; dsimp; omega]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hrelK : AK * fK + BK * gK = 0 := by
      ext n
      rw [Polynomial.coeff_zero, Polynomial.coeff_add]
      by_cases hn : n < dF + dG
      · set j : Fin (dF + dG) := ⟨dF + dG - 1 - n, by omega⟩
        have hvj := congr_fun hv_ker j
        rw [Matrix.mulVec, dotProduct] at hvj
        have hsplit : ∑ i : Fin (dF + dG), (sylvesterMat dF dG fK gK).transpose j i * v i =
            (∑ i : Fin dG, sylvesterMat dF dG fK gK ⟨i.1, by omega⟩ j * v ⟨i.1, by omega⟩) +
            (∑ i : Fin dF, sylvesterMat dF dG fK gK ⟨dG + i.1, by omega⟩ j * v ⟨dG + i.1, by omega⟩) := by
          have heq : dF + dG = dG + dF := by omega
          let e : Fin dG ⊕ Fin dF ≃ Fin (dF + dG) := finSumFinEquiv.trans (finCongr heq.symm)
          rw [← Fintype.sum_equiv e (fun t ↦ (sylvesterMat dF dG fK gK).transpose j (e t) * v (e t))
              _ (fun _ ↦ rfl), Fintype.sum_sum_type]
          rfl
        rw [hsplit] at hvj
        simp only [Pi.zero_apply] at hvj
        rw [← hvj, Finset.sum_mul, Finset.sum_mul, Polynomial.finsetSum_coeff,
          Polynomial.finsetSum_coeff]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          simp only [sylvesterMat, i.2, ↓reduceIte]
          by_cases hcond : i.1 ≤ j.1 ∧ j.1 ≤ i.1 + dF
          · have hjv : j.1 = dF + dG - 1 - n := rfl
            rw [if_pos hcond, if_pos (by omega),
              show n - (dG - 1 - i.1) = i.1 + dF - j.1 by omega, mul_comm]
          · rw [if_neg hcond, zero_mul]
            by_cases hle : dG - 1 - i.1 ≤ n
            · rw [if_pos hle]
              have hgt : dF < n - (dG - 1 - i.1) := by dsimp [j] at hcond; omega
              rw [Polynomial.coeff_map, hf_zero _ hgt, map_zero, mul_zero]
            · rw [if_neg hle, mul_zero]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          have hge : ¬ (dG + i.1 < dG) := by omega
          simp only [sylvesterMat, hge, ↓reduceIte, Nat.add_sub_cancel_left]
          by_cases hcond : i.1 ≤ j.1 ∧ j.1 ≤ i.1 + dG
          · have hjv : j.1 = dF + dG - 1 - n := rfl
            rw [if_pos hcond, if_pos (by omega),
              show n - (dF - 1 - i.1) = i.1 + dG - j.1 by omega, mul_comm]
          · rw [if_neg hcond, zero_mul]
            by_cases hle : dF - 1 - i.1 ≤ n
            · rw [if_pos hle]
              have hgt : dG < n - (dF - 1 - i.1) := by dsimp [j] at hcond; omega
              rw [Polynomial.coeff_map, hg_zero _ hgt, map_zero, mul_zero]
            · rw [if_neg hle, mul_zero]
      · have h1 : (AK * fK).coeff n = 0 := by
          rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          split_ifs with hle
          · rw [Polynomial.coeff_map, hf_zero _ (by omega), map_zero, mul_zero]
          · simp
        have h2 : (BK * gK).coeff n = 0 := by
          rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          split_ifs with hle
          · rw [Polynomial.coeff_map, hg_zero _ (by omega), map_zero, mul_zero]
          · simp
        rw [h1, h2, add_zero]
    -- Clear denominators in `Polynomial ℝ` to get `A₀, B₀ ∈ (Polynomial ℝ)[y]` with `A₀ * f + B₀ * g = 0`.
    have hclear : ∀ E : Polynomial KF, ∃ (s : Polynomial K) (E₀ : Polynomial (Polynomial K)),
        s ≠ 0 ∧ E₀.map ι = Polynomial.C (ι s) * E := by
      intro E
      have hex : ∀ j : ℕ, ∃ (a b : Polynomial K), b ≠ 0 ∧ ι b * E.coeff j = ι a := fun j ↦ by
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial K)) (E.coeff j)
        exact ⟨a, b.1, nonZeroDivisors.ne_zero b.2, by simpa [ι, mul_comm] using hab⟩
      choose num den hden hmul using hex
      let S₀ : Polynomial K := ∏ j ∈ E.support, den j
      have hS₀_ne : S₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden j
      let E₀ : Polynomial (Polynomial K) :=
        ∑ j ∈ E.support, Polynomial.C ((∏ k ∈ E.support.erase j, den k) * num j) * Polynomial.X ^ j
      refine ⟨S₀, E₀, hS₀_ne, ?_⟩
      ext j
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, E₀, Polynomial.finsetSum_coeff,
        Polynomial.coeff_X_pow]
      by_cases hj : j ∈ E.support
      · rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm]) (fun hnot ↦ absurd hj hnot)]
        simp only [↓reduceIte, mul_one, map_mul]
        have hS_split : S₀ = (∏ k ∈ E.support.erase j, den k) * den j :=
          (Finset.prod_erase_mul E.support den hj).symm
        rw [hS_split, map_mul, mul_assoc, hmul j]
      · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]
        have hsum0 : (∑ x ∈ E.support,
            (∏ k ∈ E.support.erase x, den k) * num x * (if j = x then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [show j ≠ x by intro h; subst h; exact hj hx]
        rw [hsum0, map_zero]
    obtain ⟨sA, A₁, hsA, hA₁⟩ := hclear AK
    obtain ⟨sB, B₁, hsB, hB₁⟩ := hclear BK
    let A₀ : Polynomial (Polynomial K) := Polynomial.C sB * A₁
    let B₀ : Polynomial (Polynomial K) := Polynomial.C sA * B₁
    have hrel0 : A₀ * f + B₀ * g = 0 := by
      apply Polynomial.map_injective ι hι_inj
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_zero,
        A₀, B₀, hA₁, hB₁]
      change Polynomial.C (ι sB) * (Polynomial.C (ι sA) * AK) * fK +
          Polynomial.C (ι sA) * (Polynomial.C (ι sB) * BK) * gK = 0
      calc Polynomial.C (ι sB) * (Polynomial.C (ι sA) * AK) * fK +
              Polynomial.C (ι sA) * (Polynomial.C (ι sB) * BK) * gK
          = Polynomial.C (ι sA) * Polynomial.C (ι sB) * (AK * fK + BK * gK) := by ring
        _ = 0 := by rw [hrelK, mul_zero]
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      have hc0 := congr_arg (fun P : Polynomial (Polynomial K) ↦ P.coeff dF) h0
      rw [Polynomial.coeff_zero, hf_top] at hc0
      exact hc_F (Polynomial.C_eq_zero.mp hc0)
    have hBK_ne : BK ≠ 0 := by
      intro hBK0
      rw [hBK0, zero_mul, add_zero] at hrelK
      have hfK_ne : fK ≠ 0 := fun h0 ↦ hf_ne (Polynomial.map_injective ι hι_inj (by simpa [fK] using h0))
      have hAK0 : AK = 0 := (mul_eq_zero.mp hrelK).resolve_right hfK_ne
      exact hAB_ne.elim (· hAK0) (· hBK0)
    have hB₀_ne : B₀ ≠ 0 := by
      intro h0
      have hm := congr_arg (Polynomial.map ι) h0
      simp only [B₀, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_zero, hB₁] at hm
      have h1 : Polynomial.C (ι sA) * (Polynomial.C (ι sB) * BK) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr fun h ↦ hsA (hι_inj (by rwa [map_zero])))
          (mul_ne_zero (Polynomial.C_ne_zero.mpr fun h ↦ hsB (hι_inj (by rwa [map_zero]))) hBK_ne)
      exact h1 hm
    -- `B₀` has `y`-degree `< dF`!
    have hB₀_deg : B₀.natDegree < dF := by
      have hBK_deg : BK.natDegree < dF := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨by omega, fun i _ ↦
          lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)⟩
      have hmap_deg : (B₀.map ι).natDegree = B₀.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hι_inj B₀
      rw [← hmap_deg]
      have h1 : B₀.map ι = Polynomial.C (ι (sA * sB)) * BK := by
        simp [B₀, Polynomial.map_mul, Polynomial.map_C, hB₁, mul_assoc]
      rw [h1, Polynomial.natDegree_C_mul (fun h ↦ mul_ne_zero hsA hsB (hι_inj (by rwa [map_zero])))]
      exact hBK_deg
    -- Transfer `A₀ * f + B₀ * g = 0` back to `MvPolynomial (Fin 2) ℝ` via `polyYToMv2Real`!
    let back : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) K))
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)
    have hback_mv : ∀ H : MvPolynomial (Fin 2) K, back (mv2RealToPolyY H) = H := by
      intro H
      induction H using MvPolynomial.induction_on with
      | C r => simp [back, mv2RealToPolyY]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [back, mv2RealToPolyY]
    have hmv_back : ∀ P : Polynomial (Polynomial K), mv2RealToPolyY (back P) = P := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | monomial n a =>
        have ha : mv2RealToPolyY
            (Polynomial.eval₂RingHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
              (MvPolynomial.X 0) a) = Polynomial.C a := by
          induction a using Polynomial.induction_on' with
          | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
          | monomial k r =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
              map_mul, map_pow]
            simp [mv2RealToPolyY, Polynomial.C_mul, Polynomial.C_pow]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          show back (Polynomial.C a) =
            Polynomial.eval₂RingHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
              (MvPolynomial.X 0) a from Polynomial.eval₂_C _ _,
          show back Polynomial.X = MvPolynomial.X 1 from Polynomial.eval₂_X _ _,
          map_mul, map_pow, ha]
        simp [mv2RealToPolyY]
    have hrel_mv : back A₀ * F₁ + back B₀ * G₁ = 0 := by
      have := congr_arg back hrel0
      simpa [map_add, map_mul, map_zero, f, g, hback_mv] using this
    have hF₁_irr : Irreducible F₁ :=
      (MulEquiv.irreducible_iff (shearMv2Equiv c).toMulEquiv).mpr hF_irr
    have hF₁_prime : Prime F₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF₁_irr
    have hF₁_not_dvd_G₁ : ¬ (F₁ ∣ G₁) := fun ⟨Q, hQ⟩ ↦ hnot_dvd ⟨shearMv2 (-c) Q, by
      have := congr_arg (shearMv2 (-c)) hQ
      simpa [F₁, G₁, map_mul, shearMv2_comp, add_neg_cancel, shearMv2_zero] using this⟩
    have hF₁_dvd_B₀ : F₁ ∣ back B₀ :=
      (hF₁_prime.dvd_or_dvd ⟨-back A₀, by linear_combination hrel_mv⟩).resolve_right hF₁_not_dvd_G₁
    rcases hF₁_dvd_B₀ with ⟨Q, hQ⟩
    have hB₀_eq : B₀ = f * mv2RealToPolyY Q := by
      have := congr_arg mv2RealToPolyY hQ
      simpa [f, map_mul, hmv_back] using this
    have hQ_ne : mv2RealToPolyY Q ≠ 0 := fun h0 ↦ hB₀_ne (by rw [hB₀_eq, h0, mul_zero])
    have hf_deg : f.natDegree = dF := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hf_zero k hk
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hf_top]; exact Polynomial.C_ne_zero.mpr hc_F)
    have hB₀_ge : dF ≤ B₀.natDegree := by
      rw [hB₀_eq, Polynomial.natDegree_mul hf_ne hQ_ne, hf_deg]; omega
    omega
  -- Step 4: For each `p ∈ S`, `(X - C (u p)) ∣ R`; and for each `p ∈ T`, `(X - C (u p))^2 ∣ R`!
  let u : K × K → K := fun p ↦ p.1 - c * p.2
  let P_fac : (K × K) → Polynomial K := fun p ↦
    if p ∈ T then (Polynomial.X - Polynomial.C (u p)) ^ 2 else (Polynomial.X - Polynomial.C (u p))
  have hfac_dvd : ∀ p ∈ S, P_fac p ∣ R := by
    intro p hp
    rcases hS p hp with ⟨hFp, hGp⟩
    set u₀ := u p
    set y₀ := p.2
    have hF₁_0 : MvPolynomial.eval ![u₀, y₀] F₁ = 0 := by
      rw [shearMv2_eval]; simpa [u₀, u, y₀] using hFp
    have hG₁_0 : MvPolynomial.eval ![u₀, y₀] G₁ = 0 := by
      rw [shearMv2_eval]; simpa [u₀, u, y₀] using hGp
    -- Shift `y ↦ y + y₀`: `R = det(sylvesterMat dF dG fs gs)` by `sylvesterMat_det_comp_add_C`!
    set fs := f.comp (Polynomial.X + Polynomial.C (Polynomial.C y₀))
    set gs := g.comp (Polynomial.X + Polynomial.C (Polynomial.C y₀))
    have hR_shift : R = (sylvesterMat dF dG fs gs).det :=
      (sylvesterMat_det_comp_add_C f g hf_zero hg_zero (Polynomial.C y₀)).symm
    obtain ⟨hfs0, hfs_dx, hfs_dy⟩ := mv2RealToPolyY_shift_eval F₁ u₀ y₀
    obtain ⟨hgs0, hgs_dx, hgs_dy⟩ := mv2RealToPolyY_shift_eval G₁ u₀ y₀
    have hfs0_val : (fs.coeff 0).eval u₀ = 0 := by rw [hfs0, hF₁_0]
    have hgs0_val : (gs.coeff 0).eval u₀ = 0 := by rw [hgs0, hG₁_0]
    by_cases hpT : p ∈ T
    · simp only [P_fac, hpT, ↓reduceIte]
      rw [hR_shift]
      have hjac1 : MvPolynomial.eval ![u₀, y₀]
          (MvPolynomial.pderiv 0 F₁ * MvPolynomial.pderiv 1 G₁ -
           MvPolynomial.pderiv 1 F₁ * MvPolynomial.pderiv 0 G₁) = 0 := by
        rw [shearMv2_jacobian, shearMv2_eval]
        simpa [u₀, u, y₀] using hT p hpT
      have hjac_eq : (Polynomial.derivative (fs.coeff 0)).eval u₀ * (gs.coeff 1).eval u₀ -
          (fs.coeff 1).eval u₀ * (Polynomial.derivative (gs.coeff 0)).eval u₀ = 0 := by
        rw [hfs_dx, hgs_dy, hgs_dx, hfs_dy]
        simpa [MvPolynomial.eval_sub, MvPolynomial.eval_mul] using hjac1
      exact X_sub_C_sq_dvd_sylvesterMat_det hF_deg hG_deg fs gs u₀ hfs0_val hgs0_val hjac_eq
    · simp only [P_fac, hpT, ↓reduceIte]
      rw [hR_shift, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      -- Evaluate `det(sylvesterMat dF dG fs gs)` at `u₀`: last column is all zeros!
      change (Polynomial.evalRingHom u₀) (sylvesterMat dF dG fs gs).det = 0
      rw [RingHom.map_det]
      apply Matrix.det_eq_zero_of_column_eq_zero (⟨dF + dG - 1, by omega⟩ : Fin (dF + dG))
      intro i
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvesterMat]
      by_cases hi : i.1 < dG
      · rw [if_pos hi]
        by_cases hcond : i.1 ≤ dF + dG - 1 ∧ dF + dG - 1 ≤ i.1 + dF
        · rw [if_pos hcond, show i.1 + dF - (dF + dG - 1) = 0 by omega]
          exact hfs0_val
        · rw [if_neg hcond, map_zero]
      · rw [if_neg hi]
        by_cases hcond : i.1 - dG ≤ dF + dG - 1 ∧ dF + dG - 1 ≤ i.1 - dG + dG
        · rw [if_pos hcond, show i.1 - dG + dG - (dF + dG - 1) = 0 by omega]
          exact hgs0_val
        · rw [if_neg hcond, map_zero]
  -- Step 5: Pairwise coprimality of `{P_fac p | p ∈ S}` gives `∏ p ∈ S, P_fac p ∣ R`!
  have hcop : Set.Pairwise (S : Set (K × K)) (fun p q ↦ IsCoprime (P_fac p) (P_fac q)) := by
    intro p hp q hq hne
    have hu_ne : u p ≠ u q := fun h ↦ hne (hu_inj hp hq h)
    have hlin : IsCoprime (Polynomial.X - Polynomial.C (u p)) (Polynomial.X - Polynomial.C (u q)) := by
      refine ⟨Polynomial.C ((u q - u p)⁻¹), -Polynomial.C ((u q - u p)⁻¹), ?_⟩
      have hsub : u q - u p ≠ 0 := sub_ne_zero.mpr hu_ne.symm
      calc Polynomial.C ((u q - u p)⁻¹) * (Polynomial.X - Polynomial.C (u p)) +
              -Polynomial.C ((u q - u p)⁻¹) * (Polynomial.X - Polynomial.C (u q))
          = Polynomial.C ((u q - u p)⁻¹ * (u q - u p)) := by simp only [map_mul, map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
    dsimp only [P_fac]
    split_ifs
    · exact (hlin.pow_left).pow_right
    · exact hlin.pow_left
    · exact hlin.pow_right
    · exact hlin
  have hprod_dvd : (∏ p ∈ S, P_fac p) ∣ R := Finset.prod_dvd_of_coprime hcop hfac_dvd
  have hprod_deg : (∏ p ∈ S, P_fac p).natDegree = S.card + T.card := by
    have hmon : ∀ p ∈ S, (P_fac p).Monic := fun p _ ↦ by
      dsimp only [P_fac]; split_ifs
      · exact (Polynomial.monic_X_sub_C (u p)).pow 2
      · exact Polynomial.monic_X_sub_C (u p)
    rw [Polynomial.natDegree_prod_of_monic S P_fac hmon]
    have hdeg_p : ∀ p ∈ S, (P_fac p).natDegree = 1 + if p ∈ T then 1 else 0 := fun p _ ↦ by
      dsimp only [P_fac]; split_ifs <;> simp [Polynomial.natDegree_X_sub_C]
    rw [Finset.sum_congr rfl hdeg_p, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hTS]
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hR_ne
  omega

end FieldBezout

/-- Auxiliary: if `G ∈ ℝ[x, y]` vanishes at every point of a periodic orbit `γ` lying on an
irreducible curve `{F = 0}` with `F.totalDegree ≥ 1` and `G ≠ 0`, `¬ (F ∣ G)`, then contradiction. -/
lemma not_eval_eq_zero_on_periodicOrbit {X : PlanarPolyVF} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) {F G : MvPolynomial (Fin 2) ℝ}
    (hF_irr : Irreducible F) (hF_deg : 1 ≤ F.totalDegree)
    (hG_ne : G ≠ 0) (hG_deg : 1 ≤ G.totalDegree) (hnot_dvd : ¬ (F ∣ G))
    (hF : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] F = 0)
    (hG : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] G = 0) : False := by
  have hinf := periodicOrbit_infinite X hper
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (F.totalDegree * G.totalDegree + 1)
  have hle := bezout_weighted_count_le hF_irr hG_ne hnot_dvd hF_deg hG_deg S ∅
    (Finset.empty_subset S)
    (fun p hp ↦ by
      obtain ⟨t, rfl⟩ := hS_sub hp
      exact ⟨hF t, hG t⟩)
    (fun _ hp ↦ absurd hp (Finset.notMem_empty _))
  simp [hS_card] at hle

/-- No periodic orbit of `X` can lie on a degree-1 real polynomial `{F = 0}`. -/
lemma periodicOrbit_not_on_deg1 (X : PlanarPolyVF) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hper : X.IsPeriodicOrbit T γ) {F : MvPolynomial (Fin 2) ℝ}
    (hdeg : F.totalDegree = 1)
    (hon : ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] F = 0) : False := by
  set a : ℝ := F.coeff (Finsupp.single 0 1)
  set b : ℝ := F.coeff (Finsupp.single 1 1)
  set c : ℝ := F.coeff 0
  have hF_eq : F = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
      MvPolynomial.C c := by
    ext e
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C]
    by_cases hsum : e 0 + e 1 ≤ 1
    · have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
        have : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by omega
        rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; left; ext i; fin_cases i <;> simp [h0, h1]
        · right; right; ext i; fin_cases i <;> simp [h0, h1]
      have hne00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
        Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
        Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      rcases hcases with rfl | rfl | rfl <;>
        simp [a, b, c, Finsupp.single_eq_single_iff, hne00, hne01, hne00.symm, hne01.symm]
    · have h0 : F.coeff e = 0 := by
        by_contra hc
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
        rw [hdeg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
        omega
      have hn0 : Finsupp.single (0 : Fin 2) 1 ≠ e := fun h ↦ hsum (by rw [← h]; simp)
      have hn1 : Finsupp.single (1 : Fin 2) 1 ≠ e := fun h ↦ hsum (by rw [← h]; simp)
      have hne0 : (0 : Fin 2 →₀ ℕ) ≠ e := fun h ↦ hsum (by rw [← h]; simp)
      simp [h0, hn0, hn1, hne0]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0
    have hFc : F = MvPolynomial.C c := by rw [hF_eq, h0.1, h0.2]; simp
    rw [hFc, MvPolynomial.totalDegree_C] at hdeg
    omega
  exact periodicOrbit_not_on_line X hper a b c hab fun t ↦ by
    have h := hon t
    rw [hF_eq] at h
    simpa [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- **Harnack's Inequality for Algebraic Limit Cycles on an Irreducible Curve**:
Any irreducible real polynomial `F ∈ ℝ[x, y]` of degree `d ≥ 1` carries at most `hBound d`
pairwise distinct periodic orbits of `X`. -/
theorem harnack_periodicOrbits_on_irred (X : PlanarPolyVF) {F : MvPolynomial (Fin 2) ℝ}
    (hF_irr : Irreducible F) (hd : 1 ≤ F.totalDegree)
    {N : ℕ} (T : Fin N → ℝ) (γ : Fin N → ℝ → ℝ × ℝ)
    (hper : ∀ i, X.IsPeriodicOrbit (T i) (γ i))
    (hon : ∀ i t, MvPolynomial.eval ![(γ i t).1, (γ i t).2] F = 0)
    (hdist : ∀ i j, i ≠ j → Set.range (γ i) ≠ Set.range (γ j)) :
    N ≤ hBound F.totalDegree := by
  classical
  set d := F.totalDegree
  -- Disjointness of distinct orbits.
  have hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (γ i)) (Set.range (γ j)) :=
    fun i j hij ↦ periodicOrbit_disjoint_of_range_ne X (hper i) (hper j) (hdist i j hij)
  -- Case 1: `d = 1` (`hBound 1 = 0`).
  by_cases hd1 : d = 1
  · rw [hd1]; simp only [hBound, aVal]
    by_contra hN
    have hpos : 0 < N := by omega
    exact periodicOrbit_not_on_deg1 X (hper ⟨0, hpos⟩) hd1 (hon ⟨0, hpos⟩)
  -- Case 2: `d = 2` (`hBound 2 = 1`).
  by_cases hd2 : d = 2
  · rw [hd2]; simp only [hBound, aVal, show Even 2 by decide, ↓reduceIte]
    by_contra hN
    have h2 : 2 ≤ N := by omega
    set p₀ := γ ⟨0, by omega⟩ 0
    set p₁ := γ ⟨1, by omega⟩ 0
    have hp_ne : p₀ ≠ p₁ := fun heq ↦
      Set.disjoint_left.mp (hdisj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp))
        ⟨0, rfl⟩ ⟨0, heq.symm⟩
    -- Line through `p₀` and `p₁`: `G(x, y) = (p₁.2 - p₀.2)*(x - p₀.1) - (p₁.1 - p₀.1)*(y - p₀.2)`.
    let a : ℝ := p₁.2 - p₀.2
    let b : ℝ := -(p₁.1 - p₀.1)
    let c₀ : ℝ := -(a * p₀.1 + b * p₀.2)
    let G : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c₀
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0; push Not at h0
      exact hp_ne (Prod.ext (by linarith [h0.2]) (by linarith [h0.1]))
    have hG_deg : G.totalDegree = 1 := by
      apply le_antisymm
      · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
      · rcases hab with ha | hb
        · have hm : Finsupp.single (0 : Fin 2) 1 ∈ G.support := by
            rw [MvPolynomial.mem_support_iff]
            have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
            simp [G, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff, hne]
            exact ha
          have h1 := MvPolynomial.le_totalDegree hm
          rwa [Finsupp.sum_single_index rfl] at h1
        · have hm : Finsupp.single (1 : Fin 2) 1 ∈ G.support := by
            rw [MvPolynomial.mem_support_iff]
            have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
            simp [G, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff, hne]
            exact hb
          have h1 := MvPolynomial.le_totalDegree hm
          rwa [Finsupp.sum_single_index rfl] at h1
    have hG_ne : G ≠ 0 := fun h0 ↦ by rw [h0, MvPolynomial.totalDegree_zero] at hG_deg; omega
    have hnot_dvd : ¬ (F ∣ G) := fun ⟨Q, hQ⟩ ↦ by
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hG_ne (by rw [hQ, h0, mul_zero])
      have hle : F.totalDegree ≤ G.totalDegree := by
        -- Over domain `ℝ`, `totalDegree (F * Q) = F.totalDegree + Q.totalDegree`? Use `G = F * Q` →
        -- Actually simpler: `F.totalDegree = 2`, `G.totalDegree = 1`, check `totalDegree_mul`?
        -- Wait: `MvPolynomial.totalDegree_mul_of_isDomain`? Let's avoid needing it: use `shearMv2`
        -- or `mv2RealToPolyY`? Even simpler: pick `c` where `F` has `y^2` coeff `≠ 0`, then `Q ≠ 0`
        -- gives `y`-deg of `F*Q ≥ 2 > 1 = G.totalDegree`!
        obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((topHomPoly F d).roots.toFinset)
        have hcF : (topHomPoly F d).eval c ≠ 0 := fun h0 ↦ hc (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (topHomPoly_ne_zero hF_irr.ne_zero)).mpr h0))
        have hF₁ := mv2RealToPolyY_shearMv2_coeff_top (F := F) (le_refl d) c
        have hQ₁_ne : mv2RealToPolyY (shearMv2 c Q) ≠ 0 := fun h0 ↦ hQ_ne (by
          have hback : ∀ H : MvPolynomial (Fin 2) ℝ, mv2RealToPolyY H = 0 → H = 0 := fun H hH ↦ by
            let bk := Polynomial.eval₂RingHom
              (Polynomial.eval₂RingHom (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
            have := congr_arg bk hH
            have hinv : ∀ K : MvPolynomial (Fin 2) ℝ, bk (mv2RealToPolyY K) = K := fun K ↦ by
              induction K using MvPolynomial.induction_on with
              | C r => simp [bk, mv2RealToPolyY]
              | add p q hp hq => simp [map_add, hp, hq]
              | mul_X p i hp =>
                rw [map_mul, map_mul, hp]
                fin_cases i <;> simp [bk, mv2RealToPolyY]
            simpa [hinv] using this
          have h1 := hback _ h0
          have h2 := congr_arg (shearMv2 (-c)) h1
          simpa [shearMv2_comp, add_neg_cancel, shearMv2_zero] using h2)
        have hF₁_deg : (mv2RealToPolyY (shearMv2 c F)).natDegree = d := by
          apply le_antisymm
          · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
            rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c F) k with h | h
            · omega
            · exact h
          · exact Polynomial.le_natDegree_of_ne_zero (by rw [hF₁]; exact Polynomial.C_ne_zero.mpr hcF)
        have hF₁_ne : mv2RealToPolyY (shearMv2 c F) ≠ 0 := fun h0 ↦ by
          rw [h0, Polynomial.natDegree_zero] at hF₁_deg; omega
        have hG₁_deg : (mv2RealToPolyY (shearMv2 c G)).natDegree ≤ G.totalDegree := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
          rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c G) k with h | h
          · omega
          · exact h
        have hprod : mv2RealToPolyY (shearMv2 c G) =
            mv2RealToPolyY (shearMv2 c F) * mv2RealToPolyY (shearMv2 c Q) := by
          rw [hQ, map_mul, map_mul]
        rw [hprod, Polynomial.natDegree_mul hF₁_ne hQ₁_ne, hF₁_deg] at hG₁_deg
        omega
      omega
    have hGp₀ : MvPolynomial.eval ![p₀.1, p₀.2] G = 0 := by
      simp only [G, c₀, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hGp₁ : MvPolynomial.eval ![p₁.1, p₁.2] G = 0 := by
      simp only [G, a, b, c₀, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hG_nzero : ∀ i : Fin 2, ∃ t, MvPolynomial.eval ![(γ ⟨i.1, by omega⟩ t).1, (γ ⟨i.1, by omega⟩ t).2] G ≠ 0 := by
      intro i; by_contra hall; push Not at hall
      exact not_eval_eq_zero_on_periodicOrbit (hper ⟨i.1, by omega⟩) hF_irr hd hG_ne
        (by omega) hnot_dvd (hon ⟨i.1, by omega⟩) hall
    -- Each of `γ 0` and `γ 1` contributes weighted count ≥ 2!
    have h0 := periodicOrbit_weighted_zeros X (hper ⟨0, by omega⟩) F G (hon ⟨0, by omega⟩) ⟨0, hGp₀⟩ (hG_nzero 0)
    have h1 := periodicOrbit_weighted_zeros X (hper ⟨1, by omega⟩) F G (hon ⟨1, by omega⟩) ⟨0, hGp₁⟩ (hG_nzero 1)
    -- Build `S₀, T₀ ⊆ range (γ 0)` and `S₁, T₁ ⊆ range (γ 1)` with `Sᵢ.card + Tᵢ.card ≥ 2`.
    have hbuild : ∀ (i : Fin 2),
        (∃ p₁ p₂, p₁ ∈ Set.range (γ ⟨i.1, by omega⟩) ∧ p₂ ∈ Set.range (γ ⟨i.1, by omega⟩) ∧ p₁ ≠ p₂ ∧
          MvPolynomial.eval ![p₁.1, p₁.2] G = 0 ∧ MvPolynomial.eval ![p₂.1, p₂.2] G = 0) ∨
        (∃ p, p ∈ Set.range (γ ⟨i.1, by omega⟩) ∧ MvPolynomial.eval ![p.1, p.2] G = 0 ∧
          MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 F) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 G) -
          MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 1 F) *
            MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 G) = 0) →
        ∃ (Si Ti : Finset (ℝ × ℝ)), Ti ⊆ Si ∧ (∀ p ∈ Si, p ∈ Set.range (γ ⟨i.1, by omega⟩)) ∧
          (∀ p ∈ Si, MvPolynomial.eval ![p.1, p.2] G = 0) ∧
          (∀ p ∈ Ti, MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
            MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) = 0) ∧
          2 ≤ Si.card + Ti.card := by
      intro i h
      rcases h with ⟨q₁, q₂, hq₁, hq₂, hne, hg₁, hg₂⟩ | ⟨q, hq, hg, hjac⟩
      · refine ⟨{q₁, q₂}, ∅, Finset.empty_subset _, ?_, ?_, fun _ hx ↦ absurd hx (Finset.notMem_empty _), ?_⟩
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hq₁
          · rw [Finset.mem_singleton.mp hp']; exact hq₂
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hg₁
          · rw [Finset.mem_singleton.mp hp']; exact hg₂
        · simp [Finset.card_pair hne]
      · refine ⟨{q}, {q}, Finset.Subset.refl _, ?_, ?_, ?_, by simp⟩
        · intro p hp; rw [Finset.mem_singleton.mp hp]; exact hq
        · intro p hp; rw [Finset.mem_singleton.mp hp]; exact hg
        · intro p hp; rw [Finset.mem_singleton.mp hp]
          simpa [map_sub, map_mul] using hjac
    obtain ⟨S₀, T₀, hT₀S₀, hS₀r, hS₀G, hT₀J, hc₀⟩ := hbuild 0 h0
    obtain ⟨S₁, T₁, hT₁S₁, hS₁r, hS₁G, hT₁J, hc₁⟩ := hbuild 1 h1
    have hS_disj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun p hp₀ hp₁ ↦
      Set.disjoint_left.mp (hdisj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)) (hS₀r p hp₀) (hS₁r p hp₁)
    have hT_disj : Disjoint T₀ T₁ := hS_disj.mono hT₀S₀ hT₁S₁
    have hbez := bezout_weighted_count_le hF_irr hG_ne hnot_dvd hd (by omega)
      (S₀ ∪ S₁) (T₀ ∪ T₁) (Finset.union_subset_union hT₀S₀ hT₁S₁)
      (fun p hp ↦ by
        rcases Finset.mem_union.mp hp with hp₀ | hp₁
        · obtain ⟨t, rfl⟩ := hS₀r p hp₀; exact ⟨hon _ t, hS₀G _ hp₀⟩
        · obtain ⟨t, rfl⟩ := hS₁r p hp₁; exact ⟨hon _ t, hS₁G _ hp₁⟩)
      (fun p hp ↦ by
        rcases Finset.mem_union.mp hp with hp₀ | hp₁
        · exact hT₀J p hp₀
        · exact hT₁J p hp₁)
    rw [Finset.card_union_of_disjoint hS_disj, Finset.card_union_of_disjoint hT_disj, hG_deg] at hbez
    omega
  -- Case 3: `d ≥ 3`.
  -- `hBound d = (d - 1) * (d - 2) / 2 + (if d % 2 = 0 then 1 else 0)`.
  -- Set `M := (d - 1) * (d - 2) / 2 + 1`. If `N > hBound d`, then in BOTH parities
  -- `M ≤ N`, and we obtain `S_last : Finset (ℝ × ℝ)` of cardinality `d - 3` on `{F = 0}`
  -- disjoint from `⋃_{i : Fin M} range (γ i)`:
  -- - when `d` is even, `M + 1 ≤ N` so we pick `d - 3` points on the extra orbit `γ M`;
  -- - when `d` is odd, `F` has odd degree `d` in `y` after a generic shear, so by IVT
  --   every line `x - c y = R₀ + k` outside the compact union of the `M` orbits meets `{F = 0}`.
  have hd3 : 3 ≤ d := by omega
  set M := (d - 1) * (d - 2) / 2 + 1
  by_contra hN
  have hM_le_N : M ≤ N := by
    have hhB : hBound d = (d - 1) * (d - 2) / 2 + (if d % 2 = 0 then 1 else 0) := by
      cases hd_eq : d with
      | zero => omega
      | succ k =>
        simp only [hBound, aVal, Nat.even_iff]
    rw [hhB] at hN
    split_ifs at hN <;> omega
  -- Construct the finite set `E` of exponents `(a, b)` with `a + b ≤ d - 2`:
  -- `E.card = d * (d - 1) / 2`.
  let E : Finset (Fin 2 →₀ ℕ) :=
    ((Finset.range (d - 1)) ×ˢ (Finset.range (d - 1))).filter (fun ab ↦ ab.1 + ab.2 ≤ d - 2)
      |>.image fun ab ↦ Finsupp.single (0 : Fin 2) ab.1 + Finsupp.single (1 : Fin 2) ab.2
  have hE_card : E.card = d * (d - 1) / 2 := by
    have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦
        Finsupp.single (0 : Fin 2) ab.1 + Finsupp.single (1 : Fin 2) ab.2)
        (((Finset.range (d - 1)) ×ˢ (Finset.range (d - 1))).filter (fun ab ↦ ab.1 + ab.2 ≤ d - 2)) := by
      intro x _ y _ hxy
      have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hxy
      have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hxy
      simp at h0 h1
      exact Prod.ext h0 h1
    rw [Finset.card_image_of_injOn hinj]
    -- Count `{(a, b) | a + b ≤ d - 2} = ∑ a ∈ range (d - 1), (d - 1 - a) = d * (d - 1) / 2`.
    have hcount : ∀ n : ℕ,
        (((Finset.range n) ×ˢ (Finset.range n)).filter (fun ab ↦ ab.1 + ab.2 < n)).card =
          n * (n + 1) / 2 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have hsplit : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun ab ↦ ab.1 + ab.2 < n + 1)) =
            ((Finset.range n ×ˢ Finset.range n).filter (fun ab ↦ ab.1 + ab.2 < n)) ∪
            ((Finset.range (n + 1)).image (fun a ↦ (a, n - a))) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, hb⟩, hlt⟩
            by_cases hsum : a + b < n
            · left; exact ⟨⟨by omega, by omega⟩, hsum⟩
            · right; exact ⟨a, ha, Prod.ext rfl (by omega)⟩
          · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨a', ha', heq⟩)
            · exact ⟨⟨by omega, by omega⟩, by omega⟩
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact ⟨⟨ha', by omega⟩, by omega⟩
        have hdisj_s : Disjoint ((Finset.range n ×ˢ Finset.range n).filter (fun ab ↦ ab.1 + ab.2 < n))
            ((Finset.range (n + 1)).image (fun a ↦ (a, n - a))) := by
          rw [Finset.disjoint_left]
          intro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at h1 h2
          rcases h2 with ⟨a', ha', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          omega
        rw [hsplit, Finset.card_union_of_disjoint hdisj_s, ih,
          Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), Finset.card_range]
        have h2 : 2 ∣ n * (n + 1) := by
          rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
          · exact ⟨q * (n + 1), by rw [hq]; ring⟩
          · exact ⟨n * (q + 1), by rw [hq]; ring⟩
        obtain ⟨q, hq⟩ := h2
        rw [hq, Nat.mul_div_right _ (by decide : 0 < 2)]
        have h3 : (n + 1) * (n + 1 + 1) = 2 * (q + (n + 1)) := by linarith
        rw [h3, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hfilt : ((Finset.range (d - 1)) ×ˢ (Finset.range (d - 1))).filter (fun ab ↦ ab.1 + ab.2 ≤ d - 2) =
        ((Finset.range (d - 1)) ×ˢ (Finset.range (d - 1))).filter (fun ab ↦ ab.1 + ab.2 < d - 1) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hfilt, hcount (d - 1), show d - 1 + 1 = d by omega, mul_comm]
  -- Construct `S_last : Finset (ℝ × ℝ)` of cardinality `d - 3` on `{F = 0}` disjoint from
  -- `⋃_{i : Fin M} range (γ i)`.
  have hex_S_last : ∃ S_last : Finset (ℝ × ℝ),
      S_last.card = d - 3 ∧
      (∀ p ∈ S_last, MvPolynomial.eval ![p.1, p.2] F = 0) ∧
      (∀ p ∈ S_last, ∀ i : Fin M, p ∉ Set.range (γ ⟨i.1, by omega⟩)) := by
    by_cases hpar : d % 2 = 0
    · have hNM : M + 1 ≤ N := by
        have hhB : hBound d = M := by
          cases hd_eq : d with
          | zero => omega
          | succ k =>
            have hk : (k + 1) % 2 = 0 := by omega
            simp only [hBound, aVal, Nat.even_iff, hk, ↓reduceIte, M]
        omega
      obtain ⟨S_last, hS_last_sub, hS_last_card⟩ :=
        (periodicOrbit_infinite X (hper ⟨M, by omega⟩)).exists_subset_card_eq (d - 3)
      refine ⟨S_last, hS_last_card, fun p hp ↦ ?_, fun p hp i hi ↦ ?_⟩
      · obtain ⟨t, rfl⟩ := hS_last_sub hp
        exact hon ⟨M, by omega⟩ t
      · exact Set.disjoint_left.mp
          (hdisj ⟨i.1, by omega⟩ ⟨M, by omega⟩
            (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega))
          hi (hS_last_sub hp)
    · -- `d` is odd (`d % 2 = 1`): use a generic shear and IVT for odd-degree real polynomials.
      have hodd : Odd d := Nat.odd_iff.mpr (by omega)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((topHomPoly F d).roots.toFinset)
      have hcF : (topHomPoly F d).eval c ≠ 0 := fun h0 ↦ hc (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (topHomPoly_ne_zero hF_irr.ne_zero)).mpr h0))
      -- Bound `(γ i t).1 - c * (γ i t).2` uniformly over all `i : Fin M` and `t : ℝ`.
      have hbdd_i : ∀ i : Fin M, ∃ B : ℝ, ∀ t : ℝ,
          (γ ⟨i.1, by omega⟩ t).1 - c * (γ ⟨i.1, by omega⟩ t).2 ≤ B := by
        intro i
        set Ti := T ⟨i.1, by omega⟩
        set γi := γ ⟨i.1, by omega⟩
        have hpi := hper ⟨i.1, by omega⟩
        have hTi_pos : 0 < Ti := hpi.1
        have hcont : Continuous (fun t ↦ (γi t).1 - c * (γi t).2) := by
          have h1 : Continuous (fun t ↦ (γi t).1) :=
            continuous_iff_continuousAt.mpr fun t ↦ (hpi.2.1 t).continuousAt
          have h2 : Continuous (fun t ↦ (γi t).2) :=
            continuous_iff_continuousAt.mpr fun t ↦ (hpi.2.2.1 t).continuousAt
          exact h1.sub (continuous_const.mul h2)
        obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Ti)).bddAbove_image hcont.continuousOn
        refine ⟨B, fun t ↦ ?_⟩
        -- Reduce `t` modulo `Ti` into `[0, Ti]`.
        have hper_z : ∀ n : ℤ, ∀ s : ℝ, γi (s + (n : ℝ) * Ti) = γi s := by
          intro n
          induction n using Int.induction_on with
          | zero => intro s; simp
          | succ k ih =>
            intro s
            have hstep : s + (((k : ℤ) + 1 : ℤ) : ℝ) * Ti = (s + ((k : ℤ) : ℝ) * Ti) + Ti := by
              push_cast; ring
            have hper1 : γi ((s + ((k : ℤ) : ℝ) * Ti) + Ti) = γi (s + ((k : ℤ) : ℝ) * Ti) :=
              hpi.2.2.2.1 _
            rw [hstep, hper1, ih]
          | pred k ih =>
            intro s
            have hstep : s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Ti + Ti = s + (((-(k : ℤ) : ℤ) : ℝ)) * Ti := by
              push_cast; ring
            have hper1 : γi (s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Ti + Ti) =
                γi (s + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Ti) := hpi.2.2.2.1 _
            rw [← hper1, hstep, ih]
        set n : ℤ := ⌊t / Ti⌋
        set s : ℝ := t - (n : ℝ) * Ti
        have hs0 : 0 ≤ s := by
          have hle : (n : ℝ) ≤ t / Ti := Int.floor_le (t / Ti)
          have := (mul_le_mul_iff_left₀ hTi_pos).mpr hle
          rw [div_mul_cancel₀ _ (ne_of_gt hTi_pos)] at this
          linarith
        have hsT : s ≤ Ti := by
          have hlt : t / Ti < (n : ℝ) + 1 := Int.lt_floor_add_one (t / Ti)
          have := (mul_lt_mul_iff_left₀ hTi_pos).mpr hlt
          rw [div_mul_cancel₀ _ (ne_of_gt hTi_pos)] at this
          linarith
        have hγeq : γi t = γi s := by
          have : t = s + (n : ℝ) * Ti := by simp [s]
          rw [this, hper_z]
        rw [hγeq]
        exact hB ⟨s, ⟨hs0, hsT⟩, rfl⟩
      choose B_i hB_i using hbdd_i
      let R₀ : ℝ := (∑ i : Fin M, |B_i i|) + 1
      have hR₀ : ∀ i : Fin M, ∀ t : ℝ, (γ ⟨i.1, by omega⟩ t).1 - c * (γ ⟨i.1, by omega⟩ t).2 < R₀ := by
        intro i t
        have h1 : B_i i ≤ |B_i i| := le_abs_self _
        have h2 : |B_i i| ≤ ∑ j : Fin M, |B_i j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (B_i j)) (Finset.mem_univ i)
        linarith [hB_i i t]
      -- Helper: every univariate real polynomial of odd degree has a real root.
      have hodd_root : ∀ p : Polynomial ℝ, Odd p.natDegree → ∃ v : ℝ, p.eval v = 0 := by
        intro p hp_odd
        have hpos_deg : 0 < p.natDegree := by
          rcases hp_odd with ⟨k, hk⟩; omega
        have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hpos_deg; omega
        have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
        -- Reduce to `0 < p.leadingCoeff` by negating if needed.
        suffices hpos_case : ∀ q : Polynomial ℝ, Odd q.natDegree → 0 < q.leadingCoeff →
            ∃ v : ℝ, q.eval v = 0 by
          rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
          · have hq_deg : (-p).natDegree = p.natDegree := Polynomial.natDegree_neg p
            have hq_lc : 0 < (-p).leadingCoeff := by
              rw [Polynomial.leadingCoeff_neg]; linarith
            obtain ⟨v, hv⟩ := hpos_case (-p) (hq_deg ▸ hp_odd) hq_lc
            exact ⟨v, by simpa using hv⟩
          · exact hpos_case p hp_odd hpos
        intro q hq_odd hq_lc
        have hq_deg_pos : 0 < q.degree := by
          rw [Polynomial.degree_eq_natDegree (Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hq_lc))]
          rcases hq_odd with ⟨k, hk⟩
          exact_mod_cast (by omega : 0 < q.natDegree)
        have htend_pos : Filter.Tendsto (fun y ↦ q.eval y) Filter.atTop Filter.atTop :=
          Polynomial.tendsto_atTop_of_leadingCoeff_nonneg q hq_deg_pos (le_of_lt hq_lc)
        obtain ⟨b, hb_pos, hb_val⟩ : ∃ b : ℝ, 0 < b ∧ 0 ≤ q.eval b := by
          have hev := (htend_pos.eventually (Filter.eventually_ge_atTop (0 : ℝ))).and
            (Filter.eventually_gt_atTop (0 : ℝ))
          rcases hev.exists with ⟨b, h1, h2⟩
          exact ⟨b, h2, h1⟩
        let r : Polynomial ℝ := -(q.comp (-Polynomial.X))
        have hr_eval : ∀ y : ℝ, r.eval y = -(q.eval (-y)) := by
          intro y; simp [r, Polynomial.eval_comp]
        have hr_deg : r.natDegree = q.natDegree := by
          simp only [r, Polynomial.natDegree_neg, Polynomial.natDegree_comp,
            Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
        have hr_lc : r.leadingCoeff = q.leadingCoeff := by
          have h1 : (q.comp (-Polynomial.X)).leadingCoeff =
              q.leadingCoeff * (-Polynomial.X : Polynomial ℝ).leadingCoeff ^ q.natDegree := by
            have hneX : (-Polynomial.X : Polynomial ℝ).natDegree ≠ 0 := by simp
            exact Polynomial.leadingCoeff_comp hneX
          have h2 : (-Polynomial.X : Polynomial ℝ).leadingCoeff = -1 := by simp
          rw [Polynomial.leadingCoeff_neg, h1, h2, hq_odd.neg_one_pow]
          ring
        have hr_deg_pos : 0 < r.degree := by
          rw [Polynomial.degree_eq_natDegree (Polynomial.leadingCoeff_ne_zero.mp (by rw [hr_lc]; exact ne_of_gt hq_lc))]
          rw [hr_deg]
          rcases hq_odd with ⟨k, hk⟩
          exact_mod_cast (by omega : 0 < q.natDegree)
        have htend_neg : Filter.Tendsto (fun y ↦ r.eval y) Filter.atTop Filter.atTop :=
          Polynomial.tendsto_atTop_of_leadingCoeff_nonneg r hr_deg_pos (by rw [hr_lc]; exact le_of_lt hq_lc)
        obtain ⟨a, ha_pos, ha_val⟩ : ∃ a : ℝ, 0 < a ∧ q.eval (-a) ≤ 0 := by
          have hev := (htend_neg.eventually (Filter.eventually_ge_atTop (0 : ℝ))).and
            (Filter.eventually_gt_atTop (0 : ℝ))
          rcases hev.exists with ⟨a, h1, h2⟩
          rw [hr_eval] at h1
          exact ⟨a, h2, by linarith⟩
        have hivt := intermediate_value_Icc (by linarith : -a ≤ b) q.continuous.continuousOn
        have hmem : (0 : ℝ) ∈ Set.Icc (q.eval (-a)) (q.eval b) := ⟨ha_val, hb_val⟩
        obtain ⟨v, _, hv⟩ := hivt hmem
        exact ⟨v, hv⟩
      -- For each `k : Fin (d - 3)`, specialize `shearMv2 c F` at `u = R₀ + k` and find a real root `v_k`.
      have hpt_k : ∀ k : Fin (d - 3), ∃ v : ℝ,
          MvPolynomial.eval ![(R₀ + (k.1 : ℝ)) + c * v, v] F = 0 := by
        intro k
        set uk : ℝ := R₀ + (k.1 : ℝ)
        let pk : Polynomial ℝ := (mv2RealToPolyY (shearMv2 c F)).map (Polynomial.evalRingHom uk)
        have hpk_eval : ∀ v : ℝ, pk.eval v = MvPolynomial.eval ![uk + c * v, v] F := by
          intro v
          rw [← shearMv2_eval c F uk v]
          dsimp only [pk]
          have hmv : ∀ K : MvPolynomial (Fin 2) ℝ,
              Polynomial.eval v ((mv2RealToPolyY K).map (Polynomial.evalRingHom uk)) =
                MvPolynomial.eval ![uk, v] K := fun K ↦ by
            induction K using MvPolynomial.induction_on with
            | C r => simp [mv2RealToPolyY]
            | add p q hp hq => simp [map_add, hp, hq]
            | mul_X p i hp =>
              rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
              fin_cases i <;> simp [mv2RealToPolyY]
          exact hmv (shearMv2 c F)
        have hpk_deg : pk.natDegree = d := by
          apply le_antisymm
          · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
            simp only [pk, Polynomial.coeff_map]
            rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c F) j with h | h
            · omega
            · rw [h, map_zero]
          · refine Polynomial.le_natDegree_of_ne_zero ?_
            simp only [pk, Polynomial.coeff_map, mv2RealToPolyY_shearMv2_coeff_top (le_refl d) c,
              Polynomial.coe_evalRingHom, Polynomial.eval_C]
            exact hcF
        obtain ⟨v, hv⟩ := hodd_root pk (hpk_deg ▸ hodd)
        exact ⟨v, by rwa [← hpk_eval]⟩
      choose vk hvk using hpt_k
      let fpt : Fin (d - 3) → ℝ × ℝ := fun k ↦ ((R₀ + (k.1 : ℝ)) + c * vk k, vk k)
      have hfpt_inj : Function.Injective fpt := by
        intro k₁ k₂ heq
        have h1 := congr_arg Prod.fst heq
        have h2 := congr_arg Prod.snd heq
        dsimp [fpt] at h1 h2
        rw [h2] at h1
        have hk : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by linarith
        exact Fin.ext (Nat.cast_injective hk)
      refine ⟨Finset.univ.image fpt, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hfpt_inj, Finset.card_fin]
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
        exact hvk k
      · intro p hp i hi
        rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
        rcases hi with ⟨t, ht⟩
        have hlt := hR₀ i t
        rw [ht] at hlt
        dsimp [fpt] at hlt
        have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
        linarith
  obtain ⟨S_last, hS_last_card, hS_last_F, hS_last_out⟩ := hex_S_last
  let pts : Fin M ⊕ S_last → ℝ × ℝ := fun x ↦
    match x with
    | Sum.inl i => γ ⟨i.1, by omega⟩ 0
    | Sum.inr p => p.1
  -- Linear evaluation map `(E → ℝ) →ₗ[ℝ] (Fin M ⊕ S_last → ℝ)`:
  let evalMap : (E → ℝ) →ₗ[ℝ] (Fin M ⊕ S_last → ℝ) :=
    { toFun := fun v x ↦ ∑ m : E, v m * ((pts x).1 ^ (m.1 0) * (pts x).2 ^ (m.1 1))
      map_add' := fun v w ↦ by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by ext x; simp [Finset.mul_sum, mul_assoc] }
  have hdim_lt : Module.finrank ℝ (Fin M ⊕ S_last → ℝ) < Module.finrank ℝ (E → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_coe, hS_last_card, hE_card]
    -- Show `M + (d - 3) < d * (d - 1) / 2`, i.e., `(d-1)*(d-2)/2 + 1 + (d-3) < d*(d-1)/2`!
    have h2a : 2 ∣ (d - 1) * (d - 2) := by
      rcases Nat.even_or_odd (d - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q * (d - 2), by rw [hq]; ring⟩
      · exact ⟨(d - 1) * q, by rw [show d - 2 = 2 * q by omega]; ring⟩
    have h2b : 2 ∣ d * (d - 1) := by
      rcases Nat.even_or_odd d with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q * (d - 1), by rw [hq]; ring⟩
      · exact ⟨d * q, by rw [show d - 1 = 2 * q by omega]; ring⟩
    obtain ⟨a, ha⟩ := h2a
    obtain ⟨b, hb⟩ := h2b
    change (d - 1) * (d - 2) / 2 + 1 + (d - 3) < d * (d - 1) / 2
    rw [ha, hb, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]
    have hdiff : d * (d - 1) = (d - 1) * (d - 2) + 2 * (d - 1) := by
      rw [mul_comm d (d - 1), mul_comm 2 (d - 1), ← mul_add, show d - 2 + 2 = d by omega]
    omega
  -- By rank-nullity, `evalMap` has a nonzero kernel vector `v ≠ 0`!
  have hker_ne : LinearMap.ker evalMap ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective evalMap := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  -- Build `G = ∑ m : E, C (v m) * X 0 ^ (m 0) * X 1 ^ (m 1)`.
  let G : MvPolynomial (Fin 2) ℝ :=
    ∑ m : E, MvPolynomial.monomial m.1 (v m)
  have hG_ne : G ≠ 0 := by
    intro h0
    apply hv_ne; ext m
    have hc := congr_arg (fun q ↦ q.coeff m.1) h0
    rw [show (0 : MvPolynomial (Fin 2) ℝ).coeff m.1 = 0 from rfl, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single m] at hc
    · simpa [MvPolynomial.coeff_monomial] using hc
    · intro m' _ hne; simp [MvPolynomial.coeff_monomial, Subtype.coe_ne_coe.mpr hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hG_deg_le : G.totalDegree ≤ d - 2 := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro m _
    refine le_trans (MvPolynomial.totalDegree_monomial_le m.1 (v m)) ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    rcases Finset.mem_image.mp m.2 with ⟨⟨a, b⟩, hab, heq⟩
    have hle := (Finset.mem_filter.mp hab).2
    rw [← heq]; simp; omega
  have hG_eval : ∀ x : Fin M ⊕ S_last, MvPolynomial.eval ![(pts x).1, (pts x).2] G = 0 := by
    intro x
    have h1 := congr_fun (LinearMap.mem_ker.mp hv_ker) x
    simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
    rw [← h1]
    simp only [G, map_sum, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hG_deg_pos : 1 ≤ G.totalDegree := by
    by_contra h0
    have hd0 : G.totalDegree = 0 := by omega
    have hGc : G = MvPolynomial.C (MvPolynomial.constantCoeff G) := by
      ext e
      rw [MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp [← MvPolynomial.constantCoeff_eq]
      · rw [if_neg (Ne.symm he)]
        by_contra hc
        have hmem : e ∈ G.support := MvPolynomial.mem_support_iff.mpr hc
        have hle := MvPolynomial.le_totalDegree hmem
        rw [hd0, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle
        apply he; ext i; fin_cases i <;> simp <;> omega
    have hval := hG_eval (Sum.inl ⟨0, by omega⟩)
    rw [hGc, MvPolynomial.eval_C] at hval
    exact hG_ne (by rw [hGc, hval, map_zero])
  have hnot_dvd : ¬ (F ∣ G) := fun ⟨Q, hQ⟩ ↦ by
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hG_ne (by rw [hQ, h0, mul_zero])
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((topHomPoly F d).roots.toFinset)
    have hcF : (topHomPoly F d).eval c ≠ 0 := fun h0 ↦ hc (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (topHomPoly_ne_zero hF_irr.ne_zero)).mpr h0))
    have hF₁ := mv2RealToPolyY_shearMv2_coeff_top (F := F) (le_refl d) c
    have hQ₁_ne : mv2RealToPolyY (shearMv2 c Q) ≠ 0 := fun h0 ↦ hQ_ne (by
      let bk := Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ))
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
      have hinv : ∀ K : MvPolynomial (Fin 2) ℝ, bk (mv2RealToPolyY K) = K := fun K ↦ by
        induction K using MvPolynomial.induction_on with
        | C r => simp [bk, mv2RealToPolyY]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, hp]
          fin_cases i <;> simp [bk, mv2RealToPolyY]
      have h1 : shearMv2 c Q = 0 := by
        simpa [hinv] using congr_arg bk h0
      simpa [shearMv2_comp, add_neg_cancel, shearMv2_zero] using congr_arg (shearMv2 (-c)) h1)
    have hF₁_deg : (mv2RealToPolyY (shearMv2 c F)).natDegree = d := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c F) k with h | h
        · omega
        · exact h
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hF₁]; exact Polynomial.C_ne_zero.mpr hcF)
    have hF₁_ne : mv2RealToPolyY (shearMv2 c F) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hF₁_deg; omega
    have hG₁_deg : (mv2RealToPolyY (shearMv2 c G)).natDegree ≤ G.totalDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rcases mv2RealToPolyY_coeff_natDegree_le (shearMv2_totalDegree_le c G) k with h | h
      · omega
      · exact h
    have hprod : mv2RealToPolyY (shearMv2 c G) =
        mv2RealToPolyY (shearMv2 c F) * mv2RealToPolyY (shearMv2 c Q) := by
      rw [hQ, map_mul, map_mul]
    rw [hprod, Polynomial.natDegree_mul hF₁_ne hQ₁_ne, hF₁_deg] at hG₁_deg
    omega
  -- For each `i : Fin M`, `G` vanishes at `γ i 0` and is not identically zero on `γ i`,
  -- so `periodicOrbit_weighted_zeros` gives `Sᵢ, Tᵢ ⊆ range (γ i)` with `Sᵢ.card + Tᵢ.card ≥ 2`!
  have hpiece : ∀ i : Fin M,
      ∃ (Si Ti : Finset (ℝ × ℝ)), Ti ⊆ Si ∧
        (∀ p ∈ Si, p ∈ Set.range (γ ⟨i.1, by omega⟩)) ∧
        (∀ p ∈ Si, MvPolynomial.eval ![p.1, p.2] G = 0) ∧
        (∀ p ∈ Ti, MvPolynomial.eval ![p.1, p.2] (MvPolynomial.pderiv 0 F * MvPolynomial.pderiv 1 G -
          MvPolynomial.pderiv 1 F * MvPolynomial.pderiv 0 G) = 0) ∧
        2 ≤ Si.card + Ti.card := by
    intro i
    have hGn0 : ∃ t, MvPolynomial.eval ![(γ ⟨i.1, by omega⟩ t).1, (γ ⟨i.1, by omega⟩ t).2] G ≠ 0 := by
      by_contra hall; push Not at hall
      exact not_eval_eq_zero_on_periodicOrbit (hper ⟨i.1, by omega⟩) hF_irr hd hG_ne
        hG_deg_pos hnot_dvd (hon ⟨i.1, by omega⟩) hall
    have hw := periodicOrbit_weighted_zeros X (hper ⟨i.1, by omega⟩) F G (hon ⟨i.1, by omega⟩)
      ⟨0, hG_eval (Sum.inl i)⟩ hGn0
    rcases hw with ⟨q₁, q₂, hq₁, hq₂, hne, hg₁, hg₂⟩ | ⟨q, hq, hg, hjac⟩
    · refine ⟨{q₁, q₂}, ∅, Finset.empty_subset _, ?_, ?_,
        fun _ hx ↦ absurd hx (Finset.notMem_empty _), by simp [Finset.card_pair hne]⟩
      · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hq₁
        · rw [Finset.mem_singleton.mp hp']; exact hq₂
      · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hg₁
        · rw [Finset.mem_singleton.mp hp']; exact hg₂
    · refine ⟨{q}, {q}, Finset.Subset.refl _, ?_, ?_, ?_, by simp⟩
      · intro p hp; rw [Finset.mem_singleton.mp hp]; exact hq
      · intro p hp; rw [Finset.mem_singleton.mp hp]; exact hg
      · intro p hp; rw [Finset.mem_singleton.mp hp]
        simpa [map_sub, map_mul] using hjac
  choose S_fam T_fam hTS_fam hSr_fam hSG_fam hTJ_fam hcard_fam using hpiece
  -- Take disjoint union over `Fin M` plus `S_last` on `γ M`!
  let S_all : Finset (ℝ × ℝ) := (Finset.univ.biUnion S_fam) ∪ S_last
  let T_all : Finset (ℝ × ℝ) := Finset.univ.biUnion T_fam
  have hS_pair : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) S_fam := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun p hpi hpj ↦
      Set.disjoint_left.mp (hdisj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        (fun h ↦ hij (Fin.ext (congr_arg (Fin.val : Fin N → ℕ) h))))
        (hSr_fam i p hpi) (hSr_fam j p hpj)
  have hT_pair : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) T_fam :=
    fun i hi j hj hij ↦ (hS_pair hi hj hij).mono (hTS_fam i) (hTS_fam j)
  have hS_last_disj : Disjoint (Finset.univ.biUnion S_fam) S_last := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨i, _, hpi⟩
    exact hS_last_out p hp2 i (hSr_fam i p hpi)
  have hbez := bezout_weighted_count_le hF_irr hG_ne hnot_dvd hd hG_deg_pos
    S_all T_all (Finset.Subset.trans (Finset.biUnion_mono fun i _ ↦ hTS_fam i) Finset.subset_union_left)
    (fun p hp ↦ by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rcases Finset.mem_biUnion.mp hp1 with ⟨i, _, hpi⟩
        obtain ⟨t, rfl⟩ := hSr_fam i p hpi
        exact ⟨hon _ t, hSG_fam i _ hpi⟩
      · exact ⟨hS_last_F p hp2, hG_eval (Sum.inr ⟨p, hp2⟩)⟩)
    (fun p hp ↦ by
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      exact hTJ_fam i p hpi)
  have hcard_S : S_all.card = (∑ i : Fin M, (S_fam i).card) + (d - 3) := by
    rw [Finset.card_union_of_disjoint hS_last_disj, Finset.card_biUnion hS_pair, hS_last_card]
  have hcard_T : T_all.card = ∑ i : Fin M, (T_fam i).card := Finset.card_biUnion hT_pair
  have hsum_ge : 2 * M ≤ (∑ i : Fin M, (S_fam i).card) + ∑ i : Fin M, (T_fam i).card := by
    rw [← Finset.sum_add_distrib]
    calc 2 * M = ∑ _i : Fin M, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin M, ((S_fam i).card + (T_fam i).card) :=
        Finset.sum_le_sum fun i _ ↦ hcard_fam i
  have hmul_le : d * G.totalDegree ≤ d * (d - 2) := Nat.mul_le_mul_left d hG_deg_le
  -- Arithmetic contradiction: `2 * M + (d - 3) = d * (d - 2) + 1 > d * (d - 2)`!
  have h2M : 2 * M + (d - 3) = d * (d - 2) + 1 := by
    have h2 : 2 ∣ (d - 1) * (d - 2) := by
      rcases Nat.even_or_odd (d - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q * (d - 2), by rw [hq]; ring⟩
      · exact ⟨(d - 1) * q, by rw [show d - 2 = 2 * q by omega]; ring⟩
    obtain ⟨q, hq⟩ := h2
    have hM_eq : M = q + 1 := by
      change (d - 1) * (d - 2) / 2 + 1 = q + 1
      rw [hq, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hmul_eq : (d - 1) * (d - 2) + (d - 2) = d * (d - 2) := by
      have : (d - 1) + 1 = d := by omega
      calc (d - 1) * (d - 2) + (d - 2) = ((d - 1) + 1) * (d - 2) := by ring
        _ = d * (d - 2) := by rw [this]
    omega
  rw [hcard_S, hcard_T] at hbez
  change ((∑ i : Fin M, (S_fam i).card) + (d - 3)) + (∑ i : Fin M, (T_fam i).card) ≤
    d * G.totalDegree at hbez
  omega

end LogarithmicRigidity
