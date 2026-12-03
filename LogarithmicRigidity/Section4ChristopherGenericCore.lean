/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveCore
import LogarithmicRigidity.Section3CarnicerFull

/-!
# Section 4: Generic Perturbation of Harnack Curves for Christopher's Theorem (Core)

Proves that any real polynomial `f₀ ∈ ℝ[x, y]` of degree `≤ m` (`m ≥ 2`) carrying `N` pairwise
disjoint `SmoothOval`s can be arbitrarily slightly perturbed to a generic polynomial `f` of exact
degree `m` carrying `N` pairwise disjoint `SmoothOval`s such that:
1. Its homogenization `F = homogenizeC m f ∈ ℂ[X, Y, Z]` satisfies `F(1, 0, 0) ≠ 0`,
   `F(0, 1, 0) ≠ 0`, and `F(u, 1, 0)` has only simple complex roots;
2. The affine critical set `Crit(f) = {f_x = 0, f_y = 0} ⊂ ℂ²` is finite, Morse
   (`f_xx f_yy - f_xy² ≠ 0` on `Crit(f)`), and disjoint from `{f = 0}` (so `{f = 0}` is smooth
   in `ℂ²`);
3. Both `{f = 0, f_y = 0}` and `{f_y = 0, f_yy = 0}` are finite subsets of `ℂ²`.
4. Every `SmoothOval f` can be reparameterized into a Hamiltonian periodic orbit
   `γ_H' = (-f_y, f_x)` with the same image and nonzero signed area.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. Elementary Cardinality and Coprimality Helpers -/

lemma exists_Ioo_notMem_finset {δ : ℝ} (hδ : 0 < δ) (S : Finset ℝ) :
    ∃ ε ∈ Set.Ioo (-δ) δ, ε ∉ S :=
  (Set.Ioo_infinite (by linarith : -δ < δ)).exists_notMem_finset S

lemma exists_Ioo_pos_notMem_countable {δ : ℝ} (hδ : 0 < δ) {S : Set ℝ} (hS : S.Countable) :
    ∃ α ∈ Set.Ioo (0 : ℝ) δ, α ∉ S := by
  by_contra hall
  push Not at hall
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ S := fun x hx ↦ hall x hx
  have hcnt : (Set.Ioo (0 : ℝ) δ).Countable := hS.mono hsub
  have hle : Cardinal.mk (Set.Ioo (0 : ℝ) δ) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hcnt
  rw [Cardinal.mk_Ioo_real hδ] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- Lifting `ℝ[x, y]` to `ℂ[x, y]` via `algebraMap ℝ ℂ`. -/
noncomputable def liftRtoC2 (f : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) f

lemma liftRtoC2_add (f g : MvPolynomial (Fin 2) ℝ) :
    liftRtoC2 (f + g) = liftRtoC2 f + liftRtoC2 g := map_add _ f g

lemma liftRtoC2_mul (f g : MvPolynomial (Fin 2) ℝ) :
    liftRtoC2 (f * g) = liftRtoC2 f * liftRtoC2 g := map_mul _ f g

lemma liftRtoC2_C (r : ℝ) :
    liftRtoC2 (MvPolynomial.C r) = MvPolynomial.C (r : ℂ) := by
  simp [liftRtoC2]

lemma liftRtoC2_X (i : Fin 2) :
    liftRtoC2 (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [liftRtoC2]

lemma liftRtoC2_pderiv (i : Fin 2) (f : MvPolynomial (Fin 2) ℝ) :
    pderiv i (liftRtoC2 f) = liftRtoC2 (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [liftRtoC2]
  | add p q hp hq => simp [liftRtoC2, map_add, hp, hq]
  | mul_X p j hp =>
    simp only [liftRtoC2, map_mul, map_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hp]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]

lemma dehomogC_homogenizeC_eq_liftRtoC2 (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) :
    dehomogC (homogenizeC d f) = liftRtoC2 f :=
  dehomogC_homogenizeC d f

/-- Hessian determinant `f_xx f_yy - f_xy^2` of a complex bivariate polynomial. -/
noncomputable def hessianC (f : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  pderiv 0 (pderiv 0 f) * pderiv 1 (pderiv 1 f) - (pderiv 0 (pderiv 1 f)) ^ 2

lemma hessianC_add_linear (f : MvPolynomial (Fin 2) ℂ) (a b c : ℂ) :
    hessianC (f + MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c) = hessianC f := by
  have hp0 : pderiv 0 (f + MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c) = pderiv 0 f + MvPolynomial.C a := by
    simp [map_add, Derivation.leibniz, pderiv_X]
  have hp1 : pderiv 1 (f + MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c) = pderiv 1 f + MvPolynomial.C b := by
    simp [map_add, Derivation.leibniz, pderiv_X]
  unfold hessianC
  rw [hp0, hp1]
  simp [map_add]

/-- Swapping `X 0` and `X 1` in `ℂ[x, y]`. -/
noncomputable def swapXYC : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0]

lemma swapXYC_invol (f : MvPolynomial (Fin 2) ℂ) : swapXYC (swapXYC f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [swapXYC]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    fin_cases i <;> simp [swapXYC]

lemma eval_swapXYC (x y : ℂ) (f : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![x, y] (swapXYC f) = MvPolynomial.eval ![y, x] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [swapXYC]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    fin_cases i <;> simp [swapXYC]

/-- Two coprime nonzero polynomials in `ℂ[x, y]` have finitely many common zeros in `ℂ²`. -/
lemma common_zeros_finite_of_coprime {f g : MvPolynomial (Fin 2) ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hcop : ∀ h : MvPolynomial (Fin 2) ℂ, h ∣ f → h ∣ g → IsUnit h) :
    {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] f = 0 ∧
      MvPolynomial.eval ![p.1, p.2] g = 0}.Finite := by
  classical
  obtain ⟨u, v, Rx, hRx_ne, hRx_eq⟩ := exists_univariate_X0_comb_of_coprime hf hg hcop
  have hsf : swapXYC f ≠ 0 := fun h0 ↦ hf (by rw [← swapXYC_invol f, h0, map_zero])
  have hsg : swapXYC g ≠ 0 := fun h0 ↦ hg (by rw [← swapXYC_invol g, h0, map_zero])
  have hscop : ∀ h : MvPolynomial (Fin 2) ℂ, h ∣ swapXYC f → h ∣ swapXYC g → IsUnit h := by
    intro h ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    have hd1 : swapXYC h ∣ f := ⟨swapXYC q₁, by
      have := congr_arg swapXYC hq₁; rwa [swapXYC_invol, map_mul] at this⟩
    have hd2 : swapXYC h ∣ g := ⟨swapXYC q₂, by
      have := congr_arg swapXYC hq₂; rwa [swapXYC_invol, map_mul] at this⟩
    have hu := hcop (swapXYC h) hd1 hd2
    rw [← swapXYC_invol h]
    exact hu.map swapXYC.toRingHom
  obtain ⟨u', v', Ry, hRy_ne, hRy_eq⟩ := exists_univariate_X0_comb_of_coprime hsf hsg hscop
  refine ((Rx.roots.toFinset ×ˢ Ry.roots.toFinset : Finset (ℂ × ℂ)).finite_toSet).subset ?_
  rintro ⟨x, y⟩ ⟨hfx, hgx⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots hRx_ne, Polynomial.mem_roots hRy_ne, Polynomial.IsRoot.def]
  constructor
  · have he := congr_arg (MvPolynomial.eval ![x, y]) hRx_eq
    simp only [map_add, map_mul, hfx, hgx, mul_zero, add_zero] at he
    have haeval : MvPolynomial.eval ![x, y] (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) Rx) =
        Rx.eval x := by
      induction Rx using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    rw [haeval] at he
    exact he.symm
  · have he := congr_arg (MvPolynomial.eval ![y, x]) hRy_eq
    simp only [map_add, map_mul, eval_swapXYC, hfx, hgx, mul_zero, add_zero] at he
    have haeval : MvPolynomial.eval ![y, x] (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) Ry) =
        Ry.eval y := by
      induction Ry using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    rw [haeval] at he
    exact he.symm

/-- For any `g, H ∈ ℂ[x, y]` with `H ≠ 0`, only finitely many real shifts `a ∈ ℝ` fail to make
`g + C a` coprime to `H`. -/
lemma finite_bad_shifts_coprime (g H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
    ∃ S : Finset ℝ, ∀ a : ℝ, a ∉ S →
      ∀ h : MvPolynomial (Fin 2) ℂ, h ∣ (g + MvPolynomial.C (a : ℂ)) → h ∣ H → IsUnit h := by
  classical
  let fs : Finset (MvPolynomial (Fin 2) ℂ) :=
    (UniqueFactorizationMonoid.normalizedFactors H).toFinset
  let pickBad : MvPolynomial (Fin 2) ℂ → Finset ℝ := fun q ↦
    if h : ∃ a : ℝ, q ∣ g + MvPolynomial.C (a : ℂ) then {h.choose} else ∅
  refine ⟨fs.biUnion pickBad, fun a ha h hdg hdH ↦ ?_⟩
  by_contra hnu
  have hh_ne : h ≠ 0 := fun h0 ↦ hH (by rcases hdH with ⟨k, hk⟩; simp [h0] at hk; exact hk)
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hh_ne
  have hpH : p ∣ H := dvd_trans hp_dvd hdH
  obtain ⟨q, hq_mem, hpq⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hH hp_irr hpH
  have hq_dvd : q ∣ g + MvPolynomial.C (a : ℂ) :=
    dvd_trans hpq.symm.dvd (dvd_trans hp_dvd hdg)
  have hex : ∃ b : ℝ, q ∣ g + MvPolynomial.C (b : ℂ) := ⟨a, hq_dvd⟩
  set a₀ : ℝ := hex.choose
  have ha₀_dvd : q ∣ g + MvPolynomial.C (a₀ : ℂ) := hex.choose_spec
  have hmem_S : a₀ ∈ fs.biUnion pickBad := by
    rw [Finset.mem_biUnion]
    refine ⟨q, Multiset.mem_toFinset.mpr hq_mem, ?_⟩
    simp [pickBad, hex, a₀]
  have hne : a ≠ a₀ := fun heq ↦ ha (heq ▸ hmem_S)
  have hdiff : q ∣ MvPolynomial.C ((a - a₀ : ℝ) : ℂ) := by
    have hsub := dvd_sub hq_dvd ha₀_dvd
    convert hsub using 1
    simp [map_sub]
  have hunit : IsUnit (MvPolynomial.C ((a - a₀ : ℝ) : ℂ) : MvPolynomial (Fin 2) ℂ) :=
    (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))).map MvPolynomial.C
  have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem
  exact hq_irr.not_isUnit (isUnit_of_dvd_unit hdiff hunit)

/-! ## 2. Top Homogeneous Part at Infinity and Perturbation A -/

/-- Univariate slice `u ↦ F(u, 1, 0)` of a homogeneous polynomial `F ∈ ℂ[X, Y, Z]`. -/
noncomputable def topPoly1 (F : MvPolynomial (Fin 3) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ), 0] F

lemma eval_topPoly1 (F : MvPolynomial (Fin 3) ℂ) (u : ℂ) :
    (topPoly1 F).eval u = MvPolynomial.eval ![u, 1, 0] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [topPoly1]
  | add p q hp hq => simp [topPoly1, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [topPoly1, map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    fin_cases i <;> simp

lemma eval_derivative_topPoly1 (F : MvPolynomial (Fin 3) ℂ) (u : ℂ) :
    (topPoly1 F).derivative.eval u = MvPolynomial.eval ![u, 1, 0] (pderiv 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [topPoly1]
  | add p q hp hq =>
    simp [topPoly1, map_add, Polynomial.derivative_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    have hmul : topPoly1 (p * MvPolynomial.X i) = topPoly1 p * topPoly1 (MvPolynomial.X i) :=
      map_mul _ p (MvPolynomial.X i)
    rw [hmul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, eval_topPoly1, eval_topPoly1]
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, map_add, map_mul]
    fin_cases i <;> simp [topPoly1] <;> ring

lemma topPoly1_natDegree_le {m : ℕ} {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous m) :
    (topPoly1 F).natDegree ≤ m := by
  rw [F.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he ↦ ?_
  have hdeg := hF (MvPolynomial.mem_support_iff.mp he)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hdeg
  simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
  simp only [topPoly1, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_pow, mul_one]
  by_cases he2 : e 2 = 0
  · rw [he2, pow_zero, mul_one]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; omega)
  · rw [zero_pow he2, mul_zero, mul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le m

lemma topPoly1_coeff_top {m : ℕ} {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous m) :
    (topPoly1 F).coeff m = MvPolynomial.eval ![1, 0, 0] F := by
  rw [F.as_sum, map_sum, Polynomial.finset_sum_coeff, map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg := hF (MvPolynomial.mem_support_iff.mp he)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hdeg
  simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
  simp only [topPoly1, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
  by_cases he0 : e 0 = m
  · have he1 : e 1 = 0 := by omega
    have he2 : e 2 = 0 := by omega
    rw [he0, he1, he2]; simp
  · by_cases he2 : e 2 = 0
    · have he1 : e 1 ≠ 0 := by omega
      rw [he2, pow_zero, mul_one, zero_pow he1, mul_zero, mul_zero]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm he0), mul_zero]
    · rw [zero_pow he2, mul_zero, mul_zero, Polynomial.coeff_zero, mul_zero]

lemma homogenizeC_add {d : ℕ} (f g : MvPolynomial (Fin 2) ℝ) :
    homogenizeC d (f + g) = homogenizeC d f + homogenizeC d g := by
  ext e
  simp only [homogenizeC, MvPolynomial.coeff_sum, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
  have hfg_sub : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  rw [Finset.sum_subset hfg_sub (fun x _ hx ↦ by
    simp [MvPolynomial.notMem_support_iff.mp hx])]
  rw [Finset.sum_subset Finset.subset_union_left (fun x _ hx ↦ by
    simp [MvPolynomial.notMem_support_iff.mp hx])]
  rw [Finset.sum_subset Finset.subset_union_right (fun x _ hx ↦ by
    simp [MvPolynomial.notMem_support_iff.mp hx])]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp [MvPolynomial.coeff_add]

lemma homogenizeC_C_mul {d : ℕ} (c : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    homogenizeC d (MvPolynomial.C c * f) = MvPolynomial.C (c : ℂ) * homogenizeC d f := by
  by_cases hc : c = 0
  · subst hc; simp [homogenizeC]
  · ext e
    simp only [homogenizeC, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Finset.mul_sum]
    have hsub : (MvPolynomial.C c * f).support ⊆ f.support := by
      intro x hx
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hx
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hx)
    rw [Finset.sum_subset hsub (fun x _ hx ↦ by
      simp [MvPolynomial.notMem_support_iff.mp hx])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [MvPolynomial.coeff_C_mul]

lemma homogenizeC_X_pow (m : ℕ) (i : Fin 2) :
    homogenizeC m (MvPolynomial.X i ^ m : MvPolynomial (Fin 2) ℝ) =
      (MvPolynomial.X ⟨i.1, by omega⟩ : MvPolynomial (Fin 3) ℂ) ^ m := by
  have hsupp : (MvPolynomial.X i ^ m : MvPolynomial (Fin 2) ℝ).support = {Finsupp.single i m} := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial, if_neg one_ne_zero]
  unfold homogenizeC
  rw [hsupp, Finset.sum_singleton, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    if_pos rfl, MvPolynomial.X_pow_eq_monomial]
  congr 1
  · fin_cases i
    · ext j; fin_cases j <;> simp
    · ext j; fin_cases j <;> simp
  · simp

/-- Adding a polynomial of total degree `< m` does not change `eval ![u, v, 0] (homogenizeC m f)`. -/
lemma homogenizeC_eval_Z0_of_lt {m : ℕ} {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree < m)
    (u v : ℂ) : MvPolynomial.eval ![u, v, 0] (homogenizeC m g) = 0 := by
  unfold homogenizeC
  rw [map_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hlt : e 0 + e 1 < m := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    omega
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, zero_pow (by omega : m - (e 0 + e 1) ≠ 0), mul_zero]

lemma homogenizeC_pderiv0_eval_Z0_of_lt {m : ℕ} {g : MvPolynomial (Fin 2) ℝ}
    (hg : g.totalDegree < m) (u v : ℂ) :
    MvPolynomial.eval ![u, v, 0] (pderiv 0 (homogenizeC m g)) = 0 := by
  unfold homogenizeC
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hlt : e 0 + e 1 < m := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    omega
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    add_zero, zero_add, Nat.sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    zero_pow (by omega : m - (e 0 + e 1) ≠ 0), mul_zero]

/-- Perturbation A: `f₁ = f₀ + C ε₁ * (X 0 ^ m + X 1 ^ m)` makes `F₁(1,0,0) ≠ 0`,
`F₁(0,1,0) ≠ 0`, and `F₁(u,1,0)` have only simple complex roots while preserving `N` disjoint
`SmoothOval`s. -/
theorem perturb_top_simple {m N : ℕ} (hm : 2 ≤ m)
    (f₀ : MvPolynomial (Fin 2) ℝ) (hf₀_deg : f₀.totalDegree ≤ m)
    (O₀ : Fin N → SmoothOval f₀)
    (hdisj₀ : ∀ i j : Fin N, i ≠ j → Disjoint (Set.range (O₀ i).γ) (Set.range (O₀ j).γ)) :
    ∃ (f₁ : MvPolynomial (Fin 2) ℝ) (O₁ : Fin N → SmoothOval f₁),
      f₁.totalDegree ≤ m ∧
      (∀ i j : Fin N, i ≠ j → Disjoint (Set.range (O₁ i).γ) (Set.range (O₁ j).γ)) ∧
      MvPolynomial.eval ![1, 0, 0] (homogenizeC m f₁) ≠ 0 ∧
      MvPolynomial.eval ![0, 1, 0] (homogenizeC m f₁) ≠ 0 ∧
      ∀ u₀ : ℂ, MvPolynomial.eval ![u₀, 1, 0] (homogenizeC m f₁) = 0 →
        MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (homogenizeC m f₁)) ≠ 0 := by
  classical
  let g : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m
  have hg_deg : g.totalDegree ≤ m := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X_pow]
    · rw [MvPolynomial.totalDegree_X_pow]
  obtain ⟨δ, hδ_pos, hpers⟩ :=
    smoothOvals_persist_disjoint f₀ g O₀ hdisj₀ (fun _ ↦ Set.univ) (fun _ ↦ isOpen_univ)
      (fun _ _ _ ↦ trivial)
  set F₀ : MvPolynomial (Fin 3) ℂ := homogenizeC m f₀
  have hF₀_hom : F₀.IsHomogeneous m := homogenizeC_isHomogeneous hf₀_deg
  set P₀ : Polynomial ℂ := topPoly1 F₀
  set Q : Polynomial ℂ := Polynomial.X ^ m + 1
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have := congr_arg (fun p : Polynomial ℂ ↦ p.eval 0) h0
    simp [Q, zero_pow (by omega : m ≠ 0)] at this
  have hQ_deg : Q.natDegree = m := by
    rw [show Q = Polynomial.X ^ m + Polynomial.C (1 : ℂ) by simp [Q]]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow m
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hQ_deriv : Q.derivative = Polynomial.C (m : ℂ) * Polynomial.X ^ (m - 1) := by
    simp [Q, Polynomial.derivative_pow, mul_comm]
  have hQ_simple : ∀ u : ℂ, Q.eval u = 0 → Q.derivative.eval u ≠ 0 := by
    intro u hu
    rw [hQ_deriv]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hu_ne : u ≠ 0 := by
      intro h0
      simp [Q, h0, zero_pow (by omega : m ≠ 0)] at hu
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hu_ne)
  set W : Polynomial ℂ := P₀.derivative * Q - P₀ * Q.derivative
  let S_inf : Finset ℝ :=
    {-(MvPolynomial.eval ![1, 0, 0] F₀).re, -(MvPolynomial.eval ![0, 1, 0] F₀).re}
  let S_Q : Finset ℝ :=
    Q.roots.toFinset.image (fun u ↦ (-(P₀.derivative.eval u / Q.derivative.eval u)).re)
  let S_W : Finset ℝ :=
    if hW : W = 0 then {-(P₀.eval 0).re}
    else W.roots.toFinset.image (fun u ↦ (-(P₀.eval u / Q.eval u)).re)
  obtain ⟨ε, hε_mem, hε_not⟩ := exists_Ioo_notMem_finset hδ_pos (S_inf ∪ (S_Q ∪ S_W))
  have hε_abs : |ε| < δ := abs_lt.mpr hε_mem
  have hε_not_inf : ε ∉ S_inf := fun h ↦ hε_not (Finset.mem_union_left _ h)
  have hε_not_Q : ε ∉ S_Q := fun h ↦ hε_not (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hε_not_W : ε ∉ S_W := fun h ↦ hε_not (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  obtain ⟨O₁, hO₁_disj, _⟩ := hpers ε hε_abs
  let f₁ : MvPolynomial (Fin 2) ℝ := f₀ + MvPolynomial.C ε * g
  have hf₁_deg : f₁.totalDegree ≤ m := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le hf₀_deg ?_)
    exact le_trans (MvPolynomial.totalDegree_mul _ _)
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hg_deg)
  have hF₁_eq : homogenizeC m f₁ = F₀ + MvPolynomial.C (ε : ℂ) *
      (MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m) := by
    simp only [f₁, g, homogenizeC_add, homogenizeC_C_mul, homogenizeC_X_pow]
    rfl
  refine ⟨f₁, O₁, hf₁_deg, hO₁_disj, ?_, ?_, ?_⟩
  · rw [hF₁_eq]
    intro h0
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, zero_pow (by omega : m ≠ 0),
      add_zero, mul_one] at h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact hε_not_inf (by simp [S_inf]; left; linarith)
  · rw [hF₁_eq]
    intro h0
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, zero_pow (by omega : m ≠ 0),
      zero_add, mul_one] at h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact hε_not_inf (by simp [S_inf]; right; linarith)
  · intro u₀ hu₀ hdu₀
    rw [← eval_topPoly1] at hu₀
    rw [← eval_derivative_topPoly1] at hdu₀
    have htop₁ : topPoly1 (homogenizeC m f₁) = P₀ + Polynomial.C (ε : ℂ) * Q := by
      rw [hF₁_eq]
      simp [topPoly1, P₀, Q, map_add, map_mul, map_pow]
    rw [htop₁] at hu₀ hdu₀
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add] at hu₀ hdu₀
    by_cases hQu : Q.eval u₀ = 0
    · have hQd : Q.derivative.eval u₀ ≠ 0 := hQ_simple u₀ hQu
      have hε_eq : (ε : ℂ) = -(P₀.derivative.eval u₀ / Q.derivative.eval u₀) := by
        apply eq_of_sub_eq_zero
        field_simp [hQd]
        linear_combination hdu₀
      have hre : ε = (-(P₀.derivative.eval u₀ / Q.derivative.eval u₀)).re := by
        simpa using congr_arg Complex.re hε_eq
      exact hε_not_Q (Finset.mem_image.mpr ⟨u₀,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hQu), hre.symm⟩)
    · have hε_eq : (ε : ℂ) = -(P₀.eval u₀ / Q.eval u₀) := by
        apply eq_of_sub_eq_zero
        field_simp [hQu]
        linear_combination hu₀
      have hWu : W.eval u₀ = 0 := by
        simp only [W, Polynomial.eval_sub, Polynomial.eval_mul]
        have h1 : P₀.derivative.eval u₀ * Q.eval u₀ - P₀.eval u₀ * Q.derivative.eval u₀ =
            Q.eval u₀ * (P₀.derivative.eval u₀ + (ε : ℂ) * Q.derivative.eval u₀) -
            Q.derivative.eval u₀ * (P₀.eval u₀ + (ε : ℂ) * Q.eval u₀) := by ring
        rw [h1, hu₀, hdu₀]; ring
      by_cases hW : W = 0
      · have hcop_Q : IsCoprime Q Q.derivative := by
          refine ⟨1, -(Polynomial.C ((m : ℂ)⁻¹) * Polynomial.X), ?_⟩
          rw [hQ_deriv]
          have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpow : Polynomial.X * (Polynomial.X : Polynomial ℂ) ^ (m - 1) =
              Polynomial.X ^ m := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
          calc 1 * Q + -(Polynomial.C (m : ℂ)⁻¹ * Polynomial.X) *
                (Polynomial.C (m : ℂ) * Polynomial.X ^ (m - 1))
              = (Polynomial.X ^ m + 1) -
                Polynomial.C ((m : ℂ)⁻¹ * (m : ℂ)) * (Polynomial.X * Polynomial.X ^ (m - 1)) := by
                simp only [Q, map_mul]; ring
            _ = (Polynomial.X ^ m + 1) - Polynomial.C 1 * Polynomial.X ^ m := by
                rw [inv_mul_cancel₀ hm_ne, hpow]
            _ = 1 := by simp
        have hW_eq : P₀.derivative * Q = P₀ * Q.derivative := sub_eq_zero.mp hW
        have hQ_dvd : Q ∣ P₀ :=
          hcop_Q.dvd_of_dvd_mul_right ⟨P₀.derivative, by rw [← hW_eq, mul_comm]⟩
        rcases hQ_dvd with ⟨R, hR⟩
        have hP₀_eq : P₀ = Q * Polynomial.C (P₀.eval 0) := by
          by_cases hR0 : R = 0
          · subst hR0; simp [hR]
          · have hdeg_le : P₀.natDegree ≤ m := topPoly1_natDegree_le hF₀_hom
            have hdeg_mul := Polynomial.natDegree_mul hQ_ne hR0
            rw [← hR, hQ_deg] at hdeg_mul
            have hRdeg : R.natDegree = 0 := by omega
            have hRC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
            have h0 := congr_arg (fun p : Polynomial ℂ ↦ p.eval 0) hR
            rw [hRC] at h0 hR
            simp [Q, zero_pow (by omega : m ≠ 0)] at h0
            rw [hR, h0]
        have hsum0 : (P₀.eval 0 + (ε : ℂ)) * Q.eval u₀ = 0 := by
          have := congr_arg (fun p : Polynomial ℂ ↦ p.eval u₀) hP₀_eq
          simp only [Polynomial.eval_mul, Polynomial.eval_C] at this
          linear_combination hu₀ - this
        have hεc : (ε : ℂ) = -P₀.eval 0 := by
          have h1 := (mul_eq_zero.mp hsum0).resolve_right hQu
          linear_combination h1
        have hre : ε = -(P₀.eval 0).re := by simpa using congr_arg Complex.re hεc
        exact hε_not_W (by simp [S_W, hW, hre])
      · have hre : ε = (-(P₀.eval u₀ / Q.eval u₀)).re := by
          simpa using congr_arg Complex.re hε_eq
        have hmem_W : u₀ ∈ W.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW).mpr hWu)
        exact hε_not_W (by simp [S_W, hW]; exact ⟨u₀, hmem_W, hre.symm⟩)

/-! ## 3. Nonvanishing of the Hessian via Euler's Identity -/

/-- Euler's identity for a homogeneous polynomial `F ∈ ℂ[X, Y, Z]` of degree `d`. -/
lemma euler_homog3 {d : ℕ} {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d) :
    MvPolynomial.X 0 * pderiv 0 F + MvPolynomial.X 1 * pderiv 1 F +
      MvPolynomial.X 2 * pderiv 2 F = MvPolynomial.C (d : ℂ) * F := by
  rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg := hF (MvPolynomial.mem_support_iff.mp he)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hdeg
  simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
  have hterm : ∀ i : Fin 3,
      MvPolynomial.X i * pderiv i (MvPolynomial.monomial e (F.coeff e)) =
        MvPolynomial.monomial e ((e i : ℂ) * F.coeff e) := fun i ↦ by
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.X_mul_monomial]
    by_cases hi : e i = 0
    · simp [hi]
    · congr 1
      · ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      · ring
  rw [hterm 0, hterm 1, hterm 2, ← map_add, ← map_add, MvPolynomial.C_mul_monomial]
  congr 1
  have hcast : ((e 0 : ℂ) + (e 1 : ℂ) + (e 2 : ℂ)) = (d : ℂ) := by exact_mod_cast hdeg
  linear_combination F.coeff e * hcast

lemma pderiv_isHomogeneous3 {d : ℕ} {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (i : Fin 3) : (pderiv i F).IsHomogeneous (d - 1) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have hne : F.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
  have hdeg := hF hne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hdeg ⊢
  simp only [smul_eq_mul, Pi.one_apply, mul_one, Finsupp.add_apply] at hdeg ⊢
  fin_cases i <;> simp at hdeg <;> omega

lemma raySlice_natDegree_le {d : ℕ} {g : MvPolynomial (Fin 2) ℂ} (hg : g.totalDegree ≤ d)
    (u₀ : ℂ) :
    (MvPolynomial.aeval ![Polynomial.C u₀ * Polynomial.X, Polynomial.X] g).natDegree ≤ d := by
  rw [g.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    omega
  simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow]
  have heq : Polynomial.C (g.coeff e) * (Polynomial.C u₀ ^ e 0 * Polynomial.X ^ e 0 *
      Polynomial.X ^ e 1) =
      Polynomial.C (g.coeff e * u₀ ^ e 0) * Polynomial.X ^ (e 0 + e 1) := by
    rw [← map_pow, ← map_mul, pow_add]; ring
  rw [heq]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _)
    (by rw [Polynomial.natDegree_X_pow]; omega)

lemma raySlice_coeff_top {d : ℕ} {g : MvPolynomial (Fin 2) ℝ} (hg : g.totalDegree ≤ d) (u₀ : ℂ) :
    (MvPolynomial.aeval ![Polynomial.C u₀ * Polynomial.X, Polynomial.X] (liftRtoC2 g)).coeff d =
      MvPolynomial.eval ![u₀, 1, 0] (homogenizeC d g) := by
  unfold homogenizeC liftRtoC2
  rw [g.as_sum, map_sum, map_sum, Polynomial.finset_sum_coeff, map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    omega
  simp only [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two, Fin.prod_univ_three, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one, mul_pow]
  have heq : Polynomial.C ((g.coeff e : ℝ) : ℂ) * (Polynomial.C u₀ ^ e 0 * Polynomial.X ^ e 0 *
      Polynomial.X ^ e 1) =
      Polynomial.C (((g.coeff e : ℝ) : ℂ) * u₀ ^ e 0) * Polynomial.X ^ (e 0 + e 1) := by
    rw [← map_pow, ← map_mul, pow_add]; ring
  rw [heq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases htop : e 0 + e 1 = d
  · rw [if_pos htop, htop, Nat.sub_self, pow_zero, mul_one, mul_one]
    simp [Complex.algebraMap_ofReal]
  · rw [if_neg htop, mul_zero, zero_pow (by omega : d - (e 0 + e 1) ≠ 0), mul_zero]

lemma pderiv_homogenizeC {d : ℕ} (i : Fin 2) {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ d) :
    pderiv ⟨i.1, by omega⟩ (homogenizeC d f) = homogenizeC (d - 1) (pderiv i f) := by
  have h1 : (pderiv ⟨i.1, by omega⟩ (homogenizeC d f)).IsHomogeneous (d - 1) :=
    pderiv_isHomogeneous3 (homogenizeC_isHomogeneous hf) _
  have hpd_le : (pderiv i f).totalDegree ≤ d - 1 := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
    have hne : f.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Fin.sum_univ_two, Fin.sum_univ_two] at hle ⊢
    fin_cases i <;> simp at hle <;> omega
  have h2 : (homogenizeC (d - 1) (pderiv i f)).IsHomogeneous (d - 1) :=
    homogenizeC_isHomogeneous hpd_le
  refine eq_of_isHomogeneous_dehomogC_eq h1 h2 ?_
  rw [dehomogC_homogenizeC]
  have hde_pderiv : ∀ P : MvPolynomial (Fin 3) ℂ,
      dehomogC (pderiv ⟨i.1, by omega⟩ P) = pderiv i (dehomogC P) := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C c => simp [dehomogC]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, map_add, map_mul, hp]
      fin_cases i <;> fin_cases j <;> simp [dehomogC]
  rw [hde_pderiv, dehomogC_homogenizeC, ← liftRtoC2_pderiv]
  rfl

/-- If `f` has degree `≤ m` (`m ≥ 2`), `F(1,0,0) ≠ 0`, and `F(u,1,0)` has only simple roots, then
the Hessian `hessianC (liftRtoC2 f)` is nonzero. -/
lemma hessianC_ne_zero_of_top_simple {m : ℕ} (hm : 2 ≤ m)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ m)
    (hF100 : MvPolynomial.eval ![1, 0, 0] (homogenizeC m f) ≠ 0)
    (hsimple : ∀ u₀ : ℂ, MvPolynomial.eval ![u₀, 1, 0] (homogenizeC m f) = 0 →
      MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (homogenizeC m f)) ≠ 0) :
    hessianC (liftRtoC2 f) ≠ 0 := by
  set F : MvPolynomial (Fin 3) ℂ := homogenizeC m f
  have hF_hom : F.IsHomogeneous m := homogenizeC_isHomogeneous hf
  set P : Polynomial ℂ := topPoly1 F
  have hP_coeff : P.coeff m ≠ 0 := by rwa [topPoly1_coeff_top hF_hom]
  have hP_deg : P.natDegree = m :=
    le_antisymm (topPoly1_natDegree_le hF_hom) (Polynomial.le_natDegree_of_ne_zero hP_coeff)
  have hP_deg_pos : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ hP_coeff (by rw [h0, Polynomial.coeff_zero]))]
    exact_mod_cast (by omega : 0 < P.natDegree)
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root P (ne_of_gt hP_deg_pos)
  rw [Polynomial.IsRoot.def, eval_topPoly1] at hu₀
  have hFx_ne : MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 F) ≠ 0 := hsimple u₀ hu₀
  -- Euler identities at `(u₀, 1, 0)`:
  have hE0 := congr_arg (MvPolynomial.eval ![u₀, 1, 0]) (euler_homog3 hF_hom)
  simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_mul, zero_mul, add_zero, hu₀, mul_zero] at hE0
  have hEx := congr_arg (MvPolynomial.eval ![u₀, 1, 0])
    (euler_homog3 (pderiv_isHomogeneous3 hF_hom 0))
  simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_mul, zero_mul, add_zero] at hEx
  have hEy := congr_arg (MvPolynomial.eval ![u₀, 1, 0])
    (euler_homog3 (pderiv_isHomogeneous3 hF_hom 1))
  simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_mul, zero_mul, add_zero] at hEy
  have hcomm : pderiv 0 (pderiv 1 F) = pderiv 1 (pderiv 0 F) := pderiv_comm F 0 1
  have hhess_val :
      MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 0 F)) *
        MvPolynomial.eval ![u₀, 1, 0] (pderiv 1 (pderiv 1 F)) -
        (MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 1 F))) ^ 2 =
      -(((m - 1 : ℕ) : ℂ) ^ 2 * (MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 F)) ^ 2) := by
    rw [hcomm] at hEy ⊢
    linear_combination
      MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 0 F)) * hEy -
      (MvPolynomial.eval ![u₀, 1, 0] (pderiv 1 (pderiv 0 F)) +
        ((m - 1 : ℕ) : ℂ) * MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 F)) * hEx -
      ((m - 1 : ℕ) : ℂ) * MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 0 F)) * hE0
  have hhess_ne : MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 0 F)) *
        MvPolynomial.eval ![u₀, 1, 0] (pderiv 1 (pderiv 1 F)) -
        (MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 1 F))) ^ 2 ≠ 0 := by
    rw [hhess_val]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
      (pow_ne_zero 2 hFx_ne))
  -- Show `(raySlice (hessianC (liftRtoC2 f))).coeff (2 * (m - 2)) = hhess_val ≠ 0`.
  intro hH0
  have hslice0 := congr_arg (fun q ↦ (MvPolynomial.aeval ![Polynomial.C u₀ * Polynomial.X,
    Polynomial.X] q).coeff ((m - 2) + (m - 2))) hH0
  rw [map_zero, Polynomial.coeff_zero] at hslice0
  have hdeg_pd : ∀ i : Fin 2, (pderiv i f).totalDegree ≤ m - 1 := fun i ↦ by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
    have hne : f.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Fin.sum_univ_two, Fin.sum_univ_two] at hle ⊢
    fin_cases i <;> simp at hle <;> omega
  have hdeg_pd2 : ∀ i j : Fin 2, (pderiv i (pderiv j f)).totalDegree ≤ m - 2 := fun i j ↦ by
    have h1 := hdeg_pd j
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
    have hne : (pderiv j f).coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Fin.sum_univ_two, Fin.sum_univ_two] at hle ⊢
    fin_cases i <;> simp at hle <;> omega
  have hdeg_lift : ∀ g : MvPolynomial (Fin 2) ℝ, (liftRtoC2 g).totalDegree ≤ g.totalDegree :=
    fun g ↦ MvPolynomial.totalDegree_map _ g
  set a := MvPolynomial.aeval ![Polynomial.C u₀ * Polynomial.X, Polynomial.X]
    (liftRtoC2 (pderiv 0 (pderiv 0 f)))
  set b := MvPolynomial.aeval ![Polynomial.C u₀ * Polynomial.X, Polynomial.X]
    (liftRtoC2 (pderiv 1 (pderiv 1 f)))
  set c := MvPolynomial.aeval ![Polynomial.C u₀ * Polynomial.X, Polynomial.X]
    (liftRtoC2 (pderiv 0 (pderiv 1 f)))
  have ha_le : a.natDegree ≤ m - 2 := raySlice_natDegree_le ((hdeg_lift _).trans (hdeg_pd2 0 0)) u₀
  have hb_le : b.natDegree ≤ m - 2 := raySlice_natDegree_le ((hdeg_lift _).trans (hdeg_pd2 1 1)) u₀
  have hc_le : c.natDegree ≤ m - 2 := raySlice_natDegree_le ((hdeg_lift _).trans (hdeg_pd2 0 1)) u₀
  have hmul_coeff : ∀ (p q : Polynomial ℂ), p.natDegree ≤ m - 2 → q.natDegree ≤ m - 2 →
      (p * q).coeff ((m - 2) + (m - 2)) = p.coeff (m - 2) * q.coeff (m - 2) := fun p q hp hq ↦ by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single ((m - 2), (m - 2))]
    · intro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : m - 2 < i
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
      · have hj : m - 2 < j := by
          by_contra hjle
          apply hne; ext <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hj), mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr rfl) hnot
  have hrew : MvPolynomial.aeval ![Polynomial.C u₀ * Polynomial.X, Polynomial.X]
      (hessianC (liftRtoC2 f)) = a * b - c * c := by
    simp only [hessianC, liftRtoC2_pderiv, map_sub, map_mul, sq, a, b, c]
  rw [hrew, Polynomial.coeff_sub, hmul_coeff a b ha_le hb_le, hmul_coeff c c hc_le hc_le] at hslice0
  have ha_top : a.coeff (m - 2) = MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 0 F)) := by
    rw [raySlice_coeff_top (hdeg_pd2 0 0) u₀, ← pderiv_homogenizeC 0 (hdeg_pd 0),
      ← pderiv_homogenizeC 0 hf]
  have hb_top : b.coeff (m - 2) = MvPolynomial.eval ![u₀, 1, 0] (pderiv 1 (pderiv 1 F)) := by
    rw [raySlice_coeff_top (hdeg_pd2 1 1) u₀, ← pderiv_homogenizeC 1 (hdeg_pd 1),
      ← pderiv_homogenizeC 1 hf]
  have hc_top : c.coeff (m - 2) = MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (pderiv 1 F)) := by
    rw [raySlice_coeff_top (hdeg_pd2 0 1) u₀, ← pderiv_homogenizeC 0 (hdeg_pd 1),
      ← pderiv_homogenizeC 1 hf]
  rw [ha_top, hb_top, hc_top, ← sq] at hslice0
  exact hhess_ne hslice0

/-! ## 4. Full Generic Perturbation (Perturbations A + B + C + D) -/

/-- If `f` has degree `≤ m`, `F(0, 1, 0) ≠ 0`, and `{f = 0}` is smooth in `ℂ²`, then `f_C` and
`pderiv 1 f_C` are coprime, so `{f_C = 0, f_y = 0}` is finite. -/
lemma f_and_fy_finite_of_smooth_aff {m : ℕ} (hm : 2 ≤ m)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ m)
    (hF010 : MvPolynomial.eval ![0, 1, 0] (homogenizeC m f) ≠ 0)
    (hsmooth : ∀ x₀ y₀ : ℂ, MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) = 0 →
      MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) ≠ 0) :
    {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] (liftRtoC2 f) = 0 ∧
      MvPolynomial.eval ![p.1, p.2] (pderiv 1 (liftRtoC2 f)) = 0}.Finite := by
  set fC : MvPolynomial (Fin 2) ℂ := liftRtoC2 f
  have hfC_coeff : fC.coeff (Finsupp.single 1 m) ≠ 0 := by
    have h1 : (homogenizeC m f).coeff (Finsupp.single 1 m) =
        MvPolynomial.eval ![0, 1, 0] (homogenizeC m f) := by
      have hF_hom : (homogenizeC m f).IsHomogeneous m := homogenizeC_isHomogeneous hf
      rw [(homogenizeC m f).as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hdeg := hF_hom (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hdeg
      simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
      rw [MvPolynomial.coeff_monomial, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, one_pow]
      by_cases he1 : e = Finsupp.single 1 m
      · rw [if_pos he1, he1]; simp
      · rw [if_neg he1]
        have h02 : e 0 ≠ 0 ∨ e 2 ≠ 0 := by
          by_contra h0; push Not at h0
          apply he1; ext i; fin_cases i <;> simp [h0.1, h0.2] <;> omega
        rcases h02 with h0 | h2
        · rw [zero_pow h0]; ring
        · rw [zero_pow h2]; ring
    have h2 : fC.coeff (Finsupp.single 1 m) = (homogenizeC m f).coeff (Finsupp.single 1 m) := by
      rw [← dehomogC_homogenizeC_eq_liftRtoC2 m f]
      have hF_hom : (homogenizeC m f).IsHomogeneous m := homogenizeC_isHomogeneous hf
      unfold homogenizeC dehomogC
      simp only [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hle : e 0 + e 1 ≤ m := by
        have h1 := MvPolynomial.le_totalDegree he
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
        omega
      simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      by_cases he1 : e = Finsupp.single 1 m
      · subst he1
        rw [if_pos (by ext i; fin_cases i <;> simp), if_pos (by ext i; fin_cases i <;> simp)]
      · rw [if_neg (fun h ↦ he1 (by
            have h0 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h
            have h1 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) h
            simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1])),
          if_neg (fun h ↦ he1 (by
            have h0 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) h
            have h1 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 1) h
            simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1]))]
    rw [h2, h1]; exact hF010
  have hfC_ne : fC ≠ 0 := fun h0 ↦ hfC_coeff (by rw [h0, MvPolynomial.coeff_zero]; rfl)
  have hfy_ne : pderiv 1 fC ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single 1 (m - 1))) h0
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
    have hadd : Finsupp.single (1 : Fin 2) (m - 1) + Finsupp.single 1 1 = Finsupp.single 1 m := by
      ext i; fin_cases i <;> simp <;> omega
    rw [hadd] at hc
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same,
      Nat.sub_add_cancel (by omega : 1 ≤ m)] at hc
    exact mul_ne_zero hfC_coeff (Nat.cast_ne_zero.mpr (by omega)) hc
  refine common_zeros_finite_of_coprime hfC_ne hfy_ne fun h hdf hdfy ↦ ?_
  by_contra hnu
  have hh_ne : h ≠ 0 := fun h0 ↦ hfC_ne (by rcases hdf with ⟨k, hk⟩; simp [h0] at hk; exact hk)
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hh_ne
  have hq_f : q ∣ fC := dvd_trans hq_dvd hdf
  have hq_fy : q ∣ pderiv 1 fC := dvd_trans hq_dvd hdfy
  rcases hq_f with ⟨r, hr⟩
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_dr : q ∣ pderiv 1 q * r := by
    have h1 : pderiv 1 fC = pderiv 1 q * r + q * pderiv 1 r := by
      rw [hr, Derivation.leibniz]; simp [smul_eq_mul]; ring
    have h2 : pderiv 1 q * r = pderiv 1 fC - q * pderiv 1 r := by linear_combination -h1
    rw [h2]
    exact dvd_sub hq_fy (dvd_mul_right q _)
  -- Either `q ∣ r` (so `q^2 ∣ fC`, contradicting smoothness) or `q ∣ pderiv 1 q` (so `pderiv 1 q = 0`,
  -- meaning `q = q(x)` divides `fC`, contradicting `fC(0, y)` having degree `m` with constant coeff!).
  rcases hq_prime.dvd_or_dvd hq_dr with hq_dq | hq_r
  · -- `q ∣ pderiv 1 q` implies `pderiv 1 q = 0`:
    have hq_y0 : pderiv 1 q = 0 := by
      by_contra hne
      rcases hq_dq with ⟨s, hs⟩
      have hs_ne : s ≠ 0 := fun h0 ↦ hne (by rw [hs, h0, mul_zero])
      have hdeg_le : (pderiv 1 q).totalDegree < q.totalDegree := by
        have hq_pos : 0 < q.totalDegree := by
          by_contra h0; push Not at h0
          have hq0 : q.totalDegree = 0 := Nat.le_zero.mp h0
          have hqC : q = MvPolynomial.C (q.coeff 0) :=
            MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0
          exact hq_irr.not_isUnit (mvPoly_isUnit_iff_eq_C.mpr ⟨q.coeff 0,
            fun hc ↦ hq_irr.ne_zero (by rw [hqC, hc, map_zero]), hqC⟩)
        have hpd : (pderiv 1 q).totalDegree ≤ q.totalDegree - 1 := by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun e he ↦ ?_
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
          have hne' : q.coeff (e + Finsupp.single 1 1) ≠ 0 := fun h0 ↦ he (by rw [h0, zero_mul])
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne')
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
            Fin.sum_univ_two, Fin.sum_univ_two] at hle ⊢
          simp at hle; omega
        omega
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hq_irr.ne_zero hs_ne
      rw [← hs] at hmul
      omega
    -- Since `pderiv 1 q = 0`, `q` only involves `X 0`; evaluate at `X 0 = 0` or note `q` has a root `x₀`!
    -- Wait: write `q` as univariate in `X 0`: since `q` is not a unit, it has a root `x₀ : ℂ`,
    -- so `fC(x₀, y) = 0` for all `y`, contradicting the `y^m` coeff of `fC` being `≠ 0`!
    have hq_univar : ∀ e ∈ q.support, e 1 = 0 := fun e he ↦ by
      by_contra h1
      have hne0 : (pderiv 1 q).coeff (e - Finsupp.single 1 1) ≠ 0 := by
        rw [MvPolynomial.coeff_pderiv]
        have hadd : (e - Finsupp.single (1 : Fin 2) 1) + Finsupp.single 1 1 = e := by
          ext i; fin_cases i <;> simp <;> omega
        rw [hadd]
        have hval : ((e - Finsupp.single (1 : Fin 2) 1) 1 + 1 : ℂ) ≠ 0 := by
          have : (e - Finsupp.single (1 : Fin 2) 1) 1 + 1 = e 1 := by simp; omega
          exact_mod_cast (by omega : (e - Finsupp.single (1 : Fin 2) 1) 1 + 1 ≠ 0)
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he) hval
      rw [hq_y0, MvPolynomial.coeff_zero] at hne0
      exact hne0 rfl
    let qx : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] q
    have hqx_eval : ∀ x y : ℂ, qx.eval x = MvPolynomial.eval ![x, y] q := fun x y ↦ by
      rw [q.as_sum, map_sum, map_sum, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he1 := hq_univar e he
      simp [qx, MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, he1]
    have hqx_deg_pos : 0 < qx.degree := by
      by_contra hle; push Not at hle
      have hqC : ∃ c : ℂ, q = MvPolynomial.C c := by
        refine ⟨qx.eval 0, ?_⟩
        by_contra hne
        have hconst : ∀ x : ℂ, qx.eval x = qx.eval 0 := fun x ↦ by
          have h0 : qx.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hle
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp
        have hdiff_zero : ∀ x y : ℂ, MvPolynomial.eval ![x, y] (q - MvPolynomial.C (qx.eval 0)) = 0 :=
          fun x y ↦ by simp [← hqx_eval x y, hconst x]
        -- A polynomial vanishing everywhere on `ℂ²` is `0`:
        have hsub0 : q - MvPolynomial.C (qx.eval 0) = 0 := by
          apply MvPolynomial.funext; intro v
          have := hdiff_zero (v 0) (v 1)
          have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
          rwa [hv, map_zero] at this
        exact hne (sub_eq_zero.mp hsub0)
      rcases hqC with ⟨c, rfl⟩
      exact hq_irr.not_isUnit (mvPoly_isUnit_iff_eq_C.mpr ⟨c, fun hc ↦
        hq_irr.ne_zero (by rw [hc, map_zero]), rfl⟩)
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root qx (ne_of_gt hqx_deg_pos)
    have hfy0 : ∀ y : ℂ, MvPolynomial.eval ![x₀, y] fC = 0 := fun y ↦ by
      rw [hr, map_mul, ← hqx_eval x₀ y, Polynomial.IsRoot.def.mp hx₀, zero_mul]
    -- But `y ↦ fC(x₀, y)` has `y^m` coefficient `fC.coeff (single 1 m) ≠ 0`!
    let py : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] fC
    have hpy0 : py = 0 := by
      by_contra hne
      obtain ⟨y⟩ := Infinite.exists_notMem_finset py.roots.toFinset
      have hev : py.eval y = MvPolynomial.eval ![x₀, y] fC := by
        suffices ∀ P : MvPolynomial (Fin 2) ℂ,
            (MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] P).eval y =
              MvPolynomial.eval ![x₀, y] P from this fC
        intro P; induction P using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
      have hroot : py.eval y = 0 := by rw [hev, hfy0 y]
      exact y (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot))
    have hpy_coeff : py.coeff m = fC.coeff (Finsupp.single 1 m) := by
      have hfC_deg : fC.totalDegree ≤ m := (MvPolynomial.totalDegree_map _ f).trans hf
      rw [fC.as_sum, map_sum, Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hle : e 0 + e 1 ≤ m := by
        have h1 := MvPolynomial.le_totalDegree he
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
        omega
      simp only [py, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, MvPolynomial.coeff_monomial]
      have hterm : Polynomial.C (fC.coeff e) * (Polynomial.C x₀ ^ e 0 * Polynomial.X ^ e 1) =
          Polynomial.C (fC.coeff e * x₀ ^ e 0) * Polynomial.X ^ e 1 := by
        rw [← map_pow, ← map_mul]; ring
      rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases he1 : e = Finsupp.single 1 m
      · subst he1; simp
      · have hne1 : e 1 ≠ m := fun hm1 ↦ he1 (by
          ext i; fin_cases i <;> simp [hm1] <;> omega)
        rw [if_neg hne1, if_neg he1, mul_zero]
    rw [hpy0, Polynomial.coeff_zero] at hpy_coeff
    exact hfC_coeff hpy_coeff.symm
  · -- `q ∣ r`, so `q^2 ∣ fC`, hence any zero `(x₀, y₀)` of `q` is a singular point of `fC`!
    rcases hq_r with ⟨s, hs⟩
    have hfC_sq : fC = q * q * s := by rw [hr, hs]; ring
    -- `q` is non-constant, so `q` has a zero `(x₀, y₀) ∈ ℂ²`:
    have hq_zero : ∃ x₀ y₀ : ℂ, MvPolynomial.eval ![x₀, y₀] q = 0 := by
      have hq_pos : 0 < q.totalDegree := by
        by_contra h0; push Not at h0
        have hqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h0)
        exact hq_irr.not_isUnit (mvPoly_isUnit_iff_eq_C.mpr ⟨q.coeff 0,
          fun hc ↦ hq_irr.ne_zero (by rw [hqC, hc, map_zero]), hqC⟩)
      -- Pick a monomial `e ∈ q.support` with `e 0 + e 1 > 0`:
      have hsupp : ∃ e ∈ q.support, 0 < e 0 + e 1 := by
        by_contra hall; push Not at hall
        have hle0 : q.totalDegree ≤ 0 := by
          rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
          intro e he
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          exact hall e he
        omega
      rcases hsupp with ⟨e₀, he₀, he₀_pos⟩
      -- Either some monomial has `e 1 > 0` or all have `e 1 = 0`:
      by_cases hy : ∃ e ∈ q.support, 0 < e 1
      · rcases hy with ⟨e₁, he₁, he₁_pos⟩
        -- Choose `x₀ : ℂ` where the coefficient of `X 1 ^ (e₁ 1)` (as a polynomial in `X 0`) is nonzero!
        -- Actually even simpler: `q` as a polynomial in `X 1` over `ℂ[X 0]` has leading coeff `≠ 0`,
        -- so pick `x₀` not a root of the leading coeff!
        obtain ⟨e_max, he_max, hmax⟩ := Finset.exists_max_image q.support (fun e ↦ e 1) ⟨e₁, he₁⟩
        have hd_pos : 0 < e_max 1 := lt_of_lt_of_le he₁_pos (hmax e₁ he₁)
        let lc : Polynomial ℂ :=
          ∑ e ∈ q.support.filter (fun e ↦ e 1 = e_max 1),
            Polynomial.C (q.coeff e) * Polynomial.X ^ (e 0)
        have hlc_ne : lc ≠ 0 := by
          intro h0
          have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff (e_max 0)) h0
          rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff, Finset.sum_eq_single e_max] at hc
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at hc
            exact MvPolynomial.mem_support_iff.mp he_max hc
          · intro e he hne
            have he1' : e 1 = e_max 1 := (Finset.mem_filter.mp he).2
            have hne0 : e 0 ≠ e_max 0 := fun h0 ↦ hne (by ext i; fin_cases i <;> simp [h0, he1'])
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne0]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨he_max, rfl⟩) hnot
        obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset lc.roots.toFinset
        have hlc_x0 : lc.eval x₀ ≠ 0 := fun h0 ↦
          hx₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlc_ne).mpr h0))
        let py : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] q
        have hpy_coeff : py.coeff (e_max 1) = lc.eval x₀ := by
          rw [q.as_sum, map_sum, Polynomial.finset_sum_coeff, Polynomial.eval_finset_sum]
          rw [← Finset.sum_filter_add_sum_filter_not q.support (fun e ↦ e 1 = e_max 1)]
          have hrest : ∑ e ∈ q.support.filter (fun e ↦ ¬ e 1 = e_max 1),
              ((MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X])
                (MvPolynomial.monomial e (q.coeff e))).coeff (e_max 1) = 0 := by
            refine Finset.sum_eq_zero fun e he ↦ ?_
            have hne1 : e 1 ≠ e_max 1 := (Finset.mem_filter.mp he).2
            simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            rw [show Polynomial.C (q.coeff e) * (Polynomial.C x₀ ^ e 0 * Polynomial.X ^ e 1) =
                Polynomial.C (q.coeff e * x₀ ^ e 0) * Polynomial.X ^ e 1 by
                  rw [← map_pow, ← map_mul]; ring,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne1, mul_zero]
          rw [hrest, add_zero]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have he1' : e 1 = e_max 1 := (Finset.mem_filter.mp he).2
          simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          rw [show Polynomial.C (q.coeff e) * (Polynomial.C x₀ ^ e 0 * Polynomial.X ^ e 1) =
              Polynomial.C (q.coeff e * x₀ ^ e 0) * Polynomial.X ^ e 1 by
                rw [← map_pow, ← map_mul]; ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos he1', mul_one]
        have hpy_ne : py ≠ 0 := fun h0 ↦ hlc_x0 (by rw [← hpy_coeff, h0, Polynomial.coeff_zero])
        have hpy_deg : 0 < py.degree := by
          rw [Polynomial.degree_eq_natDegree hpy_ne]
          have hle := Polynomial.le_natDegree_of_ne_zero (by rw [hpy_coeff]; exact hlc_x0)
          exact_mod_cast (by omega : 0 < py.natDegree)
        obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root py (ne_of_gt hpy_deg)
        refine ⟨x₀, y₀, ?_⟩
        have hev : py.eval y₀ = MvPolynomial.eval ![x₀, y₀] q := by
          suffices ∀ P : MvPolynomial (Fin 2) ℂ,
              (MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] P).eval y₀ =
                MvPolynomial.eval ![x₀, y₀] P from this q
          intro P; induction P using MvPolynomial.induction_on with
          | C c => simp
          | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
          | mul_X a i ha =>
            rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
        exact hev ▸ Polynomial.IsRoot.def.mp hy₀
      · push Not at hy
        let px : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] q
        have hpx_coeff : px.coeff (e₀ 0) = q.coeff e₀ := by
          rw [q.as_sum, map_sum, Polynomial.finset_sum_coeff, Finset.sum_eq_single e₀]
          · have he₀1 : e₀ 1 = 0 := Nat.le_zero.mp (hy e₀ he₀)
            simp [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, he₀1]
          · intro e he hne
            have he1 : e 1 = 0 := Nat.le_zero.mp (hy e he)
            have he₀1 : e₀ 1 = 0 := Nat.le_zero.mp (hy e₀ he₀)
            have hne0 : e 0 ≠ e₀ 0 := fun h0 ↦ hne (by ext i; fin_cases i <;> simp [h0, he1, he₀1])
            simp [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, he1,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne0]
          · intro hnot; exact absurd he₀ hnot
        have hpx_ne : px ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp he₀
          (by rw [← hpx_coeff, h0, Polynomial.coeff_zero])
        have he₀1 : e₀ 1 = 0 := Nat.le_zero.mp (hy e₀ he₀)
        have hpx_deg : 0 < px.degree := by
          rw [Polynomial.degree_eq_natDegree hpx_ne]
          have hle := Polynomial.le_natDegree_of_ne_zero
            (by rw [hpx_coeff]; exact MvPolynomial.mem_support_iff.mp he₀)
          exact_mod_cast (by omega : 0 < px.natDegree)
        obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root px (ne_of_gt hpx_deg)
        refine ⟨x₀, 0, ?_⟩
        have hev : px.eval x₀ = MvPolynomial.eval ![x₀, 0] q := by
          suffices ∀ P : MvPolynomial (Fin 2) ℂ,
              (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] P).eval x₀ =
                MvPolynomial.eval ![x₀, 0] P from this q
          intro P; induction P using MvPolynomial.induction_on with
          | C c => simp
          | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
          | mul_X a i ha =>
            rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
        exact hev ▸ Polynomial.IsRoot.def.mp hx₀
    obtain ⟨x₀, y₀, hq0⟩ := hq_zero
    have hf0 : MvPolynomial.eval ![x₀, y₀] fC = 0 := by rw [hfC_sq]; simp [hq0]
    have hpd0 : MvPolynomial.eval ![x₀, y₀] (pderiv 0 fC) = 0 := by
      rw [hfC_sq]; simp [Derivation.leibniz, smul_eq_mul, hq0]
    have hpd1 : MvPolynomial.eval ![x₀, y₀] (pderiv 1 fC) = 0 := by
      rw [hfC_sq]; simp [Derivation.leibniz, smul_eq_mul, hq0]
    rcases hsmooth x₀ y₀ hf0 with h | h
    · exact h hpd0
    · exact h hpd1

/-- Full 4-step generic perturbation: given `f₀` of degree `≤ m` (`m ≥ 2`) with `N` pairwise disjoint
`SmoothOval`s, produces `f` of exact degree `m` with `N` pairwise disjoint `SmoothOval`s satisfying
all algebraic-geometric genericity hypotheses for Christopher's theorem. -/
theorem perturb_harnack_generic {m N : ℕ} (hm : 2 ≤ m)
    (f₀ : MvPolynomial (Fin 2) ℝ) (hf₀_deg : f₀.totalDegree ≤ m)
    (O₀ : Fin N → SmoothOval f₀)
    (hdisj₀ : ∀ i j : Fin N, i ≠ j → Disjoint (Set.range (O₀ i).γ) (Set.range (O₀ j).γ)) :
    ∃ (f : MvPolynomial (Fin 2) ℝ) (O : Fin N → SmoothOval f),
      f.totalDegree = m ∧
      (∀ i j : Fin N, i ≠ j → Disjoint (Set.range (O i).γ) (Set.range (O j).γ)) ∧
      MvPolynomial.eval ![1, 0, 0] (homogenizeC m f) ≠ 0 ∧
      MvPolynomial.eval ![0, 1, 0] (homogenizeC m f) ≠ 0 ∧
      (∀ u₀ : ℂ, MvPolynomial.eval ![u₀, 1, 0] (homogenizeC m f) = 0 →
        MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (homogenizeC m f)) ≠ 0) ∧
      {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] (pderiv 0 (liftRtoC2 f)) = 0 ∧
        MvPolynomial.eval ![p.1, p.2] (pderiv 1 (liftRtoC2 f)) = 0}.Finite ∧
      (∀ x₀ y₀ : ℂ, MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) = 0 →
        MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) = 0 →
        MvPolynomial.eval ![x₀, y₀] (hessianC (liftRtoC2 f)) ≠ 0) ∧
      (∀ x₀ y₀ : ℂ, MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) = 0 →
        MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) ≠ 0 ∨
        MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) ≠ 0) ∧
      {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] (liftRtoC2 f) = 0 ∧
        MvPolynomial.eval ![p.1, p.2] (pderiv 1 (liftRtoC2 f)) = 0}.Finite ∧
      {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] (pderiv 1 (liftRtoC2 f)) = 0 ∧
        MvPolynomial.eval ![p.1, p.2] (pderiv 1 (pderiv 1 (liftRtoC2 f))) = 0}.Finite := by
  classical
  -- Step A: `f₁ = f₀ + C ε₁ * (X 0 ^ m + X 1 ^ m)`
  obtain ⟨f₁, O₁, hf₁_deg, hdisj₁, hF₁100, hF₁010, hF₁_simple⟩ :=
    perturb_top_simple hm f₀ hf₀_deg O₀ hdisj₀
  have hH₁_ne : hessianC (liftRtoC2 f₁) ≠ 0 :=
    hessianC_ne_zero_of_top_simple hm hf₁_deg hF₁100 hF₁_simple
  -- Helper: adding a degree `≤ 1` polynomial preserves `F(1,0,0)`, `F(0,1,0)`, `hsimple`, `totalDegree ≤ m`.
  have hlin_deg : ∀ a b c : ℝ,
      (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
        MvPolynomial.C c : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun a b c ↦ by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
  -- Helper: `pderiv 0 (liftRtoC2 f₁) + C a ≠ 0` and `pderiv 1 (liftRtoC2 f₁) + C b ≠ 0`
  -- and `pderiv 1 (pderiv 1 (liftRtoC2 f₁)) ≠ 0` because `F₁(1,0,0) ≠ 0` and `F₁(0,1,0) ≠ 0`!
  have hfx_coeff_top : ∀ g : MvPolynomial (Fin 2) ℝ, g.totalDegree ≤ m →
      MvPolynomial.eval ![1, 0, 0] (homogenizeC m g) ≠ 0 →
      (pderiv 0 (liftRtoC2 g)).coeff (Finsupp.single 0 (m - 1)) ≠ 0 := fun g hg h100 ↦ by
    have hcoeff_m : (liftRtoC2 g).coeff (Finsupp.single 0 m) ≠ 0 := by
      have h1 : (homogenizeC m g).coeff (Finsupp.single 0 m) =
          MvPolynomial.eval ![1, 0, 0] (homogenizeC m g) := by
        have hG := homogenizeC_isHomogeneous hg
        rw [(homogenizeC m g).as_sum, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hdeg := hG (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hdeg
        simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
        rw [MvPolynomial.coeff_monomial, MvPolynomial.eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, one_pow]
        by_cases he0 : e = Finsupp.single 0 m
        · rw [if_pos he0, he0]; simp
        · rw [if_neg he0]
          have h12 : e 1 ≠ 0 ∨ e 2 ≠ 0 := by
            by_contra h0; push Not at h0
            apply he0; ext i; fin_cases i <;> simp [h0.1, h0.2] <;> omega
          rcases h12 with h1 | h2
          · rw [zero_pow h1]; ring
          · rw [zero_pow h2]; ring
      have h2 : (liftRtoC2 g).coeff (Finsupp.single 0 m) =
          (homogenizeC m g).coeff (Finsupp.single 0 m) := by
        rw [← dehomogC_homogenizeC_eq_liftRtoC2 m g]
        unfold homogenizeC dehomogC
        simp only [map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hle : e 0 + e 1 ≤ m := by
          have h1 := MvPolynomial.le_totalDegree he
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
          omega
        simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        by_cases he0 : e = Finsupp.single 0 m
        · subst he0
          rw [if_pos (by ext i; fin_cases i <;> simp), if_pos (by ext i; fin_cases i <;> simp)]
        · rw [if_neg (fun h ↦ he0 (by
              have h0 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h
              have h1 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) h
              simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1])),
            if_neg (fun h ↦ he0 (by
              have h0 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) h
              have h1 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 1) h
              simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1]))]
      rw [h2, h1]; exact h100
    rw [MvPolynomial.coeff_pderiv]
    have hadd : Finsupp.single (0 : Fin 2) (m - 1) + Finsupp.single 0 1 = Finsupp.single 0 m := by
      ext i; fin_cases i <;> simp <;> omega
    rw [hadd]
    simp only [Finsupp.single_eq_same]
    exact mul_ne_zero hcoeff_m (Nat.cast_add_one_ne_zero _)
  have hfy_coeff_top : ∀ g : MvPolynomial (Fin 2) ℝ, g.totalDegree ≤ m →
      MvPolynomial.eval ![0, 1, 0] (homogenizeC m g) ≠ 0 →
      (pderiv 1 (liftRtoC2 g)).coeff (Finsupp.single 1 (m - 1)) ≠ 0 ∧
      (pderiv 1 (pderiv 1 (liftRtoC2 g))).coeff (Finsupp.single 1 (m - 2)) ≠ 0 := fun g hg h010 ↦ by
    have hcoeff_m : (liftRtoC2 g).coeff (Finsupp.single 1 m) ≠ 0 := by
      have h1 : (homogenizeC m g).coeff (Finsupp.single 1 m) =
          MvPolynomial.eval ![0, 1, 0] (homogenizeC m g) := by
        have hG := homogenizeC_isHomogeneous hg
        rw [(homogenizeC m g).as_sum, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hdeg := hG (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hdeg
        simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
        rw [MvPolynomial.coeff_monomial, MvPolynomial.eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, one_pow]
        by_cases he1 : e = Finsupp.single 1 m
        · rw [if_pos he1, he1]; simp
        · rw [if_neg he1]
          have h02 : e 0 ≠ 0 ∨ e 2 ≠ 0 := by
            by_contra h0; push Not at h0
            apply he1; ext i; fin_cases i <;> simp [h0.1, h0.2] <;> omega
          rcases h02 with h0 | h2
          · rw [zero_pow h0]; ring
          · rw [zero_pow h2]; ring
      have h2 : (liftRtoC2 g).coeff (Finsupp.single 1 m) =
          (homogenizeC m g).coeff (Finsupp.single 1 m) := by
        rw [← dehomogC_homogenizeC_eq_liftRtoC2 m g]
        unfold homogenizeC dehomogC
        simp only [map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hle : e 0 + e 1 ≤ m := by
          have h1 := MvPolynomial.le_totalDegree he
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
          omega
        simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        by_cases he1 : e = Finsupp.single 1 m
        · subst he1
          rw [if_pos (by ext i; fin_cases i <;> simp), if_pos (by ext i; fin_cases i <;> simp)]
        · rw [if_neg (fun h ↦ he1 (by
              have h0 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) h
              have h1 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) h
              simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1])),
            if_neg (fun h ↦ he1 (by
              have h0 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) h
              have h1 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 1) h
              simp at h0 h1; ext i; fin_cases i <;> simp [h0, h1]))]
      rw [h2, h1]; exact h010
    have h1 : (pderiv 1 (liftRtoC2 g)).coeff (Finsupp.single 1 (m - 1)) ≠ 0 := by
      rw [MvPolynomial.coeff_pderiv]
      have hadd : Finsupp.single (1 : Fin 2) (m - 1) + Finsupp.single 1 1 = Finsupp.single 1 m := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hadd]
      simp only [Finsupp.single_eq_same]
      exact mul_ne_zero hcoeff_m (Nat.cast_add_one_ne_zero _)
    refine ⟨h1, ?_⟩
    rw [MvPolynomial.coeff_pderiv]
    have hadd : Finsupp.single (1 : Fin 2) (m - 2) + Finsupp.single 1 1 =
        Finsupp.single 1 (m - 1) := by
      ext i; fin_cases i <;> simp <;> omega
    rw [hadd]
    simp only [Finsupp.single_eq_same]
    exact mul_ne_zero h1 (Nat.cast_add_one_ne_zero _)
  -- Step B: `f₂ = f₁ + C a * X 0` so `pderiv 0 f₂_C` is coprime to `hessianC f₁_C`.
  obtain ⟨δ₂, hδ₂_pos, hpers₂⟩ :=
    smoothOvals_persist_disjoint f₁ (MvPolynomial.X 0) O₁ hdisj₁ Set.univ
      isOpen_univ (fun _ _ _ ↦ trivial)
  obtain ⟨S_a, hS_a⟩ := finite_bad_shifts_coprime (pderiv 0 (liftRtoC2 f₁)) (hessianC (liftRtoC2 f₁)) hH₁_ne
  obtain ⟨a, ha_mem, ha_not⟩ := exists_Ioo_notMem_finset hδ₂_pos S_a
  obtain ⟨O₂, hdisj₂, _⟩ := hpers₂ a (abs_lt.mpr ha_mem)
  let f₂ : MvPolynomial (Fin 2) ℝ := f₁ + MvPolynomial.C a * MvPolynomial.X 0
  have hf₂_deg : f₂.totalDegree ≤ m := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le hf₁_deg ?_)
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp; omega)
  have hf₂_p0 : pderiv 0 (liftRtoC2 f₂) = pderiv 0 (liftRtoC2 f₁) + MvPolynomial.C (a : ℂ) := by
    simp [f₂, liftRtoC2_add, liftRtoC2_mul, liftRtoC2_C, liftRtoC2_X, map_add, Derivation.leibniz, pderiv_X]
  have hf₂_p1 : pderiv 1 (liftRtoC2 f₂) = pderiv 1 (liftRtoC2 f₁) := by
    simp [f₂, liftRtoC2_add, liftRtoC2_mul, liftRtoC2_C, liftRtoC2_X, map_add, Derivation.leibniz, pderiv_X]
  have hf₂_H : hessianC (liftRtoC2 f₂) = hessianC (liftRtoC2 f₁) := by
    have h := hessianC_add_linear (liftRtoC2 f₁) (a : ℂ) 0 0
    simpa [f₂, liftRtoC2_add, liftRtoC2_mul, liftRtoC2_C, liftRtoC2_X] using h
  have hf₂_p0_ne : pderiv 0 (liftRtoC2 f₂) ≠ 0 := by
    have hc := hfx_coeff_top f₁ hf₁_deg hF₁100
    intro h0
    have h1 := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 (m - 1))) h0
    rw [hf₂_p0, MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_zero] at h1
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 (m - 1) :=
      Ne.symm (Finsupp.single_ne_zero.mpr (by omega))
    simp [hne0] at h1
    exact hc h1
  have hS_H_fin : {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] (pderiv 0 (liftRtoC2 f₂)) = 0 ∧
      MvPolynomial.eval ![p.1, p.2] (hessianC (liftRtoC2 f₂)) = 0}.Finite := by
    refine common_zeros_finite_of_coprime hf₂_p0_ne (by rw [hf₂_H]; exact hH₁_ne) ?_
    rw [hf₂_p0, hf₂_H]
    exact hS_a a ha_not
  -- Step C: `f₃ = f₂ + C b * X 1` so `pderiv 1 f₃_C` is coprime to `pderiv 0 f₃_C` AND to `f_yy`,
  -- and avoids all points of `S_H`!
  obtain ⟨δ₃, hδ₃_pos, hpers₃⟩ :=
    smoothOvals_persist_disjoint f₂ (MvPolynomial.X 1) O₂ hdisj₂ (fun _ ↦ Set.univ)
      (fun _ ↦ isOpen_univ) (fun _ _ _ ↦ trivial)
  obtain ⟨S_b1, hS_b1⟩ :=
    finite_bad_shifts_coprime (pderiv 1 (liftRtoC2 f₂)) (pderiv 0 (liftRtoC2 f₂)) hf₂_p0_ne
  have hf₂_yy_ne : pderiv 1 (pderiv 1 (liftRtoC2 f₂)) ≠ 0 := by
    have h1 := (hfy_coeff_top f₁ hf₁_deg hF₁010).2
    rw [hf₂_p1]
    intro h0; rw [h0, MvPolynomial.coeff_zero] at h1; exact h1 rfl
  obtain ⟨S_b2, hS_b2⟩ :=
    finite_bad_shifts_coprime (pderiv 1 (liftRtoC2 f₂)) (pderiv 1 (pderiv 1 (liftRtoC2 f₂))) hf₂_yy_ne
  let S_b3 : Finset ℝ :=
    hS_H_fin.toFinset.image (fun p ↦ -(MvPolynomial.eval ![p.1, p.2] (pderiv 1 (liftRtoC2 f₂))).re)
  obtain ⟨b, hb_mem, hb_not⟩ := exists_Ioo_notMem_finset hδ₃_pos (S_b1 ∪ (S_b2 ∪ S_b3))
  have hb_not1 : b ∉ S_b1 := fun h ↦ hb_not (Finset.mem_union_left _ h)
  have hb_not2 : b ∉ S_b2 := fun h ↦ hb_not (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hb_not3 : b ∉ S_b3 := fun h ↦ hb_not (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  obtain ⟨O₃, hdisj₃, _⟩ := hpers₃ b (abs_lt.mpr hb_mem)
  let f₃ : MvPolynomial (Fin 2) ℝ := f₂ + MvPolynomial.C b * MvPolynomial.X 1
  have hf₃_deg : f₃.totalDegree ≤ m := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le hf₂_deg ?_)
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp; omega)
  have hf₃_p0 : pderiv 0 (liftRtoC2 f₃) = pderiv 0 (liftRtoC2 f₂) := by
    simp [f₃, liftRtoC2_add, liftRtoC2_mul, liftRtoC2_C, liftRtoC2_X, map_add, Derivation.leibniz, pderiv_X]
  have hf₃_p1 : pderiv 1 (liftRtoC2 f₃) = pderiv 1 (liftRtoC2 f₂) + MvPolynomial.C (b : ℂ) := by
    simp [f₃, liftRtoC2_add, liftRtoC2_mul, liftRtoC2_C, liftRtoC2_X, map_add, Derivation.leibniz, pderiv_X]
  have hf₃_H : hessianC (liftRtoC2 f₃) = hessianC (liftRtoC2 f₂) := by
    have h := hessianC_add_linear (liftRtoC2 f₂) 0 (b : ℂ) 0
    simpa [f₃, liftRtoC2_add, liftRtoC2_mul, liftRtoC2_C, liftRtoC2_X] using h
  have hf₃_yy : pderiv 1 (pderiv 1 (liftRtoC2 f₃)) = pderiv 1 (pderiv 1 (liftRtoC2 f₂)) := by
    rw [hf₃_p1]; simp [map_add]
  have hf₃_p1_ne : pderiv 1 (liftRtoC2 f₃) ≠ 0 := by
    have hc := (hfy_coeff_top f₁ hf₁_deg hF₁010).1
    intro h0
    have h1 := congr_arg (fun q ↦ q.coeff (Finsupp.single 1 (m - 1))) h0
    rw [hf₃_p1, hf₂_p1, MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_zero] at h1
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 (m - 1) :=
      Ne.symm (Finsupp.single_ne_zero.mpr (by omega))
    simp [hne0] at h1
    exact hc h1
  have hCrit₃_fin : {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] (pderiv 0 (liftRtoC2 f₃)) = 0 ∧
      MvPolynomial.eval ![p.1, p.2] (pderiv 1 (liftRtoC2 f₃)) = 0}.Finite := by
    have hsym : {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] (pderiv 0 (liftRtoC2 f₃)) = 0 ∧
        MvPolynomial.eval ![p.1, p.2] (pderiv 1 (liftRtoC2 f₃)) = 0} =
        {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] (pderiv 1 (liftRtoC2 f₃)) = 0 ∧
        MvPolynomial.eval ![p.1, p.2] (pderiv 0 (liftRtoC2 f₃)) = 0} := by
      ext p; exact and_comm
    rw [hsym]
    refine common_zeros_finite_of_coprime hf₃_p1_ne (by rw [hf₃_p0]; exact hf₂_p0_ne) ?_
    rw [hf₃_p1, hf₃_p0]
    exact hS_b1 b hb_not1
  have hFyy₃_fin : {p : ℂ × ℂ | MvPolynomial.eval ![p.1, p.2] (pderiv 1 (liftRtoC2 f₃)) = 0 ∧
      MvPolynomial.eval ![p.1, p.2] (pderiv 1 (pderiv 1 (liftRtoC2 f₃))) = 0}.Finite := by
    refine common_zeros_finite_of_coprime hf₃_p1_ne (by rw [hf₃_yy]; exact hf₂_yy_ne) ?_
    rw [hf₃_p1, hf₃_yy]
    exact hS_b2 b hb_not2
  have hMorse₃ : ∀ x₀ y₀ : ℂ, MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f₃)) = 0 →
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f₃)) = 0 →
      MvPolynomial.eval ![x₀, y₀] (hessianC (liftRtoC2 f₃)) ≠ 0 := by
    intro x₀ y₀ h0 h1 hH0
    rw [hf₃_p0] at h0
    rw [hf₃_p1, map_add, MvPolynomial.eval_C] at h1
    rw [hf₃_H] at hH0
    have hmem : (x₀, y₀) ∈ hS_H_fin.toFinset := hS_H_fin.mem_toFinset.mpr ⟨h0, hH0⟩
    have hre := congr_arg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact hb_not3 (Finset.mem_image.mpr ⟨(x₀, y₀), hmem, by linarith⟩)
  -- Step D: `f = f₃ + C c` so `f_C(p) ≠ 0` for all `p ∈ Crit(f₃)`!
  obtain ⟨δ₄, hδ₄_pos, hpers₄⟩ :=
    smoothOvals_persist_disjoint f₃ (1 : MvPolynomial (Fin 2) ℝ) O₃ hdisj₃ (fun _ ↦ Set.univ)
      (fun _ ↦ isOpen_univ) (fun _ _ _ ↦ trivial)
  let S_c : Finset ℝ :=
    hCrit₃_fin.toFinset.image (fun p ↦ -(MvPolynomial.eval ![p.1, p.2] (liftRtoC2 f₃)).re)
  obtain ⟨c, hc_mem, hc_not⟩ := exists_Ioo_notMem_finset hδ₄_pos S_c
  obtain ⟨O, hdisj, _⟩ := hpers₄ c (abs_lt.mpr hc_mem)
  let f : MvPolynomial (Fin 2) ℝ := f₃ + MvPolynomial.C c * 1
  have hf_eq_lin : f = f₁ + (MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c) := by
    simp only [f, f₃, f₂, mul_one]; ring
  have hf_deg_le : f.totalDegree ≤ m := by
    rw [hf_eq_lin]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le hf₁_deg ((hlin_deg a b c).trans (by omega)))
  have hF_Z0 : ∀ u v : ℂ, MvPolynomial.eval ![u, v, 0] (homogenizeC m f) =
      MvPolynomial.eval ![u, v, 0] (homogenizeC m f₁) := fun u v ↦ by
    rw [hf_eq_lin, homogenizeC_add, map_add,
      homogenizeC_eval_Z0_of_lt (lt_of_le_of_lt (hlin_deg a b c) (by omega)) u v, add_zero]
  have hF_p0_Z0 : ∀ u v : ℂ, MvPolynomial.eval ![u, v, 0] (pderiv 0 (homogenizeC m f)) =
      MvPolynomial.eval ![u, v, 0] (pderiv 0 (homogenizeC m f₁)) := fun u v ↦ by
    rw [hf_eq_lin, homogenizeC_add, map_add, map_add,
      homogenizeC_pderiv0_eval_Z0_of_lt (lt_of_le_of_lt (hlin_deg a b c) (by omega)) u v, add_zero]
  have hF100 : MvPolynomial.eval ![1, 0, 0] (homogenizeC m f) ≠ 0 := by
    rw [hF_Z0]; exact hF₁100
  have hF010 : MvPolynomial.eval ![0, 1, 0] (homogenizeC m f) ≠ 0 := by
    rw [hF_Z0]; exact hF₁010
  have hF_simple : ∀ u₀ : ℂ, MvPolynomial.eval ![u₀, 1, 0] (homogenizeC m f) = 0 →
      MvPolynomial.eval ![u₀, 1, 0] (pderiv 0 (homogenizeC m f)) ≠ 0 := by
    intro u₀ hu₀
    rw [hF_Z0] at hu₀; rw [hF_p0_Z0]; exact hF₁_simple u₀ hu₀
  have hf_deg_eq : f.totalDegree = m := by
    apply le_antisymm hf_deg_le
    by_contra hlt; push Not at hlt
    exact hF100 (homogenizeC_eval_Z0_of_lt hlt 1 0)
  have hf_p0 : pderiv 0 (liftRtoC2 f) = pderiv 0 (liftRtoC2 f₃) := by
    simp [f, mul_one, liftRtoC2_add, liftRtoC2_C, map_add]
  have hf_p1 : pderiv 1 (liftRtoC2 f) = pderiv 1 (liftRtoC2 f₃) := by
    simp [f, mul_one, liftRtoC2_add, liftRtoC2_C, map_add]
  have hf_H : hessianC (liftRtoC2 f) = hessianC (liftRtoC2 f₃) := by
    unfold hessianC; rw [hf_p0, hf_p1]
  have hf_smooth : ∀ x₀ y₀ : ℂ, MvPolynomial.eval ![x₀, y₀] (liftRtoC2 f) = 0 →
      MvPolynomial.eval ![x₀, y₀] (pderiv 0 (liftRtoC2 f)) ≠ 0 ∨
      MvPolynomial.eval ![x₀, y₀] (pderiv 1 (liftRtoC2 f)) ≠ 0 := by
    intro x₀ y₀ hf0
    by_contra hall; push Not at hall
    rcases hall with ⟨h0, h1⟩
    rw [hf_p0] at h0; rw [hf_p1] at h1
    have hmem : (x₀, y₀) ∈ hCrit₃_fin.toFinset := hCrit₃_fin.mem_toFinset.mpr ⟨h0, h1⟩
    simp only [f, mul_one, liftRtoC2_add, liftRtoC2_C, map_add, MvPolynomial.eval_C] at hf0
    have hre := congr_arg Complex.re hf0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact hc_not (Finset.mem_image.mpr ⟨(x₀, y₀), hmem, by linarith⟩)
  refine ⟨f, O, hf_deg_eq, hdisj, hF100, hF010, hF_simple, ?_, ?_, hf_smooth, ?_, ?_⟩
  · simpa only [hf_p0, hf_p1] using hCrit₃_fin
  · intro x₀ y₀ h0 h1; rw [hf_H]; rw [hf_p0] at h0; rw [hf_p1] at h1; exact hMorse₃ x₀ y₀ h0 h1
  · exact f_and_fy_finite_of_smooth_aff hm hf_deg_le hF010 hf_smooth
  · simpa only [hf_p1] using hFyy₃_fin

/-! ## 5. Reparameterizing a `SmoothOval f` to a Hamiltonian Periodic Orbit -/

/-- Any `SmoothOval f` can be reparameterized into a Hamiltonian periodic orbit `γ_H` with
`γ_H'(s) = (-f_y(γ_H s), f_x(γ_H s))`, identical image `Set.range γ_H = Set.range O.γ`,
minimal period `T_H > 0`, and nonzero signed area. -/
theorem smoothOval_to_hamiltonian_reparam (f : MvPolynomial (Fin 2) ℝ) (O : SmoothOval f) :
    ∃ (T_H : ℝ) (γ_H : ℝ → ℝ × ℝ),
      0 < T_H ∧
      (∀ s, HasDerivAt (fun u ↦ (γ_H u).1) (-MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 1 f)) s) ∧
      (∀ s, HasDerivAt (fun u ↦ (γ_H u).2) (MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 0 f)) s) ∧
      (∀ s, γ_H (s + T_H) = γ_H s) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) T_H, γ_H s ≠ γ_H 0) ∧
      (∀ s, MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] f = 0) ∧
      Set.range γ_H = Set.range O.γ ∧
      ∫ s in (0 : ℝ)..T_H, (γ_H s).2 * (-MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 1 f)) ≠ 0 := by
  have hcont_γ : Continuous O.γ :=
    continuous_iff_continuousAt.mpr fun t ↦ (O.hderiv t).continuousAt
  have hfx_cont : Continuous (fun t ↦ MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 f)) :=
    (continuous_eval_mv2 (pderiv 0 f)).comp hcont_γ
  have hfy_cont : Continuous (fun t ↦ MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 f)) :=
    (continuous_eval_mv2 (pderiv 1 f)).comp hcont_γ
  -- Along `O.γ`, `f_x * dx + f_y * dy = 0`.
  have hortho : ∀ t, MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 f) * (O.γ' t).1 +
      MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 f) * (O.γ' t).2 = 0 := fun t ↦ by
    have hd := hasDerivAt_eval_mv2 f
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (O.hderiv t))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (O.hderiv t))
    have hconst : (fun u ↦ MvPolynomial.eval ![(O.γ u).1, (O.γ u).2] f) = fun _ ↦ 0 :=
      funext O.hon
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const t (0 : ℝ))
  -- Proportionality scalar `λ(t) = (dy * f_x - dx * f_y) / (f_x^2 + f_y^2)` satisfies
  -- `dx = λ * (-f_y)` and `dy = λ * f_x`, and `λ(t) ≠ 0` everywhere!
  let denom : ℝ → ℝ := fun t ↦
    (MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 f)) ^ 2 +
      (MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 f)) ^ 2
  have hdenom_pos : ∀ t, 0 < denom t := fun t ↦ by
    rcases O.hgrad t with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  let lam : ℝ → ℝ := fun t ↦
    ((O.γ' t).2 * MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 f) -
      (O.γ' t).1 * MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 f)) / denom t
  have hlam_cont : Continuous lam :=
    (((continuous_snd.comp O.hcont').mul hfx_cont).sub
      ((continuous_fst.comp O.hcont').mul hfy_cont)).div
      ((hfx_cont.pow 2).add (hfy_cont.pow 2)) (fun t ↦ ne_of_gt (hdenom_pos t))
  have hlam_dx : ∀ t, (O.γ' t).1 = lam t * (-MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 f)) :=
    fun t ↦ by
      have hd : denom t ≠ 0 := ne_of_gt (hdenom_pos t)
      have ho := hortho t
      dsimp only [lam, denom] at hd ⊢
      field_simp [hd]
      linear_combination MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 f) * ho
  have hlam_dy : ∀ t, (O.γ' t).2 = lam t * MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 0 f) :=
    fun t ↦ by
      have hd : denom t ≠ 0 := ne_of_gt (hdenom_pos t)
      have ho := hortho t
      dsimp only [lam, denom] at hd ⊢
      field_simp [hd]
      linear_combination MvPolynomial.eval ![(O.γ t).1, (O.γ t).2] (pderiv 1 f) * ho
  have hlam_ne : ∀ t, lam t ≠ 0 := fun t h0 ↦ O.hγ'_ne t (Prod.ext
    (by rw [hlam_dx t, h0, zero_mul]; rfl) (by rw [hlam_dy t, h0, zero_mul]; rfl))
  -- Since `lam` is continuous and nowhere zero on `ℝ`, it has constant sign `σ = ±1`!
  have hlam_sign : (∀ t, 0 < lam t) ∨ (∀ t, lam t < 0) := by
    rcases lt_or_gt_of_ne (hlam_ne 0) with hneg | hpos
    · right; intro t
      by_contra hge; push Not at hge
      have hpos_t : 0 < lam t := lt_of_le_of_ne hge (hlam_ne t).symm
      have h0mem : (0 : ℝ) ∈ Set.Icc (lam 0) (lam t) := ⟨le_of_lt hneg, le_of_lt hpos_t⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_uIcc hlam_cont.continuousOn
        (Set.Icc_subset_uIcc h0mem)
      exact hlam_ne c hc
    · left; intro t
      by_contra hle; push Not at hle
      have hneg_t : lam t < 0 := lt_of_le_of_ne hle (hlam_ne t)
      have h0mem : (0 : ℝ) ∈ Set.Icc (lam t) (lam 0) := ⟨le_of_lt hneg_t, le_of_lt hpos⟩
      obtain ⟨c, _, hc⟩ := intermediate_value_uIcc hlam_cont.continuousOn
        (Set.Icc_subset_uIcc' h0mem)
      exact hlam_ne c hc
  -- Let `σ = 1` if `lam > 0`, `-1` if `lam < 0`, so `w(t) = σ * lam(σ * t) > 0` is `T`-periodic!
  set σ : ℝ := if 0 < lam 0 then 1 else -1
  have hσ_sq : σ * σ = 1 := by by_cases h : 0 < lam 0 <;> simp [σ, h]
  have hσ_ne : σ ≠ 0 := by by_cases h : 0 < lam 0 <;> simp [σ, h]
  let γ₁ : ℝ → ℝ × ℝ := fun t ↦ O.γ (σ * t)
  let w : ℝ → ℝ := fun t ↦ σ * lam (σ * t)
  have hw_pos : ∀ t, 0 < w t := fun t ↦ by
    rcases hlam_sign with hpos | hneg
    · simp only [w, σ, if_pos (hpos 0), one_mul]; exact hpos _
    · simp only [w, σ, if_neg (not_lt.mpr (le_of_lt (hneg 0))), neg_one_mul]
      linarith [hneg (-t)]
  have hw_cont : Continuous w := continuous_const.mul (hlam_cont.comp (continuous_const.mul continuous_id))
  have hγ₁_per : ∀ t, γ₁ (t + O.T) = γ₁ t := fun t ↦ by
    dsimp only [γ₁]
    by_cases h : 0 < lam 0
    · simp only [σ, if_pos h, one_mul]; exact O.hper t
    · simp only [σ, if_neg h, neg_one_mul]
      have h1 : -(t + O.T) + O.T = -t := by ring
      rw [← h1, O.hper]
  have hw_per : ∀ t, w (t + O.T) = w t := fun t ↦ by
    have hγ'_per : ∀ u, O.γ' (u + O.T) = O.γ' u := fun u ↦ by
      have h1 : HasDerivAt (fun s ↦ O.γ (s + O.T)) (O.γ' (u + O.T)) u := by
        simpa using (O.hderiv (u + O.T)).comp u ((hasDerivAt_id' u).add_const O.T)
      have h2 : (fun s ↦ O.γ (s + O.T)) = O.γ := funext O.hper
      rw [h2] at h1
      exact h1.unique (O.hderiv u)
    have hlam_per : ∀ u, lam (u + O.T) = lam u := fun u ↦ by
      simp only [lam, denom, O.hper, hγ'_per]
    dsimp only [w]
    by_cases h : 0 < lam 0
    · simp only [σ, if_pos h, one_mul]; exact hlam_per t
    · simp only [σ, if_neg h, neg_one_mul]
      have h1 : -(t + O.T) + O.T = -t := by ring
      rw [← h1, hlam_per]
  -- Reparameterize via `τ(t) = ∫ u in 0..t, w u`:
  let τ : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, w u
  have hτ_deriv : ∀ t, HasDerivAt τ (w t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 t)
      (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt
  have hτ_cont : Continuous τ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hτ_deriv t).continuousAt
  have hτ_strict : StrictMono τ :=
    strictMono_of_deriv_pos fun t ↦ by rw [(hτ_deriv t).deriv]; exact hw_pos t
  set T_H : ℝ := τ O.T
  have hTH_pos : 0 < T_H := by
    have h0 : τ 0 = 0 := intervalIntegral.integral_same
    rw [← h0]; exact hτ_strict O.hT
  have hτ_shift : ∀ t, τ (t + O.T) = τ t + T_H := fun t ↦ by
    have hdiff : ∀ s, HasDerivAt (fun u ↦ τ (u + O.T) - τ u) 0 s := fun s ↦ by
      have h1 : HasDerivAt (fun u ↦ τ (u + O.T)) (w (s + O.T)) s := by
        have hcomp := (hτ_deriv (s + O.T)).comp s ((hasDerivAt_id' s).add_const O.T)
        simpa [Function.comp_def] using hcomp
      convert h1.sub (hτ_deriv s) using 1
      rw [hw_per s, sub_self]
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
      (fun s ↦ (hdiff s).deriv) t 0
    have h0 : τ 0 = 0 := intervalIntegral.integral_same
    simp only [zero_add, h0, sub_zero] at hconst
    linarith
  have hτ_surj : Function.Surjective τ := by
    -- `τ(k * O.T) = k * T_H` is unbounded above and below!
    have hτ_int : ∀ k : ℤ, τ (k * O.T) = k * T_H := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp [τ]
      | succ n ih =>
        push_cast at ih ⊢
        rw [add_mul, one_mul, hτ_shift, ih]; ring
      | pred n ih =>
        push_cast at ih ⊢
        have h1 := hτ_shift ((-↑n - 1) * O.T)
        have h2 : (-↑n - 1) * O.T + O.T = -↑n * O.T := by ring
        rw [h2, ih] at h1
        linarith
    intro y
    obtain ⟨k, hk⟩ := exists_int_gt (|y| / T_H)
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (div_nonneg (abs_nonneg y) (le_of_lt hTH_pos)) hk
    have hlo : τ ((-k : ℤ) * O.T) ≤ y := by
      rw [hτ_int]; push_cast
      have h1 : |y| < (k : ℝ) * T_H := (div_lt_iff₀ hTH_pos).mp hk
      linarith [(abs_lt.mp h1).1]
    have hhi : y ≤ τ ((k : ℤ) * O.T) := by
      rw [hτ_int]
      have h1 : |y| < (k : ℝ) * T_H := (div_lt_iff₀ hTH_pos).mp hk
      linarith [(abs_lt.mp h1).2]
    have hle : ((-k : ℤ) * O.T : ℝ) ≤ (k : ℤ) * O.T := by push_cast; nlinarith [O.hT]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hτ_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  let eIso := StrictMono.orderIsoOfSurjective τ hτ_strict hτ_surj
  let τInv : ℝ → ℝ := eIso.toHomeomorph.symm
  have hτ_inv : ∀ s, τ (τInv s) = s := eIso.apply_symm_apply
  have hinv_τ : ∀ t, τInv (τ t) = t := eIso.symm_apply_apply
  have hτInv_cont : Continuous τInv := eIso.toHomeomorph.symm.continuous
  have hτInv_deriv : ∀ s, HasDerivAt τInv (1 / w (τInv s)) s := fun s ↦ by
    have h1 := HasDerivAt.of_local_left_inverse hτInv_cont.continuousAt (hτ_deriv (τInv s))
      (ne_of_gt (hw_pos (τInv s))) (Filter.Eventually.of_forall hτ_inv)
    simpa [one_div] using h1
  let γ_H : ℝ → ℝ × ℝ := fun s ↦ γ₁ (τInv s)
  have hγ₁_dx : ∀ t, HasDerivAt (fun u ↦ (γ₁ u).1)
      (w t * (-MvPolynomial.eval ![(γ₁ t).1, (γ₁ t).2] (pderiv 1 f))) t := fun t ↦ by
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (σ * t) (O.hderiv (σ * t))).comp t
      ((hasDerivAt_id t).const_mul σ)
    have hval : (ContinuousLinearMap.fst ℝ ℝ ℝ) (O.γ' (σ * t)) * (σ * 1) =
        w t * (-MvPolynomial.eval ![(γ₁ t).1, (γ₁ t).2] (pderiv 1 f)) := by
      change (O.γ' (σ * t)).1 * (σ * 1) = _
      rw [hlam_dx (σ * t)]
      dsimp only [w, γ₁]; ring
    rw [← hval]
    exact h1
  have hγ₁_dy : ∀ t, HasDerivAt (fun u ↦ (γ₁ u).2)
      (w t * MvPolynomial.eval ![(γ₁ t).1, (γ₁ t).2] (pderiv 0 f)) t := fun t ↦ by
    have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (σ * t) (O.hderiv (σ * t))).comp t
      ((hasDerivAt_id t).const_mul σ)
    have hval : (ContinuousLinearMap.snd ℝ ℝ ℝ) (O.γ' (σ * t)) * (σ * 1) =
        w t * MvPolynomial.eval ![(γ₁ t).1, (γ₁ t).2] (pderiv 0 f) := by
      change (O.γ' (σ * t)).2 * (σ * 1) = _
      rw [hlam_dy (σ * t)]
      dsimp only [w, γ₁]; ring
    rw [← hval]
    exact h1
  refine ⟨T_H, γ_H, hTH_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have h1 := (hγ₁_dx (τInv s)).comp s (hτInv_deriv s)
    have hwne : w (τInv s) ≠ 0 := ne_of_gt (hw_pos (τInv s))
    have hval : w (τInv s) * -MvPolynomial.eval ![(γ₁ (τInv s)).1, (γ₁ (τInv s)).2] (pderiv 1 f) *
        (1 / w (τInv s)) = -MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 1 f) := by
      dsimp only [γ_H]; field_simp [hwne]
    rw [← hval]; exact h1
  · intro s
    have h1 := (hγ₁_dy (τInv s)).comp s (hτInv_deriv s)
    have hwne : w (τInv s) ≠ 0 := ne_of_gt (hw_pos (τInv s))
    have hval : w (τInv s) * MvPolynomial.eval ![(γ₁ (τInv s)).1, (γ₁ (τInv s)).2] (pderiv 0 f) *
        (1 / w (τInv s)) = MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 0 f) := by
      dsimp only [γ_H]; field_simp [hwne]
    rw [← hval]; exact h1
  · intro s
    have hinv_shift : τInv (s + T_H) = τInv s + O.T := by
      apply hτ_strict.injective
      rw [hτ_inv, hτ_shift, hτ_inv]
    simp only [γ_H, hinv_shift, hγ₁_per]
  · intro s hs hEq
    have h0inv : τInv 0 = 0 := by
      calc τInv 0 = τInv (τ 0) := by rw [show τ 0 = 0 from intervalIntegral.integral_same]
        _ = 0 := hinv_τ 0
    have hs1 : 0 < τInv s := by
      by_contra hle; push Not at hle
      have hle' : τ (τInv s) ≤ τ 0 := hτ_strict.monotone hle
      rw [hτ_inv, show τ 0 = 0 from intervalIntegral.integral_same] at hle'
      linarith [hs.1]
    have hs2 : τInv s < O.T := by
      by_contra hge; push Not at hge
      have hge' : τ O.T ≤ τ (τInv s) := hτ_strict.monotone hge
      rw [hτ_inv] at hge'
      linarith [hs.2]
    simp only [γ_H, h0inv, γ₁, mul_zero] at hEq
    by_cases h : 0 < lam 0
    · simp only [σ, if_pos h, one_mul] at hEq
      have hinj := O.hinj ⟨le_of_lt hs1, hs2⟩ ⟨le_rfl, O.hT⟩ hEq
      linarith
    · simp only [σ, if_neg h, neg_one_mul] at hEq
      have hsh : O.γ (O.T - τInv s) = O.γ 0 := by
        have h1 : O.T - τInv s = -τInv s + O.T := by ring
        rw [h1, O.hper]; exact hEq
      have hinj := O.hinj ⟨by linarith, by linarith⟩ ⟨le_rfl, O.hT⟩ hsh
      linarith
  · intro s; exact O.hon (σ * τInv s)
  · ext p
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨σ * τInv s, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨τ (σ * t), ?_⟩
      simp only [γ_H, hinv_τ, γ₁, ← mul_assoc, hσ_sq, one_mul]
  · -- Nonzero signed area by change of variables `s = τ(t)`!
    have hcomp : ∫ t in (0 : ℝ)..O.T,
        (γ_H (τ t)).2 * (-MvPolynomial.eval ![(γ_H (τ t)).1, (γ_H (τ t)).2] (pderiv 1 f)) * w t =
        ∫ s in (0 : ℝ)..T_H,
          (γ_H s).2 * (-MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 1 f)) := by
      have hcont_H : Continuous (fun s ↦ (γ_H s).2 *
          (-MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 1 f))) := by
        have hcont_γH : Continuous γ_H :=
          (hcont_γ.comp (continuous_const.mul continuous_id)).comp hτInv_cont
        exact (continuous_snd.comp hcont_γH).mul
          ((continuous_eval_mv2 (pderiv 1 f)).comp hcont_γH).neg
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (f := τ) (f' := w)
        (g := fun s ↦ (γ_H s).2 * (-MvPolynomial.eval ![(γ_H s).1, (γ_H s).2] (pderiv 1 f)))
        (a := 0) (b := O.T) (fun t _ ↦ hτ_deriv t) hw_cont.continuousOn hcont_H
      have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
      simpa [hτ0, T_H] using hsub
    rw [← hcomp]
    have hsimp : (fun t ↦ (γ_H (τ t)).2 *
        (-MvPolynomial.eval ![(γ_H (τ t)).1, (γ_H (τ t)).2] (pderiv 1 f)) * w t) =
        fun t ↦ σ * ((O.γ (σ * t)).2 * (O.γ' (σ * t)).1) := by
      ext t
      simp only [γ_H, hinv_τ, γ₁, w]
      have hdx := hlam_dx (σ * t)
      linear_combination -(O.γ (σ * t)).2 * σ * hdx
    rw [hsimp, intervalIntegral.integral_const_mul]
    by_cases h : 0 < lam 0
    · simp only [σ, if_pos h, one_mul]
      exact O.harea
    · simp only [σ, if_neg h, neg_one_mul]
      have hsub : ∫ t in (0 : ℝ)..O.T, (O.γ (-t)).2 * (O.γ' (-t)).1 =
          ∫ u in (0 : ℝ)..O.T, (O.γ u).2 * (O.γ' u).1 := by
        have h1 : ∫ t in (0 : ℝ)..O.T, (O.γ (-t)).2 * (O.γ' (-t)).1 =
            ∫ u in (-O.T)..(0 : ℝ), (O.γ u).2 * (O.γ' u).1 := by
          simpa using intervalIntegral.integral_comp_neg (f := fun u ↦ (O.γ u).2 * (O.γ' u).1)
            (a := 0) (b := O.T)
        rw [h1]
        have hper_int : ∀ u, (O.γ (u + O.T)).2 * (O.γ' (u + O.T)).1 = (O.γ u).2 * (O.γ' u).1 := by
          intro u
          have hγ'_per : O.γ' (u + O.T) = O.γ' u := by
            have hd1 : HasDerivAt (fun s ↦ O.γ (s + O.T)) (O.γ' (u + O.T)) u := by
              have h1 : HasDerivAt (fun s ↦ (O.γ (s + O.T)).1) (O.γ' (u + O.T)).1 u := by
                have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
                  (u + O.T) (O.hderiv (u + O.T))).comp u ((hasDerivAt_id u).add_const O.T)
                simpa using h
              have h2 : HasDerivAt (fun s ↦ (O.γ (s + O.T)).2) (O.γ' (u + O.T)).2 u := by
                have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
                  (u + O.T) (O.hderiv (u + O.T))).comp u ((hasDerivAt_id u).add_const O.T)
                simpa using h
              exact h1.prodMk h2
            have hd2 : (fun s ↦ O.γ (s + O.T)) = O.γ := funext O.hper
            rw [hd2] at hd1
            exact hd1.unique (O.hderiv u)
          rw [O.hper, hγ'_per]
        have hshift := intervalIntegral.integral_comp_add_right
          (f := fun u ↦ (O.γ u).2 * (O.γ' u).1) (a := -O.T) (b := 0) O.T
        simp only [neg_add_cancel, zero_add] at hshift
        rw [← hshift]
        exact intervalIntegral.integral_congr fun u _ ↦ (hper_int u).symm
      rw [hsub]
      exact neg_ne_zero.mpr O.harea

end LogarithmicRigidity
