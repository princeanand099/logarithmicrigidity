/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section3CarnicerDegreeBound
import LogarithmicRigidity.Section4HarnackBound

/-!
# Section 4: Sharp Upper Bound for Standard Planar Systems (`r ≡ 0`, Theorem 1.2 Part 1)

Proves the **upper bound half of Theorem 1.2** unconditionally with **zero custom axioms**:
for every standard real planar polynomial vector field `X` of affine degree `m ≥ 1` whose
saturated projective foliation `ω` of degree `m' ≤ m` has only non-dicritical invariant
algebraic curves, `X.algebraicLimitCycleSet` is finite and has cardinality at most `Hnodal m`.

The proof assembles:
1. `not_isPeriodicOrbit_of_foliationDeg_zero`: a radial foliation (`m' = 0`) admits no periodic
   orbits (every orbit lies on a straight line, contradicting `periodicOrbit_not_on_line`).
2. `exists_irred_invariant_on_periodicOrbit`: every algebraic limit cycle lies on an irreducible
   real invariant polynomial `f ∈ ℝ[x, y]` of degree `≥ 1`.
3. `homogenizeC_irreducible_of_periodicOrbit` & `homogenizeC_isInvariantCurve`: its
   homogenization `F = homogenizeC (f.totalDegree) f ∈ ℂ[X, Y, Z]` is irreducible over `ℂ`
   and `ω`-invariant.
4. `isInvariantCurve_X2_of_standard_eq_deg`: when `m' = m` and `X.IsStandardDeg m`, `L_∞ = {Z=0}`
   is `ω`-invariant.
5. `carnicer_degree_bound` + `theorem_1_1_logarithmic_rigidity_full` +
   `prop_4_1_real_affine_degree_bound` + `harnack_periodicOrbits_on_irred` +
   `lemma_2_4_hBound_mono_superadd`.
-/

namespace LogarithmicRigidity

/-- In a multivariate polynomial ring over a field, a polynomial is a unit iff it is a
nonzero constant `C c`. -/
lemma mvPoly_isUnit_iff_C {σ K : Type*} [Field K] {p : MvPolynomial σ K} :
    IsUnit p ↔ ∃ c : K, IsUnit c ∧ MvPolynomial.C c = p := by
  constructor
  · intro hu
    rcases hu with ⟨u, rfl⟩
    have hmul : (u : MvPolynomial σ K) * (↑(u⁻¹) : MvPolynomial σ K) = 1 := u.mul_inv
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero
    rw [hmul, MvPolynomial.totalDegree_one] at hdeg
    have hd0 : (u : MvPolynomial σ K).totalDegree = 0 := by omega
    refine ⟨(u : MvPolynomial σ K).coeff 0, ?_, ?_⟩
    · rw [isUnit_iff_ne_zero]
      intro h0
      apply u.ne_zero
      ext e
      by_cases he : e = 0
      · subst he; exact h0
      · by_contra hne
        have hmem : e ∈ (u : MvPolynomial σ K).support := MvPolynomial.mem_support_iff.mpr hne
        have hle : e.sum (fun _ n ↦ n) ≤ (u : MvPolynomial σ K).totalDegree :=
          Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum (fun _ n ↦ n)) hmem
        rw [hd0, Nat.le_zero] at hle
        exact he (Finsupp.ext fun i ↦ by
          by_contra hi
          have hpos : 0 < e i := Nat.pos_of_ne_zero hi
          have hmemi : i ∈ e.support := Finsupp.mem_support_iff.mpr hi
          have := Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _) hmemi
          omega)
    · ext e
      by_cases he : e = 0
      · subst he; simp [MvPolynomial.coeff_C]
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
        by_contra hne
        have hne' : (u : MvPolynomial σ K).coeff e ≠ 0 := Ne.symm hne
        have hmem : e ∈ (u : MvPolynomial σ K).support := MvPolynomial.mem_support_iff.mpr hne'
        have hle : e.sum (fun _ n ↦ n) ≤ (u : MvPolynomial σ K).totalDegree :=
          Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum (fun _ n ↦ n)) hmem
        rw [hd0, Nat.le_zero] at hle
        exact he (Finsupp.ext fun i ↦ by
          by_contra hi
          have hpos : 0 < e i := Nat.pos_of_ne_zero hi
          have hmemi : i ∈ e.support := Finsupp.mem_support_iff.mpr hi
          have := Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _) hmemi
          omega)
  · rintro ⟨c, hc, rfl⟩
    exact hc.map MvPolynomial.C

/-- Variant of `mvPoly_isUnit_iff_C` giving `p = C c`. -/
lemma mvPoly_isUnit_iff_eq_C {σ K : Type*} [Field K] {p : MvPolynomial σ K} :
    IsUnit p ↔ ∃ c : K, c ≠ 0 ∧ p = MvPolynomial.C c := by
  rw [mvPoly_isUnit_iff_C]
  exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, isUnit_iff_ne_zero.mp hc, h.symm⟩,
         fun ⟨c, hc, h⟩ ↦ ⟨c, isUnit_iff_ne_zero.mpr hc, h.symm⟩⟩


/-- Every factor of a homogeneous polynomial in `ℂ[X, Y, Z]` is homogeneous. -/
lemma isHomogeneous_of_mul_homog {d : ℕ} {A B : MvPolynomial (Fin 3) ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : (A * B).IsHomogeneous d) :
    ∃ a b : ℕ, A.IsHomogeneous a ∧ B.IsHomogeneous b ∧ a + b = d := by
  obtain ⟨a, hAa⟩ := isHomogeneous_of_dvd_homogeneous hAB (mul_ne_zero hA hB) ⟨B, rfl⟩
  obtain ⟨b, hBb⟩ := isHomogeneous_of_dvd_homogeneous hAB (mul_ne_zero hA hB) ⟨A, mul_comm A B⟩
  exact ⟨a, b, hAa, hBb, (hAa.mul hBb).inj_right hAB (mul_ne_zero hA hB)⟩

private lemma prime_mvPoly_X {n : ℕ} (i : Fin n) :
    Prime (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) := by
  let φ : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (fun j : Fin n ↦ if j = i then (0 : MvPolynomial (Fin n) ℂ) else MvPolynomial.X j)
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
          · rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
            have hprod : (e.prod fun j k ↦ (if j = i then (0 : MvPolynomial (Fin n) ℂ) else MvPolynomial.X j) ^ k) =
                MvPolynomial.monomial e 1 := by
              rw [Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hji : j ≠ i := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hj hei
              simp [hji]
            rw [hprod, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
              MvPolynomial.coeff_monomial, if_pos rfl]
          · intro d hd hne
            rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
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
              rw [hprod0, mul_zero, MvPolynomial.coeff_zero]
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
            · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hji), tsub_zero] at hj; exact hj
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
            · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hji), tsub_zero] at hj; exact hj
          exact hmem (hbe ▸ hb)
      · exact hzero e (by by_contra hne; exact hle (Finsupp.mem_support_iff.mpr hne))
  refine ⟨MvPolynomial.X_ne_zero i, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 := (hker 1).mp (hu.dvd)
    rw [map_one] at h1; exact one_ne_zero h1
  · have h0 := (hker (a * b)).mp hab
    rw [map_mul] at h0
    exact (mul_eq_zero.mp h0).imp (hker a).mpr (hker b).mpr


/-! ## 1. Finite Cardinality Reduction -/

/-- If every injective `Fin N → S` satisfies `N ≤ B`, then `S` is finite and `S.ncard ≤ B`. -/
lemma finite_and_ncard_le_of_inj_bound {α : Type*} {S : Set α} {B : ℕ}
    (hB : ∀ (N : ℕ) (f : Fin N → α), (∀ i, f i ∈ S) → Function.Injective f → N ≤ B) :
    S.Finite ∧ S.ncard ≤ B := by
  have hfin : S.Finite := by
    by_contra hinf
    haveI : Infinite S := Set.infinite_coe_iff.mpr hinf
    let emb : ℕ ↪ S := Infinite.natEmbedding S
    have hle := hB (B + 1) (fun i : Fin (B + 1) ↦ (emb i.1).1)
      (fun i ↦ (emb i.1).2)
      (fun i j hij ↦ Fin.ext (emb.injective (Subtype.ext hij)))
    omega
  refine ⟨hfin, ?_⟩
  classical
  let F := hfin.toFinset
  have hnc : S.ncard = F.card := by
    rw [Set.ncard_eq_toFinset_card S hfin]
  rw [hnc]
  let e : Fin F.card ≃ F := F.equivFin.symm
  exact hB F.card (fun i ↦ (e i).1)
    (fun i ↦ (Set.Finite.mem_toFinset hfin).mp (e i).2)
    (fun i j hij ↦ e.injective (Subtype.ext hij))

/-! ## 2. Dehomogenization and Homogenization Helpers -/

lemma homogenizeC_isHomogeneous {d : ℕ} {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ d) : (homogenizeC d f).IsHomogeneous d := by
  unfold homogenizeC
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    omega
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    add_zero, zero_add, smul_eq_mul, mul_one]
  omega

lemma homogenizeC_eval_one (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![(x : ℂ), (y : ℂ), 1] (homogenizeC d f) =
      ((MvPolynomial.eval ![x, y] f : ℝ) : ℂ) := by
  unfold homogenizeC
  rw [map_sum, f.as_sum, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    one_pow, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]

lemma eval_dehomogC (P : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (dehomogC P) = MvPolynomial.eval ![x, y, 1] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [dehomogC]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp [dehomogC]

lemma homogenizeC_not_dvd_X2 {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    ¬ ((MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ homogenizeC f.totalDegree f) := by
  intro ⟨Q, hQ⟩
  -- Pick a monomial `e ∈ f.support` achieving `e 0 + e 1 = f.totalDegree`.
  have hsupp_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image f.support (fun m ↦ m 0 + m 1) hsupp_ne
  have hdeg_eq : e 0 + e 1 = f.totalDegree := by
    apply le_antisymm
    · have h1 := MvPolynomial.le_totalDegree he
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro m hm
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      exact hmax m hm
  let e3 : Fin 3 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)
  have hc := congr_arg (fun q ↦ q.coeff e3) hQ
  have hlhs : (homogenizeC f.totalDegree f).coeff e3 =
      ((f.coeff e : ℝ) : ℂ) := by
    unfold homogenizeC
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, if_pos]
      ext i; fin_cases i <;> simp [e3] <;> omega
    · intro m _ hme
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro hEq; apply hme
      have h0 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) hEq
      have h1 := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 1) hEq
      simp [e3] at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
    · intro hnot; exact absurd he hnot
  have hrhs : (MvPolynomial.X 2 * Q).coeff e3 = 0 := by
    rw [MvPolynomial.coeff_X_mul]
    have hnot : ¬ (Finsupp.single (2 : Fin 3) 1 ≤ e3) := by
      intro h; have := h 2; simp [e3] at this
    simp [hnot]
  rw [hlhs, hrhs] at hc
  exact MvPolynomial.mem_support_iff.mp he (Complex.ofReal_eq_zero.mp hc)

lemma homogenizeC_ne_zero {d : ℕ} {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    homogenizeC d f ≠ 0 := by
  intro h0
  have hd := congr_arg dehomogC h0
  rw [dehomogC_homogenizeC, map_zero] at hd
  apply hf
  ext e
  have hc := congr_arg (fun q ↦ q.coeff e) hd
  simpa [MvPolynomial.coeff_map] using hc

/-- On `ℂ[X, Y, Z]`, if `P, Q` are homogeneous of the same degree `d` and `dehomogC P = dehomogC Q`,
then `P = Q`. -/
lemma eq_of_isHomogeneous_dehomogC_eq {d : ℕ} {P Q : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (hEq : dehomogC P = dehomogC Q) :
    P = Q := by
  suffices h0 : ∀ R : MvPolynomial (Fin 3) ℂ, R.IsHomogeneous d → dehomogC R = 0 → R = 0 by
    exact sub_eq_zero.mp (h0 (P - Q) (hP.sub hQ) (by rw [map_sub, hEq, sub_self]))
  intro R hR hde
  ext e
  rw [MvPolynomial.coeff_zero]
  by_cases hsum : e 0 + e 1 + e 2 = d
  · let e2 : Fin 2 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)
    have hc := congr_arg (fun q ↦ q.coeff e2) hde
    rw [MvPolynomial.coeff_zero] at hc
    have hde_coeff : (dehomogC R).coeff e2 = R.coeff e := by
      rw [R.as_sum, map_sum, MvPolynomial.coeff_sum]
      by_cases he : e ∈ R.support
      · rw [Finset.sum_eq_single e]
        · simp only [dehomogC, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
            RingHom.id_apply, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
          rw [MvPolynomial.coeff_C_mul]
          have hmon : MvPolynomial.X (0 : Fin 2) ^ e 0 * MvPolynomial.X 1 ^ e 1 =
              MvPolynomial.monomial e2 (1 : ℂ) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
        · intro m hm hme
          simp only [dehomogC, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
            RingHom.id_apply, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
          rw [MvPolynomial.coeff_C_mul]
          have hmon : MvPolynomial.X (0 : Fin 2) ^ m 0 * MvPolynomial.X 1 ^ m 1 =
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1)) (1 : ℂ) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hmon, MvPolynomial.coeff_monomial, if_neg, mul_zero]
          intro hEq'; apply hme
          have h0 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hEq'
          have h1 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) hEq'
          simp [e2] at h0 h1
          have hm_deg := hR (MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hm_deg
          simp only [smul_eq_mul, mul_one] at hm_deg
          ext i; fin_cases i <;> simp [h0, h1] <;> omega
        · intro hnot; exact absurd he hnot
      · rw [MvPolynomial.notMem_support_iff.mp he]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp only [dehomogC, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
          RingHom.id_apply, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
        rw [MvPolynomial.coeff_C_mul]
        have hmon : MvPolynomial.X (0 : Fin 2) ^ m 0 * MvPolynomial.X 1 ^ m 1 =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1)) (1 : ℂ) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial, if_neg, mul_zero]
        intro hEq'; apply he
        have h0 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 0) hEq'
        have h1 := congr_arg (fun g : Fin 2 →₀ ℕ ↦ g 1) hEq'
        simp [e2] at h0 h1
        have hm_deg := hR (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hm_deg
        simp only [smul_eq_mul, mul_one] at hm_deg
        have hme : m = e := by ext i; fin_cases i <;> simp [h0, h1] <;> omega
        rwa [← hme]
    rw [← hde_coeff, hc]
  · by_contra hc
    have hdeg := hR hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hdeg
    simp only [smul_eq_mul, mul_one] at hdeg
    exact hsum hdeg

/-- Homogenization of a complex polynomial `g ∈ ℂ[x, y]` to degree `d`. -/
noncomputable def homogenizeCC (d : ℕ) (g : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ e ∈ g.support,
    MvPolynomial.monomial
      (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) +
        Finsupp.single 2 (d - (e 0 + e 1)))
      (g.coeff e)

lemma homogenizeCC_isHomogeneous {d : ℕ} {g : MvPolynomial (Fin 2) ℂ}
    (hg : g.totalDegree ≤ d) : (homogenizeCC d g).IsHomogeneous d := by
  unfold homogenizeCC
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hle : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    omega
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    add_zero, zero_add, smul_eq_mul, mul_one]
  omega

lemma dehomogC_homogenizeCC (d : ℕ) (g : MvPolynomial (Fin 2) ℂ) :
    dehomogC (homogenizeCC d g) = g := by
  unfold homogenizeCC
  rw [map_sum, g.as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [dehomogC, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
    Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    one_pow, mul_one]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
  congr 1; ext i; fin_cases i <;> simp

/-- Lifting affine divisibility to homogeneous divisibility when `F` is prime and `Z ∤ F`. -/
lemma dvd_homog_of_dehomogC_dvd {dF dP : ℕ} {F P : MvPolynomial (Fin 3) ℂ}
    (hF_irr : Irreducible F) (hF_hom : F.IsHomogeneous dF)
    (hP_hom : P.IsHomogeneous dP)
    (hF_notX2 : ¬ ((MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∣ F))
    (hdvd : dehomogC F ∣ dehomogC P) : F ∣ P := by
  rcases hdvd with ⟨q, hq⟩
  set N := max dP (dF + q.totalDegree)
  let Q : MvPolynomial (Fin 3) ℂ := homogenizeCC (N - dF) q
  have hQ_hom : Q.IsHomogeneous (N - dF) := homogenizeCC_isHomogeneous (by omega)
  have hLHS_hom : (MvPolynomial.X 2 ^ (N - dP) * P).IsHomogeneous N := by
    have h1 := ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow (N - dP)).mul hP_hom
    rwa [show N - dP + dP = N by omega] at h1
  have hRHS_hom : (F * Q).IsHomogeneous N := by
    have h1 := hF_hom.mul hQ_hom
    rwa [show dF + (N - dF) = N by omega] at h1
  have hde_eq : dehomogC (MvPolynomial.X 2 ^ (N - dP) * P) = dehomogC (F * Q) := by
    rw [map_mul, map_pow, show dehomogC (MvPolynomial.X 2) = 1 by simp [dehomogC],
      one_pow, one_mul, map_mul, dehomogC_homogenizeCC, hq]
  have heq : MvPolynomial.X 2 ^ (N - dP) * P = F * Q :=
    eq_of_isHomogeneous_dehomogC_eq hLHS_hom hRHS_hom hde_eq
  have hF_dvd : F ∣ MvPolynomial.X 2 ^ (N - dP) * P := ⟨Q, heq⟩
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr
  rcases hF_prime.dvd_or_dvd hF_dvd with hX2 | hP
  · exact absurd (hF_prime.dvd_of_dvd_pow hX2) hF_notX2
  · exact hP

/-! ## 3. Radial Foliation (`m' = 0`) Has No Periodic Orbits -/

/-- A saturated projective foliation of degree `m' = 0` is a radial pencil of lines and admits
no periodic orbits. -/
theorem not_isPeriodicOrbit_of_foliationDeg_zero {m : ℕ}
    (X : PlanarPolyVF) (ω : HomogOneForm 0)
    (hind : X.InducesSaturatedFoliation m 0 ω)
    {T : ℝ} {γ : ℝ → ℝ × ℝ} (hper : X.IsPeriodicOrbit T γ) : False := by
  -- Degree-1 homogeneous 1-form `ω` with `X A + Y B + Z C = 0`:
  -- `A = a₁ Y + a₂ Z`, `B = -a₁ X + b₂ Z`, `C = -a₂ X - b₂ Y`.
  set a₁ : ℂ := ω.A.coeff (Finsupp.single 1 1)
  set a₂ : ℂ := ω.A.coeff (Finsupp.single 2 1)
  set b₂ : ℂ := ω.B.coeff (Finsupp.single 2 1)
  have hcoeff1 : ∀ (P : MvPolynomial (Fin 3) ℂ), P.IsHomogeneous 1 →
      P = MvPolynomial.C (P.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
          MvPolynomial.C (P.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
          MvPolynomial.C (P.coeff (Finsupp.single 2 1)) * MvPolynomial.X 2 := by
    intro P hP
    ext e
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases hdeg : e 0 + e 1 + e 2 = 1
    · have hcases : e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 ∨ e = Finsupp.single 2 1 := by
        have : (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0) ∨ (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 0) ∨
            (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1) := by omega
        rcases this with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
        · right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
      rcases hcases with rfl | rfl | rfl
      · simp [show (Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 by
            intro h; have := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this,
          show (Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 by
            intro h; have := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this]
      · simp [show (Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 by
            intro h; have := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this,
          show (Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 by
            intro h; have := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 1) h; simp at this]
      · simp [show (Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 by
            intro h; have := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this,
          show (Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 by
            intro h; have := congr_arg (fun g : Fin 3 →₀ ℕ ↦ g 1) h; simp at this]
    · have h0 : P.coeff e = 0 := by
        by_contra hc
        have h1 := hP hc
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h1
        simp only [smul_eq_mul, mul_one] at h1
        exact hdeg h1
      rw [h0]
      have hn0 : Finsupp.single (0 : Fin 3) 1 ≠ e := fun h ↦ hdeg (by rw [← h]; simp)
      have hn1 : Finsupp.single (1 : Fin 3) 1 ≠ e := fun h ↦ hdeg (by rw [← h]; simp)
      have hn2 : Finsupp.single (2 : Fin 3) 1 ≠ e := fun h ↦ hdeg (by rw [← h]; simp)
      simp [hn0, hn1, hn2]
  have hA0 : ω.A.coeff (Finsupp.single 0 1) = 0 := by
    have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 2)) ω.euler
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul,
      MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul] at hc
    have hle0 : Finsupp.single (0 : Fin 3) 1 ≤ Finsupp.single 0 2 := by
      intro i; fin_cases i <;> simp
    have hsub0 : Finsupp.single (0 : Fin 3) 2 - Finsupp.single 0 1 = Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp
    have hn1 : ¬ (Finsupp.single (1 : Fin 3) 1 ≤ Finsupp.single 0 2) := by
      intro h; have := h 1; simp at this
    have hn2 : ¬ (Finsupp.single (2 : Fin 3) 1 ≤ Finsupp.single 0 2) := by
      intro h; have := h 2; simp at this
    simpa [hle0, hsub0, hn1, hn2] using hc
  have hB1 : ω.B.coeff (Finsupp.single 1 1) = 0 := by
    have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single 1 2)) ω.euler
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul,
      MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul] at hc
    have hle1 : Finsupp.single (1 : Fin 3) 1 ≤ Finsupp.single 1 2 := by
      intro i; fin_cases i <;> simp
    have hsub1 : Finsupp.single (1 : Fin 3) 2 - Finsupp.single 1 1 = Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp
    have hn0 : ¬ (Finsupp.single (0 : Fin 3) 1 ≤ Finsupp.single 1 2) := by
      intro h; have := h 0; simp at this
    have hn2 : ¬ (Finsupp.single (2 : Fin 3) 1 ≤ Finsupp.single 1 2) := by
      intro h; have := h 2; simp at this
    simpa [hle1, hsub1, hn0, hn2] using hc
  have hC2 : ω.C.coeff (Finsupp.single 2 1) = 0 := by
    have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single 2 2)) ω.euler
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul,
      MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul] at hc
    have hle2 : Finsupp.single (2 : Fin 3) 1 ≤ Finsupp.single 2 2 := by
      intro i; fin_cases i <;> simp
    have hsub2 : Finsupp.single (2 : Fin 3) 2 - Finsupp.single 2 1 = Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp
    have hn0 : ¬ (Finsupp.single (0 : Fin 3) 1 ≤ Finsupp.single 2 2) := by
      intro h; have := h 0; simp at this
    have hn1 : ¬ (Finsupp.single (1 : Fin 3) 1 ≤ Finsupp.single 2 2) := by
      intro h; have := h 1; simp at this
    simpa [hle2, hsub2, hn0, hn1] using hc
  have hB0 : ω.B.coeff (Finsupp.single 0 1) = -a₁ := by
    have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) ω.euler
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul,
      MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul] at hc
    have hle0 : Finsupp.single (0 : Fin 3) 1 ≤ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro i; fin_cases i <;> simp
    have hle1 : Finsupp.single (1 : Fin 3) 1 ≤ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro i; fin_cases i <;> simp
    have hn2 : ¬ (Finsupp.single (2 : Fin 3) 1 ≤ Finsupp.single 0 1 + Finsupp.single 1 1) := by
      intro h; have := h 2; simp at this
    have hs0 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 - Finsupp.single 0 1 =
        Finsupp.single 1 1 := by ext i; fin_cases i <;> simp
    have hs1 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 - Finsupp.single 1 1 =
        Finsupp.single 0 1 := by ext i; fin_cases i <;> simp
    simp only [hle0, hle1, hn2, ↓reduceIte, hs0, hs1, add_zero] at hc
    linear_combination hc
  have hC0 : ω.C.coeff (Finsupp.single 0 1) = -a₂ := by
    have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)) ω.euler
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul,
      MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul] at hc
    have hle0 : Finsupp.single (0 : Fin 3) 1 ≤ Finsupp.single 0 1 + Finsupp.single 2 1 := by
      intro i; fin_cases i <;> simp
    have hle2 : Finsupp.single (2 : Fin 3) 1 ≤ Finsupp.single 0 1 + Finsupp.single 2 1 := by
      intro i; fin_cases i <;> simp
    have hn1 : ¬ (Finsupp.single (1 : Fin 3) 1 ≤ Finsupp.single 0 1 + Finsupp.single 2 1) := by
      intro h; have := h 1; simp at this
    have hs0 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 - Finsupp.single 0 1 =
        Finsupp.single 2 1 := by ext i; fin_cases i <;> simp
    have hs2 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 - Finsupp.single 2 1 =
        Finsupp.single 0 1 := by ext i; fin_cases i <;> simp
    simp only [hle0, hle2, hn1, ↓reduceIte, hs0, hs2, add_zero] at hc
    linear_combination hc
  have hC1 : ω.C.coeff (Finsupp.single 1 1) = -b₂ := by
    have hc := congr_arg (fun q ↦ q.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)) ω.euler
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul,
      MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul] at hc
    have hle1 : Finsupp.single (1 : Fin 3) 1 ≤ Finsupp.single 1 1 + Finsupp.single 2 1 := by
      intro i; fin_cases i <;> simp
    have hle2 : Finsupp.single (2 : Fin 3) 1 ≤ Finsupp.single 1 1 + Finsupp.single 2 1 := by
      intro i; fin_cases i <;> simp
    have hn0 : ¬ (Finsupp.single (0 : Fin 3) 1 ≤ Finsupp.single 1 1 + Finsupp.single 2 1) := by
      intro h; have := h 0; simp at this
    have hs1 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1 - Finsupp.single 1 1 =
        Finsupp.single 2 1 := by ext i; fin_cases i <;> simp
    have hs2 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1 - Finsupp.single 2 1 =
        Finsupp.single 1 1 := by ext i; fin_cases i <;> simp
    simp only [hle1, hle2, hn0, ↓reduceIte, hs1, hs2, zero_add] at hc
    linear_combination hc
  have hA_eq : ω.A = MvPolynomial.C a₁ * MvPolynomial.X 1 + MvPolynomial.C a₂ * MvPolynomial.X 2 := by
    have := hcoeff1 ω.A ω.homA; rw [hA0, map_zero, zero_mul, zero_add] at this; exact this
  have hB_eq : ω.B = MvPolynomial.C (-a₁) * MvPolynomial.X 0 + MvPolynomial.C b₂ * MvPolynomial.X 2 := by
    have := hcoeff1 ω.B ω.homB; rw [hB0, hB1, map_zero, zero_mul, add_zero] at this; exact this
  have hC_eq : ω.C = MvPolynomial.C (-a₂) * MvPolynomial.X 0 + MvPolynomial.C (-b₂) * MvPolynomial.X 1 := by
    have := hcoeff1 ω.C ω.homC; rw [hC0, hC1, hC2, map_zero, zero_mul, add_zero] at this; exact this
  have hne_all : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ b₂ ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨ha1, ha2, hb2⟩
    have hA0' : ω.A = 0 := by rw [hA_eq, ha1, ha2]; simp
    have hB0' : ω.B = 0 := by rw [hB_eq, ha1, hb2]; simp
    have hC0' : ω.C = 0 := by rw [hC_eq, ha2, hb2]; simp
    have hu := hind.1 0 (by rw [hA0']) (by rw [hB0']) (by rw [hC0'])
    exact zero_ne_one (isUnit_zero_iff.mp hu)
  -- Along `γ`, `(a₁ y + a₂) P + (-a₁ x + b₂) Q = 0` (since `H * A = Q` and `H * B = -P` at `Z = 1`).
  rcases hind with ⟨_, H, _, _, hbr⟩
  have hde_rel : ∀ x y : ℝ,
      (a₁ * (y : ℂ) + a₂) * ((MvPolynomial.eval ![x, y] X.P : ℝ) : ℂ) +
      (-a₁ * (x : ℂ) + b₂) * ((MvPolynomial.eval ![x, y] X.Q : ℝ) : ℂ) = 0 := by
    intro x y
    have hHA : MvPolynomial.eval ![(x : ℂ), (y : ℂ), 1] (H * ω.A) =
        ((MvPolynomial.eval ![x, y] X.Q : ℝ) : ℂ) := by
      rcases hbr with ⟨h1, _, _⟩ | ⟨p, q, r, _, _, _, _, hQ, h1, _, _⟩
      · have he := congr_arg (MvPolynomial.eval ![(x : ℂ), (y : ℂ), 1]) h1
        simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul] at he
        rw [he, homogenizeC_eval_one]
      · have he := congr_arg (MvPolynomial.eval ![(x : ℂ), (y : ℂ), 1]) h1
        simp only [map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
          one_mul, homogenizeC_eval_one] at he
        rw [he, hQ]; simp [Complex.ofReal_add, Complex.ofReal_mul]
    have hHB : MvPolynomial.eval ![(x : ℂ), (y : ℂ), 1] (H * ω.B) =
        -((MvPolynomial.eval ![x, y] X.P : ℝ) : ℂ) := by
      rcases hbr with ⟨_, h2, _⟩ | ⟨p, q, r, _, _, _, hP, _, _, h2, _⟩
      · have he := congr_arg (MvPolynomial.eval ![(x : ℂ), (y : ℂ), 1]) h2
        simp only [map_neg, map_mul, MvPolynomial.eval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul] at he
        rw [he, homogenizeC_eval_one]
      · have he := congr_arg (MvPolynomial.eval ![(x : ℂ), (y : ℂ), 1]) h2
        simp only [map_neg, map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_zero, one_mul, homogenizeC_eval_one] at he
        rw [he, hP]; simp [Complex.ofReal_add, Complex.ofReal_mul]
    have hA_val : MvPolynomial.eval ![(x : ℂ), (y : ℂ), 1] ω.A = a₁ * (y : ℂ) + a₂ := by
      rw [hA_eq]; simp
    have hB_val : MvPolynomial.eval ![(x : ℂ), (y : ℂ), 1] ω.B = -a₁ * (x : ℂ) + b₂ := by
      rw [hB_eq]; simp
    rw [map_mul, hA_val] at hHA
    rw [map_mul, hB_val] at hHB
    linear_combination -(a₁ * (y : ℂ) + a₂) * hHB + (-a₁ * (x : ℂ) + b₂) * hHA
  -- Extract real nonzero triple `(u₁, u₂, v₂) : ℝ × ℝ × ℝ` with
  -- `(u₁ y + u₂) P + (-u₁ x + v₂) Q = 0` on `ℝ²`.
  have hex_real : ∃ u₁ u₂ v₂ : ℝ, (u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ v₂ ≠ 0) ∧
      ∀ x y : ℝ, (u₁ * y + u₂) * MvPolynomial.eval ![x, y] X.P +
        (-u₁ * x + v₂) * MvPolynomial.eval ![x, y] X.Q = 0 := by
    by_cases hre : a₁.re ≠ 0 ∨ a₂.re ≠ 0 ∨ b₂.re ≠ 0
    · refine ⟨a₁.re, a₂.re, b₂.re, hre, fun x y ↦ ?_⟩
      have := congr_arg Complex.re (hde_rel x y)
      simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
    · push Not at hre
      have him : a₁.im ≠ 0 ∨ a₂.im ≠ 0 ∨ b₂.im ≠ 0 := by
        rcases hne_all with h | h | h
        · left; intro hi; exact h (Complex.ext hre.1 hi)
        · right; left; intro hi; exact h (Complex.ext hre.2.1 hi)
        · right; right; intro hi; exact h (Complex.ext hre.2.2 hi)
      refine ⟨a₁.im, a₂.im, b₂.im, him, fun x y ↦ ?_⟩
      have := congr_arg Complex.im (hde_rel x y)
      simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using this
  obtain ⟨u₁, u₂, v₂, hne_r, hrel_r⟩ := hex_real
  -- Case 1: `u₁ = 0`. Then `u₂ x + v₂ y` is constant along `γ`, so `γ` lies on a line!
  by_cases hu1 : u₁ = 0
  · subst hu1
    have huv : u₂ ≠ 0 ∨ v₂ ≠ 0 := hne_r.resolve_left (not_not.mpr rfl)
    let L : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C u₂ * MvPolynomial.X 0 + MvPolynomial.C v₂ * MvPolynomial.X 1 -
        MvPolynomial.C (u₂ * (γ 0).1 + v₂ * (γ 0).2)
    have hL_deg : L.totalDegree = 1 := by
      apply le_antisymm
      · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
      · rcases huv with hu2 | hv2
        · have hmem : Finsupp.single (0 : Fin 2) 1 ∈ L.support := by
            rw [MvPolynomial.mem_support_iff]
            have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
            simp [L, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, MvPolynomial.coeff_C, hne0, hu2]
          have := MvPolynomial.le_totalDegree hmem
          simpa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] using this
        · have hmem : Finsupp.single (1 : Fin 2) 1 ∈ L.support := by
            rw [MvPolynomial.mem_support_iff]
            have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
            simp [L, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, MvPolynomial.coeff_C, hne0, hv2]
          have := MvPolynomial.le_totalDegree hmem
          simpa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] using this
    have hconst : ∀ t : ℝ, u₂ * (γ t).1 + v₂ * (γ t).2 = u₂ * (γ 0).1 + v₂ * (γ 0).2 := by
      have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ u₂ * (γ s).1 + v₂ * (γ s).2) 0 t := fun t ↦ by
        have h1 := ((hper.2.1 t).const_mul u₂).add ((hper.2.2.1 t).const_mul v₂)
        have h0 := hrel_r (γ t).1 (γ t).2
        simp only [zero_mul, zero_add, neg_zero] at h0
        convert h1 using 1
        dsimp [PlanarPolyVF.evalAt]
        linarith
      intro t
      exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    exact periodicOrbit_not_on_deg1 X hper hL_deg (fun t ↦ by
      simp only [L, map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, hconst t, sub_self])
  -- Case 2: `u₁ ≠ 0`. Center at `(x₀, y₀) = (v₂ / u₁, -u₂ / u₁)`; the unit radial direction is constant!
  · set x₀ : ℝ := v₂ / u₁
    set y₀ : ℝ := -(u₂ / u₁)
    have hcross : ∀ t : ℝ,
        ((γ t).2 - y₀) * (X.evalAt (γ t)).1 - ((γ t).1 - x₀) * (X.evalAt (γ t)).2 = 0 := by
      intro t
      have h0 := hrel_r (γ t).1 (γ t).2
      dsimp only [PlanarPolyVF.evalAt]
      have hmul : u₁ * (((γ t).2 - y₀) * MvPolynomial.eval ![(γ t).1, (γ t).2] X.P -
          ((γ t).1 - x₀) * MvPolynomial.eval ![(γ t).1, (γ t).2] X.Q) = 0 := by
        have hx0 : u₁ * x₀ = v₂ := mul_div_cancel₀ v₂ hu1
        have hy0 : u₁ * y₀ = -u₂ := by dsimp [y₀]; rw [mul_neg, mul_div_cancel₀ u₂ hu1]
        linear_combination h0 - MvPolynomial.eval ![(γ t).1, (γ t).2] X.P * hy0 -
          MvPolynomial.eval ![(γ t).1, (γ t).2] X.Q * hx0
      exact (mul_eq_zero.mp hmul).resolve_left hu1
    have hrad_pos : ∀ t : ℝ, 0 < ((γ t).1 - x₀) ^ 2 + ((γ t).2 - y₀) ^ 2 := by
      intro t
      by_contra hle
      have hx : (γ t).1 = x₀ := by nlinarith [sq_nonneg ((γ t).1 - x₀), sq_nonneg ((γ t).2 - y₀)]
      have hy : (γ t).2 = y₀ := by nlinarith [sq_nonneg ((γ t).1 - x₀), sq_nonneg ((γ t).2 - y₀)]
      have hP0 : MvPolynomial.eval ![x₀, y₀] X.P = 0 := by
        have hP_ev : ∀ ε : ℝ, ε ≠ 0 → MvPolynomial.eval ![x₀, y₀ + ε] X.P = 0 := by
          intro ε hε
          have h1 := hrel_r x₀ (y₀ + ε)
          have hx0' : -u₁ * x₀ + v₂ = 0 := by
            have : u₁ * x₀ = v₂ := mul_div_cancel₀ v₂ hu1; linarith
          have hy0' : u₁ * (y₀ + ε) + u₂ = u₁ * ε := by
            have : u₁ * y₀ = -u₂ := by dsimp [y₀]; rw [mul_neg, mul_div_cancel₀ u₂ hu1]
            linarith
          rw [hx0', zero_mul, add_zero, hy0'] at h1
          exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hu1 hε)
        have hcont : Continuous (fun ε : ℝ ↦ MvPolynomial.eval ![x₀, y₀ + ε] X.P) :=
          (continuous_mvPoly_eval X.P).comp (continuous_const.prodMk (continuous_const.add continuous_id))
        have htend : Filter.Tendsto (fun n : ℕ ↦ MvPolynomial.eval ![x₀, y₀ + (1 / ((n : ℝ) + 1))] X.P)
            Filter.atTop (nhds (MvPolynomial.eval ![x₀, y₀] X.P)) := by
          have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (hcont.tendsto 0).comp h0
        have hconst0 : (fun n : ℕ ↦ MvPolynomial.eval ![x₀, y₀ + (1 / ((n : ℝ) + 1))] X.P) = fun _ ↦ 0 := by
          ext n; exact hP_ev _ (by positivity)
        rw [hconst0] at htend
        exact (tendsto_nhds_unique htend tendsto_const_nhds).symm
      have hQ0 : MvPolynomial.eval ![x₀, y₀] X.Q = 0 := by
        have hQ_ev : ∀ ε : ℝ, ε ≠ 0 → MvPolynomial.eval ![x₀ + ε, y₀] X.Q = 0 := by
          intro ε hε
          have h1 := hrel_r (x₀ + ε) y₀
          have hy0' : u₁ * y₀ + u₂ = 0 := by
            have : u₁ * y₀ = -u₂ := by dsimp [y₀]; rw [mul_neg, mul_div_cancel₀ u₂ hu1]
            linarith
          have hx0' : -u₁ * (x₀ + ε) + v₂ = -(u₁ * ε) := by
            have : u₁ * x₀ = v₂ := mul_div_cancel₀ v₂ hu1; linarith
          rw [hy0', zero_mul, zero_add, hx0'] at h1
          exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (mul_ne_zero hu1 hε))
        have hcont : Continuous (fun ε : ℝ ↦ MvPolynomial.eval ![x₀ + ε, y₀] X.Q) :=
          (continuous_mvPoly_eval X.Q).comp ((continuous_const.add continuous_id).prodMk continuous_const)
        have htend : Filter.Tendsto (fun n : ℕ ↦ MvPolynomial.eval ![x₀ + (1 / ((n : ℝ) + 1)), y₀] X.Q)
            Filter.atTop (nhds (MvPolynomial.eval ![x₀, y₀] X.Q)) := by
          have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (hcont.tendsto 0).comp h0
        have hconst0 : (fun n : ℕ ↦ MvPolynomial.eval ![x₀ + (1 / ((n : ℝ) + 1)), y₀] X.Q) = fun _ ↦ 0 := by
          ext n; exact hQ_ev _ (by positivity)
        rw [hconst0] at htend
        exact (tendsto_nhds_unique htend tendsto_const_nhds).symm
      exact periodicOrbit_evalAt_ne_zero X hper t (by
        rw [Prod.ext_iff]; dsimp [PlanarPolyVF.evalAt]; rw [hx, hy]; exact ⟨hP0, hQ0⟩)
    -- Now `r(t) = √((x(t) - x₀)² + (y(t) - y₀)²) > 0`, and `((x(t) - x₀)/r(t), (y(t) - y₀)/r(t))` is constant!
    let r : ℝ → ℝ := fun t ↦ Real.sqrt (((γ t).1 - x₀) ^ 2 + ((γ t).2 - y₀) ^ 2)
    have hr_pos : ∀ t, 0 < r t := fun t ↦ Real.sqrt_pos.mpr (hrad_pos t)
    have hr_deriv : ∀ t, HasDerivAt r
        ((((γ t).1 - x₀) * (X.evalAt (γ t)).1 + ((γ t).2 - y₀) * (X.evalAt (γ t)).2) / r t) t := by
      intro t
      have hdx : HasDerivAt (fun s ↦ (γ s).1 - x₀) (X.evalAt (γ t)).1 t :=
        (hper.2.1 t).sub_const x₀
      have hdy : HasDerivAt (fun s ↦ (γ s).2 - y₀) (X.evalAt (γ t)).2 t :=
        (hper.2.2.1 t).sub_const y₀
      have hsq : HasDerivAt (fun s ↦ ((γ s).1 - x₀) ^ 2 + ((γ s).2 - y₀) ^ 2)
          (2 * ((γ t).1 - x₀) * (X.evalAt (γ t)).1 + 2 * ((γ t).2 - y₀) * (X.evalAt (γ t)).2) t := by
        convert (hdx.pow 2).add (hdy.pow 2) using 1; ring
      have hrt := hsq.sqrt (ne_of_gt (hrad_pos t))
      convert hrt using 1
      have hrne : r t ≠ 0 := ne_of_gt (hr_pos t)
      field_simp [hrne]; ring
    have hux_const : ∀ t, ((γ t).1 - x₀) / r t = ((γ 0).1 - x₀) / r 0 := by
      have hd : ∀ t, HasDerivAt (fun s ↦ ((γ s).1 - x₀) / r s) 0 t := fun t ↦ by
        have hq := ((hper.2.1 t).sub_const x₀).div (hr_deriv t) (ne_of_gt (hr_pos t))
        convert hq using 1
        have hrne : r t ≠ 0 := ne_of_gt (hr_pos t)
        have hrsq : r t ^ 2 = ((γ t).1 - x₀) ^ 2 + ((γ t).2 - y₀) ^ 2 :=
          Real.sq_sqrt (le_of_lt (hrad_pos t))
        have hcr := hcross t
        field_simp [hrne]
        nlinarith [hrsq, hcr]
      intro t
      exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    have huy_const : ∀ t, ((γ t).2 - y₀) / r t = ((γ 0).2 - y₀) / r 0 := by
      have hd : ∀ t, HasDerivAt (fun s ↦ ((γ s).2 - y₀) / r s) 0 t := fun t ↦ by
        have hq := ((hper.2.2.1 t).sub_const y₀).div (hr_deriv t) (ne_of_gt (hr_pos t))
        convert hq using 1
        have hrne : r t ≠ 0 := ne_of_gt (hr_pos t)
        have hrsq : r t ^ 2 = ((γ t).1 - x₀) ^ 2 + ((γ t).2 - y₀) ^ 2 :=
          Real.sq_sqrt (le_of_lt (hrad_pos t))
        have hcr := hcross t
        field_simp [hrne]
        nlinarith [hrsq, hcr]
      intro t
      exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    -- Therefore `((γ t).1 - x₀) * ((γ 0).2 - y₀) - ((γ t).2 - y₀) * ((γ 0).1 - x₀) = 0` for all `t`!
    set α : ℝ := (γ 0).2 - y₀
    set β : ℝ := -((γ 0).1 - x₀)
    have hαβ : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h0; push Not at h0
      have hpos := hrad_pos 0
      dsimp [α, β] at h0
      nlinarith
    let L : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C α * (MvPolynomial.X 0 - MvPolynomial.C x₀) +
        MvPolynomial.C β * (MvPolynomial.X 1 - MvPolynomial.C y₀)
    have hL_deg : L.totalDegree = 1 := by
      have hL_eq : L = MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 -
          MvPolynomial.C (α * x₀ + β * y₀) := by simp [L]; ring
      rw [hL_eq]
      apply le_antisymm
      · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
      · rcases hαβ with hα | hβ
        · have hmem : Finsupp.single (0 : Fin 2) 1 ∈
              (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 -
                MvPolynomial.C (α * x₀ + β * y₀)).support := by
            rw [MvPolynomial.mem_support_iff]
            have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
            simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, MvPolynomial.coeff_C, hne0, hα]
          have := MvPolynomial.le_totalDegree hmem
          simpa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] using this
        · have hmem : Finsupp.single (1 : Fin 2) 1 ∈
              (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 -
                MvPolynomial.C (α * x₀ + β * y₀)).support := by
            rw [MvPolynomial.mem_support_iff]
            have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
            simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, MvPolynomial.coeff_C, hne0, hβ]
          have := MvPolynomial.le_totalDegree hmem
          simpa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] using this
    exact periodicOrbit_not_on_deg1 X hper hL_deg (fun t ↦ by
      simp only [L, map_add, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx := hux_const t
      have hy := huy_const t
      have hrt : r t ≠ 0 := ne_of_gt (hr_pos t)
      have hr0 : r 0 ≠ 0 := ne_of_gt (hr_pos 0)
      have h1 : ((γ t).1 - x₀) * r 0 = ((γ 0).1 - x₀) * r t := by
        have := congr_arg (fun z ↦ z * (r t * r 0)) hx; field_simp [hrt, hr0] at this; linarith
      have h2 : ((γ t).2 - y₀) * r 0 = ((γ 0).2 - y₀) * r t := by
        have := congr_arg (fun z ↦ z * (r t * r 0)) hy; field_simp [hrt, hr0] at this; linarith
      have h3 : (α * ((γ t).1 - x₀) + β * ((γ t).2 - y₀)) * r 0 = 0 := by
        dsimp [α, β]; linear_combination ((γ 0).2 - y₀) * h1 - ((γ 0).1 - x₀) * h2
      exact (mul_eq_zero.mp h3).resolve_right hr0)


end LogarithmicRigidity
