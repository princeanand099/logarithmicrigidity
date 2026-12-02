/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section3CarnicerFull

/-!
# Section 3: Carnicer's Global Degree Bound (`deg F ≤ m + 2`) — Zero Custom Axioms

This module proves Carnicer's global degree bound (Proposition 2.2 / Carnicer 1994 Main Theorem)
directly from `constant_residue_of_nonDicritical` (`Section3CarnicerFull`), with **zero**
custom axioms:

- `carnicer_degree_bound`: if `ω : HomogOneForm m` is saturated and `F ∈ ℂ[X, Y, Z]` is a
  reduced non-dicritical `ω`-invariant homogeneous curve of degree `d`, then `d ≤ m + 2`.

## Proof Idea
Suppose `d ≥ m + 3` and set `r = d - (m + 2) ≥ 1`. Pick an irreducible homogeneous factor
`F₁` of `F = F₁ * H` and a smooth point `p ∈ {F₁ = 0} \ ({H = 0} ∪ Sing(F₁))`. Choose a
nonzero linear form `L` vanishing at `p` with `¬ (F₁ ∣ L)`, and form `ω' = L^r • ω : HomogOneForm (m + r)`.
Since multiplying a local foliation germ by a linear factor `l^r` adds at most one formal
separatrix ideal (`Ideal.span {l}`), `ω'` is still non-dicritical along `F`, which now has
degree `d = (m + r) + 2`. Applying `constant_residue_of_nonDicritical` to `ω'` yields
`lam ∈ ℂ` such that `F₁ ∣ (L^r * ω.comp s - C lam * H * ∂_s F₁)` for all `s`. Evaluating at
`p` forces `lam = 0`, so `F₁ ∣ L^r * ω.comp s`, hence `F₁ ∣ ω.comp s` for all `s`,
contradicting saturation of `ω`.
-/

namespace LogarithmicRigidity

open MvPowerSeries

private lemma mvPolyToPowerSeries_add'' (p q : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPowerSeries (p + q) = mvPolyToPowerSeries p + mvPolyToPowerSeries q := by
  ext e; change (p + q).coeff e = p.coeff e + q.coeff e; exact MvPolynomial.coeff_add e p q

private lemma mvPolyToPowerSeries_C'' (c : ℂ) :
    mvPolyToPowerSeries (MvPolynomial.C c) = MvPowerSeries.C c := by
  ext e; change (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff e = (MvPowerSeries.C c).coeff e
  simp [MvPolynomial.coeff_C, MvPowerSeries.coeff_C, eq_comm]

private lemma mvPolyToPowerSeries_X'' (i : Fin 2) :
    mvPolyToPowerSeries (MvPolynomial.X i) = MvPowerSeries.X i := by
  ext e; change (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ).coeff e = _
  simp [MvPolynomial.X, MvPowerSeries.X, MvPolynomial.coeff_monomial,
    MvPowerSeries.coeff_monomial, eq_comm]

private lemma mvPolyToPowerSeries_mul'' (p q : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPowerSeries (p * q) = mvPolyToPowerSeries p * mvPolyToPowerSeries q := by
  ext e
  change (p * q).coeff e = _
  rw [MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
  rfl

private lemma mvPolyToPowerSeries_pow'' (p : MvPolynomial (Fin 2) ℂ) (n : ℕ) :
    mvPolyToPowerSeries (p ^ n) = (mvPolyToPowerSeries p) ^ n := by
  induction n with
  | zero =>
    ext e
    change (1 : MvPolynomial (Fin 2) ℂ).coeff e = (1 : MvPowerSeries (Fin 2) ℂ).coeff e
    simp [MvPolynomial.coeff_one, MvPowerSeries.coeff_one, eq_comm]
  | succ n ih =>
    rw [pow_succ, pow_succ, mvPolyToPowerSeries_mul'', ih]

private lemma isUnit_mvPoly_iff_C {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℂ} :
    IsUnit p ↔ ∃ c : ℂ, c ≠ 0 ∧ p = MvPolynomial.C c := by
  constructor
  · intro hu
    rcases hu with ⟨u, rfl⟩
    have hmul : (u : MvPolynomial σ ℂ) * (↑(u⁻¹) : MvPolynomial σ ℂ) = 1 := u.mul_inv
    have h1 : (u : MvPolynomial σ ℂ) ≠ 0 := u.ne_zero
    have h2 : (↑(u⁻¹) : MvPolynomial σ ℂ) ≠ 0 := u⁻¹.ne_zero
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain h1 h2
    rw [hmul, MvPolynomial.totalDegree_one] at hdeg
    have hd0 : (u : MvPolynomial σ ℂ).totalDegree = 0 := by omega
    have heq : (u : MvPolynomial σ ℂ) = MvPolynomial.C ((u : MvPolynomial σ ℂ).coeff 0) := by
      ext e
      by_cases he : e = 0
      · subst he; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
        by_contra hc
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
        rw [hd0] at hle
        apply he; ext i
        by_contra hi
        have hpos : 0 < e.sum (fun _ n ↦ n) :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
            (Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hi))
        omega
    refine ⟨(u : MvPolynomial σ ℂ).coeff 0, fun h0 ↦ h1 (by rw [heq, h0, map_zero]), heq⟩
  · rintro ⟨c, hc, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private lemma isHomogeneous_zero_eq_C {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous 0) :
    P = MvPolynomial.C (P.coeff 0) := by
  ext e
  by_cases he : e = 0
  · subst he; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
    by_contra hc
    have h1 := hP hc
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
    simp only [Fin.sum_univ_three, Pi.one_apply, smul_eq_mul, mul_one] at h1
    exact he (by ext i; fin_cases i <;> simp <;> omega)

/-- Every factor of a homogeneous polynomial in `ℂ[X, Y, Z]` is homogeneous. -/
private lemma isHomogeneous_of_mul_homog {d : ℕ} {A B : MvPolynomial (Fin 3) ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : (A * B).IsHomogeneous d) :
    ∃ a b : ℕ, A.IsHomogeneous a ∧ B.IsHomogeneous b ∧ a + b = d := by
  obtain ⟨a, hAa⟩ := isHomogeneous_of_dvd_homogeneous hAB (mul_ne_zero hA hB) ⟨B, rfl⟩
  obtain ⟨b, hBb⟩ := isHomogeneous_of_dvd_homogeneous hAB (mul_ne_zero hA hB) ⟨A, mul_comm A B⟩
  exact ⟨a, b, hAa, hBb, (hAa.mul hBb).inj_right hAB (mul_ne_zero hA hB)⟩

/-- Any nonzero polynomial `P ∈ ℂ[x, y]` has a nonvanishing point `(a, b) ≠ (0, 0)`. -/
private lemma exists_ne_zero_eval_mv2 {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ MvPolynomial.eval ![a, b] P ≠ 0 := by
  classical
  let toY : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun i : Fin 2 ↦ if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)
  have htoY_ne : toY P ≠ 0 := by
    intro h0; apply hP
    have hback : ∀ Q : MvPolynomial (Fin 2) ℂ,
        Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
          (MvPolynomial.X 1) (toY Q) = Q := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C r => simp [toY]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [toY]
    have h1 := congr_arg
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ))
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) h0
    exact (hback P).symm.trans (by simpa using h1)
  have hex_k : ∃ k, (toY P).coeff k ≠ 0 := by
    by_contra hall; push Not at hall
    apply htoY_ne; apply Polynomial.ext; intro k; exact hall k
  obtain ⟨k, hk⟩ := hex_k
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) ((toY P).coeff k).roots.toFinset)
  have ha0 : a ≠ 0 := fun h ↦ ha (by rw [h]; exact Finset.mem_insert_self (0 : ℂ) _)
  have hka : ((toY P).coeff k).eval a ≠ 0 := fun h0 ↦
    ha (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hk).mpr h0)))
  let py : Polynomial ℂ := (toY P).map (Polynomial.evalRingHom a)
  have hpy_ne : py ≠ 0 := fun h0 ↦
    hka (by simpa [py, Polynomial.coeff_map] using congr_arg (fun q : Polynomial ℂ ↦ q.coeff k) h0)
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset py.roots.toFinset
  have hpyb : py.eval b ≠ 0 := fun h0 ↦
    hb (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpy_ne).mpr h0))
  have heval_all : ∀ Q : MvPolynomial (Fin 2) ℂ,
      ((toY Q).map (Polynomial.evalRingHom a)).eval b = MvPolynomial.eval ![a, b] Q := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C r => simp [toY]
    | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
      fin_cases i <;> simp [toY]
  have heval : py.eval b = MvPolynomial.eval ![a, b] P := heval_all P
  exact ⟨a, b, Or.inl ha0, heval ▸ hpyb⟩

set_option maxHeartbeats 800000 in
-- Large self-contained projective Nullstellensatz helper over ℂ[X, Y, Z].
/-- Given an irreducible homogeneous `F₁ ∈ ℂ[X, Y, Z]` of degree `d₁ ≥ 1` and a homogeneous
`G ∈ ℂ[X, Y, Z]` of degree `dG` not divisible by `F₁`, there exists a projective point
`p ∈ ℂ³ \ {0}` with `F₁(p) = 0` and `G(p) ≠ 0`. -/
private lemma exists_proj_point_zero_ne_zero' {d₁ dG : ℕ} {F₁ G : MvPolynomial (Fin 3) ℂ}
    (hF₁_hom : F₁.IsHomogeneous d₁) (hd₁ : 0 < d₁) (hF₁_irr : Irreducible F₁)
    (hG_hom : G.IsHomogeneous dG) (hnot_dvd : ¬ (F₁ ∣ G)) :
    ∃ p : Fin 3 → ℂ, p ≠ 0 ∧ MvPolynomial.eval p F₁ = 0 ∧ MvPolynomial.eval p G ≠ 0 := by
  classical
  by_cases hX2 : MvPolynomial.X 2 ∣ F₁
  · rcases hX2 with ⟨u, hu⟩
    have hu_unit : IsUnit u := by
      rcases hF₁_irr.isUnit_or_isUnit hu with hX | hU
      · exact absurd hX (prime_mvPoly_X (2 : Fin 3)).not_isUnit
      · exact hU
    have hnot_X2_G : ¬ (MvPolynomial.X 2 ∣ G) := fun ⟨q, hq⟩ ↦ by
      rcases hu_unit with ⟨u', rfl⟩
      exact hnot_dvd ⟨↑(u'⁻¹) * q, by
        rw [hu, hq, mul_assoc, ← mul_assoc (u' : MvPolynomial (Fin 3) ℂ), Units.mul_inv, one_mul]⟩
    let g₀ : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℂ)]) G
    have hg₀_ne : g₀ ≠ 0 := by
      intro h0
      apply hnot_X2_G
      have he2 : ∀ e ∈ G.support, 1 ≤ e 2 := by
        intro e he; by_contra hlt
        have he20 : e 2 = 0 := by omega
        let e2 : Fin 2 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)
        have hc := congr_arg (fun q ↦ q.coeff e2) h0
        dsimp only [g₀] at hc; rw [show (0 : MvPolynomial (Fin 2) ℂ).coeff e2 = 0 from rfl, G.as_sum, map_sum, MvPolynomial.coeff_sum] at hc
        rw [Finset.sum_eq_single e] at hc
        · simp only [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one,
            he20, pow_zero, mul_one, MvPolynomial.algebraMap_eq, ← mul_assoc] at hc
          have hmon : MvPolynomial.C (G.coeff e) * MvPolynomial.X 0 ^ e 0 *
              MvPolynomial.X 1 ^ e 1 = MvPolynomial.monomial e2 (G.coeff e) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_two]; simp [e2, mul_assoc]
          rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl] at hc
          exact MvPolynomial.mem_support_iff.mp he hc
        · intro m hm hne
          simp only [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one,
            MvPolynomial.algebraMap_eq]
          by_cases hm2 : m 2 = 0
          · rw [hm2, pow_zero, mul_one, ← mul_assoc]
            let m2 : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)
            have hmon : MvPolynomial.C (G.coeff m) * MvPolynomial.X 0 ^ m 0 *
                MvPolynomial.X 1 ^ m 1 = MvPolynomial.monomial m2 (G.coeff m) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                Fin.prod_univ_two]; simp [m2, mul_assoc]
            rw [hmon, MvPolynomial.coeff_monomial, if_neg]
            intro heq; apply hne; ext i; fin_cases i
            · simpa [m2, e2] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
            · simpa [m2, e2] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
            · simp [hm2, he20]
          · rw [zero_pow hm2, mul_zero, mul_zero]; rfl
        · intro hnot; exact absurd he hnot
      refine ⟨∑ e ∈ G.support, MvPolynomial.monomial (e - Finsupp.single 2 1) (G.coeff e), ?_⟩
      conv_lhs => rw [G.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have h1 := he2 e he
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        show Finsupp.single (2 : Fin 3) 1 + (e - Finsupp.single 2 1) = e by
          ext i; fin_cases i <;> simp <;> omega]
    obtain ⟨a, b, hab, hgb⟩ := exists_ne_zero_eval_mv2 hg₀_ne
    refine ⟨![a, b, 0], fun h0 ↦ hab.elim (fun h ↦ h (congr_fun h0 0)) (fun h ↦ h (congr_fun h0 1)), ?_, ?_⟩
    · rw [hu, map_mul, MvPolynomial.eval_X]; simp
    · have hev : MvPolynomial.eval ![a, b, 0] G = MvPolynomial.eval ![a, b] g₀ := by
        have haux : ∀ P : MvPolynomial (Fin 3) ℂ,
            MvPolynomial.eval ![a, b, 0] P =
              MvPolynomial.eval ![a, b] (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℂ)] P) := fun P ↦ by
          induction P using MvPolynomial.induction_on with
          | C r => simp
          | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
          | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; fin_cases i <;> simp
        exact haux G
      rwa [hev]
  · let dehom : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1, (1 : MvPolynomial (Fin 2) ℂ)])
    let f₁ : MvPolynomial (Fin 2) ℂ := dehom F₁
    let g : MvPolynomial (Fin 2) ℂ := dehom G
    have hdehom_eval : ∀ (P : MvPolynomial (Fin 3) ℂ) (a b : ℂ),
        MvPolynomial.eval ![a, b, 1] P = MvPolynomial.eval ![a, b] (dehom P) := by
      intro P a b
      induction P using MvPolynomial.induction_on with
      | C r => simp [dehom]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => fin_cases i <;> simp [dehom, hp]
    let homogZ3 : ℕ → MvPolynomial (Fin 2) ℂ → MvPolynomial (Fin 3) ℂ := fun d h ↦
      ∑ e ∈ h.support, MvPolynomial.monomial
        (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (d - (e 0 + e 1)))
        (h.coeff e)
    have hdehom_homog : ∀ (d : ℕ) (h : MvPolynomial (Fin 2) ℂ), dehom (homogZ3 d h) = h := by
      intro d h
      dsimp only [homogZ3]; rw [map_sum]; conv_rhs => rw [h.as_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [dehom]; rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp [MvPolynomial.algebraMap_eq, mul_assoc]
    have hhomog_dehom : ∀ (k : ℕ) (P : MvPolynomial (Fin 3) ℂ), P.IsHomogeneous k →
        homogZ3 k (dehom P) = P := by
      intro k P hP
      have hdehom_coeff : ∀ e : Fin 2 →₀ ℕ, (dehom P).coeff e =
          if e 0 + e 1 ≤ k then P.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (k - (e 0 + e 1))) else 0 := by
        intro e
        conv_lhs => rw [P.as_sum]
        rw [map_sum, MvPolynomial.coeff_sum]
        split_ifs with hle
        · set m₀ : Fin 3 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (k - (e 0 + e 1))
          by_cases hm₀ : m₀ ∈ P.support
          · rw [Finset.sum_eq_single m₀]
            · dsimp only [dehom]; rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one,
                one_pow, mul_one, MvPolynomial.algebraMap_eq, ← mul_assoc]
              have hmon : MvPolynomial.C (P.coeff m₀) * MvPolynomial.X 0 ^ m₀ 0 * MvPolynomial.X 1 ^ m₀ 1 =
                  MvPolynomial.monomial e (P.coeff m₀) := by
                rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
                simp [m₀, mul_assoc]
              rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
            · intro m hm hne
              have hm_sum : m 0 + m 1 + m 2 = k := by
                have := hP (MvPolynomial.mem_support_iff.mp hm)
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this; simpa [Fin.sum_univ_three] using this
              dsimp only [dehom]; rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one,
                one_pow, mul_one, MvPolynomial.algebraMap_eq, ← mul_assoc]
              let m2 : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)
              have hmon : MvPolynomial.C (P.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 =
                  MvPolynomial.monomial m2 (P.coeff m) := by
                rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
                simp [m2, mul_assoc]
              rw [hmon, MvPolynomial.coeff_monomial, if_neg]
              intro heq; apply hne; ext i; fin_cases i
              · simpa [m₀, m2] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
              · simpa [m₀, m2] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
              · have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
                have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
                simp [m2] at h0 h1; simp [m₀]; omega
            · intro hnot; exact absurd hm₀ hnot
          · rw [MvPolynomial.notMem_support_iff.mp hm₀]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm_sum : m 0 + m 1 + m 2 = k := by
              have := hP (MvPolynomial.mem_support_iff.mp hm)
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this; simpa [Fin.sum_univ_three] using this
            dsimp only [dehom]; rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one,
              one_pow, mul_one, MvPolynomial.algebraMap_eq, ← mul_assoc]
            let m2 : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)
            have hmon : MvPolynomial.C (P.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 =
                MvPolynomial.monomial m2 (P.coeff m) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
              simp [m2, mul_assoc]
            rw [hmon, MvPolynomial.coeff_monomial, if_neg]
            intro heq; apply hm₀
            have heq' : m = m₀ := by
              ext i; fin_cases i
              · simpa [m₀, m2] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
              · simpa [m₀, m2] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
              · have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
                have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
                simp [m2] at h0 h1; simp [m₀]; omega
            rwa [← heq']
        · refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm_sum : m 0 + m 1 + m 2 = k := by
            have := hP (MvPolynomial.mem_support_iff.mp hm)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this; simpa [Fin.sum_univ_three] using this
          dsimp only [dehom]; rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one,
            one_pow, mul_one, MvPolynomial.algebraMap_eq, ← mul_assoc]
          let m2 : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)
          have hmon : MvPolynomial.C (P.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 =
              MvPolynomial.monomial m2 (P.coeff m) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
            simp [m2, mul_assoc]
          rw [hmon, MvPolynomial.coeff_monomial, if_neg]
          intro heq
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
          have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
          simp [m2] at h0 h1; omega
      ext m
      dsimp only [homogZ3]; rw [MvPolynomial.coeff_sum]
      by_cases hm : m ∈ P.support
      · have hm_sum : m 0 + m 1 + m 2 = k := by
          have := hP (MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this; simpa [Fin.sum_univ_three] using this
        let m2 : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)
        have hm2_mem : m2 ∈ (dehom P).support := by
          rw [MvPolynomial.mem_support_iff, hdehom_coeff, if_pos (by simp [m2]; omega)]
          have heqm : Finsupp.single (0 : Fin 3) (m2 0) + Finsupp.single 1 (m2 1) + Finsupp.single 2 (k - (m2 0 + m2 1)) = m := by
            ext i; fin_cases i <;> simp [m2] <;> omega
          rw [heqm]; exact MvPolynomial.mem_support_iff.mp hm
        rw [Finset.sum_eq_single m2]
        · have heqm : Finsupp.single (0 : Fin 3) (m2 0) + Finsupp.single 1 (m2 1) + Finsupp.single 2 (k - (m2 0 + m2 1)) = m := by
            ext i; fin_cases i <;> simp [m2] <;> omega
          rw [MvPolynomial.coeff_monomial, if_pos heqm, hdehom_coeff, if_pos (by simp [m2]; omega), heqm]
        · intro e _ hne
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq; apply hne; ext i; fin_cases i
          · simpa [m2] using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
          · simpa [m2] using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq
        · intro hnot; exact absurd hm2_mem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with heq
        · rw [hdehom_coeff]
          split_ifs with hle
          · rw [heq]; exact MvPolynomial.notMem_support_iff.mp hm
          · rfl
        · rfl
    have hhomog_mul : ∀ (a b : ℕ) (p q : MvPolynomial (Fin 2) ℂ),
        p.totalDegree ≤ a → q.totalDegree ≤ b →
        homogZ3 (a + b) (p * q) = homogZ3 a p * homogZ3 b q := by
      intro a b p q hp hq
      have hp_hom : (homogZ3 a p).IsHomogeneous a := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
        have hle : e 0 + e 1 ≤ a := by
          have := le_trans (MvPolynomial.le_totalDegree he) hp
          rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
        refine MvPolynomial.isHomogeneous_monomial _ ?_
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp [Fin.sum_univ_three]; omega
      have hq_hom : (homogZ3 b q).IsHomogeneous b := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
        have hle : e 0 + e 1 ≤ b := by
          have := le_trans (MvPolynomial.le_totalDegree he) hq
          rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
        refine MvPolynomial.isHomogeneous_monomial _ ?_
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp [Fin.sum_univ_three]; omega
      rw [← hhomog_dehom (a + b) (homogZ3 a p * homogZ3 b q) (hp_hom.mul hq_hom),
        map_mul, hdehom_homog, hdehom_homog]
    have hhomog_X2 : ∀ (da db : ℕ) (h : MvPolynomial (Fin 2) ℂ),
        h.totalDegree ≤ da → da ≤ db →
        homogZ3 db h = MvPolynomial.X 2 ^ (db - da) * homogZ3 da h := by
      intro da db h hh hle
      dsimp only [homogZ3]
      rw [MvPolynomial.X_pow_eq_monomial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_le : e 0 + e 1 ≤ da := by
        have := le_trans (MvPolynomial.le_totalDegree he) hh
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
      refine congr_arg (fun d ↦ MvPolynomial.monomial d (h.coeff e)) ?_
      ext i; fin_cases i <;> simp <;> omega
    have hdehom_deg : ∀ (k : ℕ) (P : MvPolynomial (Fin 3) ℂ), P.IsHomogeneous k → (dehom P).totalDegree ≤ k := by
      intro k P hP
      rw [P.as_sum, map_sum]
      refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) (Finset.sup_le fun e he ↦ ?_)
      have he_sum : e 0 + e 1 + e 2 = k := by
        have := hP (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this; simpa [Fin.sum_univ_three] using this
      dsimp only [dehom]; rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Matrix.cons_val_fin_one, one_pow, mul_one, MvPolynomial.algebraMap_eq,
        ← mul_assoc]
      have h0 : (MvPolynomial.C (P.coeff e) * MvPolynomial.X 0 ^ e 0 : MvPolynomial (Fin 2) ℂ).totalDegree ≤ e 0 := by
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
      have h1 : (MvPolynomial.X 1 ^ e 1 : MvPolynomial (Fin 2) ℂ).totalDegree ≤ e 1 :=
        le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    have hf₁_deg : f₁.totalDegree = d₁ := by
      have hle_deg : f₁.totalDegree ≤ d₁ := hdehom_deg d₁ F₁ hF₁_hom
      apply le_antisymm hle_deg
      by_contra hlt; push Not at hlt
      have hF₁_eq : F₁ = MvPolynomial.X 2 ^ (d₁ - f₁.totalDegree) * homogZ3 f₁.totalDegree f₁ := by
        rw [← hhomog_X2 f₁.totalDegree d₁ f₁ (le_refl _) hle_deg, hhomog_dehom d₁ F₁ hF₁_hom]
      have hpos : 1 ≤ d₁ - f₁.totalDegree := by omega
      exact hX2 ⟨MvPolynomial.X 2 ^ (d₁ - f₁.totalDegree - 1) * homogZ3 f₁.totalDegree f₁, by
        rw [hF₁_eq, ← mul_assoc, ← pow_succ', show d₁ - f₁.totalDegree - 1 + 1 = d₁ - f₁.totalDegree by omega]⟩
    have hf₁_irr : Irreducible f₁ := by
      refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
      · rcases isUnit_mvPoly_iff_C.mp hu with ⟨c, _, hc⟩
        rw [hc, MvPolynomial.totalDegree_C] at hf₁_deg; omega
      · have ha_ne : a ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul] at hab; rw [hab, MvPolynomial.totalDegree_zero] at hf₁_deg; omega
        have hb_ne : b ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hab; rw [hab, MvPolynomial.totalDegree_zero] at hf₁_deg; omega
        have hle : d₁ ≤ a.totalDegree + b.totalDegree := by
          rw [← hf₁_deg, hab]; exact MvPolynomial.totalDegree_mul a b
        have hF₁_fac : MvPolynomial.X 2 ^ (a.totalDegree + b.totalDegree - d₁) * F₁ =
            homogZ3 a.totalDegree a * homogZ3 b.totalDegree b := by
          rw [← hhomog_mul a.totalDegree b.totalDegree a b (le_refl _) (le_refl _), ← hab,
            hhomog_X2 d₁ (a.totalDegree + b.totalDegree) f₁ (le_of_eq hf₁_deg) hle,
            hhomog_dehom d₁ F₁ hF₁_hom]
        have hF₁_prime : Prime F₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF₁_irr
        have hdvd : F₁ ∣ homogZ3 a.totalDegree a * homogZ3 b.totalDegree b :=
          ⟨MvPolynomial.X 2 ^ (a.totalDegree + b.totalDegree - d₁), by rw [← hF₁_fac]; ring⟩
        rcases hF₁_prime.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
        · right
          have h1 := congr_arg dehom hq
          rw [hdehom_homog, map_mul] at h1
          have h2 : a * 1 = a * (b * dehom q) := by rw [mul_one, ← mul_assoc, ← hab]; exact h1
          exact isUnit_iff_exists_inv.mpr ⟨dehom q, (mul_left_cancel₀ ha_ne h2).symm⟩
        · left
          have h1 := congr_arg dehom hq
          rw [hdehom_homog, map_mul] at h1
          have h2 : b * 1 = b * (a * dehom q) := by rw [mul_one, ← mul_assoc, mul_comm b a, ← hab]; exact h1
          exact isUnit_iff_exists_inv.mpr ⟨dehom q, (mul_left_cancel₀ hb_ne h2).symm⟩
    have hnot_f₁_g : ¬ (f₁ ∣ g) := by
      rintro ⟨q, hq⟩
      have hG_deg_le : g.totalDegree ≤ dG := hdehom_deg dG G hG_hom
      have hF₁_prime : Prime F₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF₁_irr
      have hnot_F₁_X2 : ¬ (F₁ ∣ MvPolynomial.X 2) := fun ⟨u, hu⟩ ↦ by
        have hX2_irr : Irreducible (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) :=
          (prime_mvPoly_X (2 : Fin 3)).irreducible
        rcases hX2_irr.isUnit_or_isUnit hu with hF1_u | hu_u
        · exact hF₁_irr.not_isUnit hF1_u
        · rcases hu_u with ⟨u', rfl⟩; exact hX2 ⟨↑(u'⁻¹), by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
      set M := max dG (d₁ + q.totalDegree)
      have hG_hom_eq : MvPolynomial.X 2 ^ (M - dG) * G =
          MvPolynomial.X 2 ^ (M - (d₁ + q.totalDegree)) * (F₁ * homogZ3 q.totalDegree q) := by
        rw [← hhomog_dehom dG G hG_hom, ← hhomog_X2 dG M g hG_deg_le (le_max_left _ _),
          ← hhomog_dehom d₁ F₁ hF₁_hom, ← hhomog_mul d₁ q.totalDegree f₁ q (le_of_eq hf₁_deg) (le_refl _),
          ← hq, ← hhomog_X2 (d₁ + q.totalDegree) M g (by rw [hq]; exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)) (le_max_right _ _)]
      have hF₁_dvd : F₁ ∣ MvPolynomial.X 2 ^ (M - dG) * G :=
        ⟨MvPolynomial.X 2 ^ (M - (d₁ + q.totalDegree)) * homogZ3 q.totalDegree q, by rw [hG_hom_eq]; ring⟩
      exact hnot_dvd ((hF₁_prime.dvd_or_dvd hF₁_dvd).resolve_left fun h ↦
        hnot_F₁_X2 (hF₁_prime.dvd_of_dvd_pow h))
    let toY : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        (fun i : Fin 2 ↦ if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)
    have htoY_eval : ∀ (P : MvPolynomial (Fin 2) ℂ) (a b : ℂ),
        ((toY P).map (Polynomial.evalRingHom a)).eval b = MvPolynomial.eval ![a, b] P := by
      intro P a b
      induction P using MvPolynomial.induction_on with
      | C r => simp [toY]
      | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
        fin_cases i <;> simp [toY]
    by_cases hfy : 1 ≤ (toY f₁).natDegree
    · have hg_ne : g ≠ 0 := fun h0 ↦ hnot_f₁_g (h0 ▸ dvd_zero f₁)
      have hcop_fg : ∀ q : MvPolynomial (Fin 2) ℂ, q ∣ f₁ → q ∣ g → IsUnit q := by
        intro q hqf hqg
        rcases hqf with ⟨r, hr⟩
        rcases hf₁_irr.isUnit_or_isUnit hr with hqu | hru
        · exact hqu
        · exfalso; apply hnot_f₁_g
          rcases hru with ⟨u, rfl⟩
          rcases hqg with ⟨s, hs⟩
          exact ⟨↑(u⁻¹) * s, by
            rw [hr, hs, mul_assoc, ← mul_assoc (u : MvPolynomial (Fin 2) ℂ), Units.mul_inv, one_mul]⟩
      obtain ⟨u, v, h, hh_ne, huv⟩ := exists_univariate_X0_comb_of_coprime hf₁_irr.ne_zero hg_ne hcop_fg
      have hlc_ne : (toY f₁).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hfy; omega)
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (h.roots.toFinset ∪ (toY f₁).leadingCoeff.roots.toFinset)
      have hha : h.eval a ≠ 0 := fun h0 ↦
        ha (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hh_ne).mpr h0)))
      have hlca : (toY f₁).leadingCoeff.eval a ≠ 0 := fun h0 ↦
        ha (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlc_ne).mpr h0)))
      let py : Polynomial ℂ := (toY f₁).map (Polynomial.evalRingHom a)
      have hpy_deg : py.natDegree = (toY f₁).natDegree := by
        apply le_antisymm Polynomial.natDegree_map_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map]; exact hlca
      have hpy_ne : py ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hpy_deg; omega
      have hpy_deg_ne : py.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hpy_ne, hpy_deg]; exact_mod_cast (by omega : (toY f₁).natDegree ≠ 0)
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_root py hpy_deg_ne
      have hf₁_ab : MvPolynomial.eval ![a, b] f₁ = 0 := by rwa [← htoY_eval]
      have hg_ab : MvPolynomial.eval ![a, b] g ≠ 0 := by
        intro hg0
        have hev := congr_arg (MvPolynomial.eval ![a, b]) huv
        simp only [map_add, map_mul, hf₁_ab, hg0, mul_zero, add_zero] at hev
        have hh_ev : ∀ q : Polynomial ℂ,
            MvPolynomial.eval ![a, b] (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) q) =
            q.eval a := fun q ↦ by
          induction q using Polynomial.induction_on' with
          | add p r hp hr => simp [map_add, Polynomial.eval_add, hp, hr]
          | monomial n c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        rw [hh_ev h] at hev
        exact hha hev.symm
      refine ⟨![a, b, 1], fun h0 ↦ one_ne_zero (congr_fun h0 2), ?_, ?_⟩
      · rw [hdehom_eval]; exact hf₁_ab
      · rw [hdehom_eval]; exact hg_ab
    · -- `f₁` has `y`-degree `0`, so `f₁ = fx(x)` is univariate in `x` of degree `d₁ ≥ 1`!
      have hf_x : (toY f₁) = Polynomial.C ((toY f₁).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      set fx : Polynomial ℂ := (toY f₁).coeff 0
      have hf₁_eq : f₁ = Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) fx := by
        have hback : ∀ Q : MvPolynomial (Fin 2) ℂ,
            Polynomial.eval₂RingHom
              (Polynomial.eval₂RingHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ))
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) (toY Q) = Q := fun Q ↦ by
          induction Q using MvPolynomial.induction_on with
          | C r => simp [toY]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p i hp =>
            rw [map_mul, map_mul, hp]
            fin_cases i <;> simp [toY]
        have h1 := congr_arg (Polynomial.eval₂RingHom
          (Polynomial.eval₂RingHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ))
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) hf_x
        rw [hback, Polynomial.eval₂RingHom_apply, Polynomial.eval₂_C] at h1
        rw [h1]; rfl
      have hfx_deg_pos : 1 ≤ fx.natDegree := by
        by_contra h0
        have hfx0 : fx = Polynomial.C (fx.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        rw [hfx0, Polynomial.aeval_C] at hf₁_eq
        rw [hf₁_eq, MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C] at hf₁_deg
        omega
      have hfx_ne : fx ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hfx_deg_pos; omega
      have hfx_deg_ne : fx.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hfx_ne]; exact_mod_cast (by omega : fx.natDegree ≠ 0)
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root fx hfx_deg_ne
      -- Since `fx` is irreducible (as `f₁` is irreducible), `fx = C c * (X - C a)`!
      -- Wait: `X - C a ∣ fx`, so `MvPolynomial.X 0 - MvPolynomial.C a ∣ f₁`, hence `f₁` is associated
      -- to `X 0 - C a`! Since `¬ (f₁ ∣ g)`, `g(a, y) ≠ 0`!
      have hlin_dvd : MvPolynomial.X 0 - MvPolynomial.C a ∣ f₁ := by
        rcases Polynomial.dvd_iff_isRoot.mpr ha with ⟨q, hq⟩
        refine ⟨Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) q, ?_⟩
        rw [hf₁_eq, hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hlin_nu : ¬ IsUnit (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 2) ℂ) := by
        intro hu; rcases isUnit_mvPoly_iff_C.mp hu with ⟨c, _, hc⟩
        have h1 := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 1)) hc
        have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne] at h1
      have hga_ne : (toY g).map (Polynomial.evalRingHom a) ≠ 0 := by
        intro h0
        apply hnot_f₁_g
        -- Every coeff of `toY g` vanishes at `a`, so `X - C a ∣ (toY g).coeff k` for all `k`,
        -- hence `MvPolynomial.X 0 - MvPolynomial.C a ∣ g`, hence `f₁ ∣ g`!
        have hdvd_k : ∀ k, Polynomial.X - Polynomial.C a ∣ (toY g).coeff k := fun k ↦ by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
          simpa [Polynomial.coeff_map] using congr_arg (fun q : Polynomial ℂ ↦ q.coeff k) h0
        have hdvd_g : MvPolynomial.X 0 - MvPolynomial.C a ∣ g := by
          choose qk hqk using hdvd_k
          let qY : Polynomial (Polynomial ℂ) :=
            ∑ k ∈ (toY g).support, Polynomial.C (qk k) * Polynomial.X ^ k
          have htoY_eq : toY g = Polynomial.C (Polynomial.X - Polynomial.C a) * qY := by
            ext k
            rw [Polynomial.coeff_C_mul]; dsimp only [qY]; rw [Polynomial.finsetSum_coeff]
            by_cases hk : k ∈ (toY g).support
            · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hb.symm])
                (fun hnot ↦ absurd hk hnot)]
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hqk k]
            · rw [Polynomial.notMem_support_iff.mp hk]
              have hsum0 : ∑ x ∈ (toY g).support, (Polynomial.C (qk x) * Polynomial.X ^ x).coeff k = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by
                  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                    show k ≠ x by intro h; subst h; exact hk hx]
              rw [hsum0, mul_zero]
          have hback : ∀ Q : MvPolynomial (Fin 2) ℂ,
              Polynomial.eval₂RingHom
                (Polynomial.eval₂RingHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
                  (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ))
                (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) (toY Q) = Q := fun Q ↦ by
            induction Q using MvPolynomial.induction_on with
            | C r => simp [toY]
            | add p q hp hq => simp [map_add, hp, hq]
            | mul_X p i hp =>
              rw [map_mul, map_mul, hp]
              fin_cases i <;> simp [toY]
          have h1 := congr_arg (Polynomial.eval₂RingHom
            (Polynomial.eval₂RingHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
              (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ))
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) htoY_eq
          rw [hback, map_mul, Polynomial.eval₂RingHom_apply, Polynomial.eval₂_C] at h1
          simp only [Polynomial.eval₂RingHom_apply, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C] at h1
          exact ⟨_, h1⟩
        rcases hlin_dvd with ⟨u, hu⟩
        have hu_u : IsUnit u := (hf₁_irr.isUnit_or_isUnit hu).resolve_left hlin_nu
        rcases hdvd_g with ⟨q, hq⟩
        rcases hu_u with ⟨u', rfl⟩; exact ⟨↑(u'⁻¹) * q, by rw [hu, hq, mul_assoc, ← mul_assoc (u' : MvPolynomial (Fin 2) ℂ), Units.mul_inv, one_mul]⟩
      obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (((toY g).map (Polynomial.evalRingHom a)).roots.toFinset)
      have hgb : MvPolynomial.eval ![a, b] g ≠ 0 := by
        rw [← htoY_eval]
        exact fun h0 ↦ hb (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hga_ne).mpr h0))
      have hf₁_ab : MvPolynomial.eval ![a, b] f₁ = 0 := by
        rw [← htoY_eval, hf_x, Polynomial.map_C, Polynomial.eval_C]; exact ha
      refine ⟨![a, b, 1], fun h0 ↦ one_ne_zero (congr_fun h0 2), ?_, ?_⟩
      · rw [hdehom_eval]; exact hf₁_ab
      · rw [hdehom_eval]; exact hgb

/-- `MvPowerSeries.X 0` is prime in `ℂ[[x, y]]`: if `X 0 ∣ a * b`, then `X 0 ∣ a` or `X 0 ∣ b`. -/
lemma prime_X0_mvPS : Prime (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) := by
  refine ⟨fun h0 ↦ (one_ne_zero (α := ℂ)) (by
      have := congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h0
      rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_same, map_zero] at this
      exact this),
    fun hu ↦ not_isUnit_zero (show IsUnit (0 : ℂ) by
      have := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu; simpa using this),
    fun a b hab ↦ ?_⟩
  by_contra hnor; push Not at hnor
  exact hnor.2 (by simpa using X0_pow_dvd_mul_of_not_dvd (k := 1) hnor.1 (by simpa using hab))

/-- Every nonzero homogeneous linear form `C a * X 0 + C b * X 1` is prime in `ℂ[[x, y]]`. -/
private lemma prime_linear_mvPS {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Prime (MvPowerSeries.C a * MvPowerSeries.X 0 + MvPowerSeries.C b * MvPowerSeries.X 1 :
      MvPowerSeries (Fin 2) ℂ) := by
  set l : MvPowerSeries (Fin 2) ℂ :=
    MvPowerSeries.C a * MvPowerSeries.X 0 + MvPowerSeries.C b * MvPowerSeries.X 1
  have hlin_equiv : ∃ e : MvPowerSeries (Fin 2) ℂ ≃+* MvPowerSeries (Fin 2) ℂ,
      e (MvPowerSeries.X 0) = l := by
    by_cases ha : a ≠ 0
    · let vφ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
        ![MvPowerSeries.C a * MvPowerSeries.X 0 + MvPowerSeries.C b * MvPowerSeries.X 1,
          MvPowerSeries.X 1]
      let vψ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
        ![MvPowerSeries.C a⁻¹ * MvPowerSeries.X 0 - MvPowerSeries.C (a⁻¹ * b) * MvPowerSeries.X 1,
          MvPowerSeries.X 1]
      have hφ_has : MvPowerSeries.HasSubst vφ :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [vφ]
      have hψ_has : MvPowerSeries.HasSubst vψ :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [vψ]
      let φ : MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
        MvPowerSeries.substAlgHom hφ_has
      let ψ : MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
        MvPowerSeries.substAlgHom hψ_has
      have hcomp1 : ∀ f, ψ (φ f) = f := fun f ↦ by
        simp only [φ, ψ, MvPowerSeries.coe_substAlgHom]
        rw [← Function.comp_apply (f := MvPowerSeries.subst vψ), MvPowerSeries.subst_comp_subst hφ_has hψ_has]
        have hvec : (fun i : Fin 2 ↦ MvPowerSeries.subst vψ (vφ i)) = MvPowerSeries.X := by
          funext i; fin_cases i
          · change MvPowerSeries.subst vψ (MvPowerSeries.C a * MvPowerSeries.X 0 + MvPowerSeries.C b * MvPowerSeries.X 1) = MvPowerSeries.X 0
            rw [← MvPowerSeries.coe_substAlgHom hψ_has, map_add, map_mul, map_mul]
            simp only [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C hψ_has, MvPowerSeries.subst_X hψ_has]
            simp only [vψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            rw [mul_sub, ← mul_assoc, ← MvPowerSeries.C_mul, mul_inv_cancel₀ ha, map_one, one_mul,
              ← mul_assoc, ← MvPowerSeries.C_mul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
            ring
          · change MvPowerSeries.subst vψ (MvPowerSeries.X 1) = MvPowerSeries.X 1
            rw [MvPowerSeries.subst_X hψ_has]; rfl
        rw [hvec, MvPowerSeries.subst_self]; rfl
      have hcomp2 : ∀ f, φ (ψ f) = f := fun f ↦ by
        simp only [φ, ψ, MvPowerSeries.coe_substAlgHom]
        rw [← Function.comp_apply (f := MvPowerSeries.subst vφ), MvPowerSeries.subst_comp_subst hψ_has hφ_has]
        have hvec : (fun i : Fin 2 ↦ MvPowerSeries.subst vφ (vψ i)) = MvPowerSeries.X := by
          funext i; fin_cases i
          · change MvPowerSeries.subst vφ (MvPowerSeries.C a⁻¹ * MvPowerSeries.X 0 - MvPowerSeries.C (a⁻¹ * b) * MvPowerSeries.X 1) = MvPowerSeries.X 0
            rw [← MvPowerSeries.coe_substAlgHom hφ_has, map_sub, map_mul, map_mul]
            simp only [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C hφ_has, MvPowerSeries.subst_X hφ_has]
            simp only [vφ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            rw [mul_add, ← mul_assoc, ← MvPowerSeries.C_mul, inv_mul_cancel₀ ha, map_one, one_mul,
              ← mul_assoc, ← MvPowerSeries.C_mul]
            ring
          · change MvPowerSeries.subst vφ (MvPowerSeries.X 1) = MvPowerSeries.X 1
            rw [MvPowerSeries.subst_X hφ_has]; rfl
        rw [hvec, MvPowerSeries.subst_self]; rfl
      refine ⟨RingEquiv.mk (Equiv.mk φ ψ hcomp1 hcomp2) (map_mul φ) (map_add φ), ?_⟩
      show φ (MvPowerSeries.X 0) = l; rw [show φ = MvPowerSeries.substAlgHom hφ_has from rfl, MvPowerSeries.coe_substAlgHom]
      simp [vφ, l, MvPowerSeries.subst_X hφ_has]
    · have hb : b ≠ 0 := hab.resolve_left ha
      push Not at ha
      let vφ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
        ![MvPowerSeries.C b * MvPowerSeries.X 1, MvPowerSeries.X 0]
      let vψ : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
        ![MvPowerSeries.X 1, MvPowerSeries.C b⁻¹ * MvPowerSeries.X 0]
      have hφ_has : MvPowerSeries.HasSubst vφ :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [vφ]
      have hψ_has : MvPowerSeries.HasSubst vψ :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [vψ]
      let φ : MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
        MvPowerSeries.substAlgHom hφ_has
      let ψ : MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
        MvPowerSeries.substAlgHom hψ_has
      have hcomp1 : ∀ f, ψ (φ f) = f := fun f ↦ by
        simp only [φ, ψ, MvPowerSeries.coe_substAlgHom]
        rw [← Function.comp_apply (f := MvPowerSeries.subst vψ), MvPowerSeries.subst_comp_subst hφ_has hψ_has]
        have hvec : (fun i : Fin 2 ↦ MvPowerSeries.subst vψ (vφ i)) = MvPowerSeries.X := by
          funext i; fin_cases i
          · change MvPowerSeries.subst vψ (MvPowerSeries.C b * MvPowerSeries.X 1) = MvPowerSeries.X 0
            rw [← MvPowerSeries.coe_substAlgHom hψ_has, map_mul]
            simp only [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C hψ_has, MvPowerSeries.subst_X hψ_has]
            simp only [vψ, Matrix.cons_val_one, Matrix.head_cons]
            rw [← mul_assoc, ← MvPowerSeries.C_mul, mul_inv_cancel₀ hb, map_one, one_mul]
          · change MvPowerSeries.subst vψ (MvPowerSeries.X 0) = MvPowerSeries.X 1
            rw [MvPowerSeries.subst_X hψ_has]; rfl
        rw [hvec, MvPowerSeries.subst_self]; rfl
      have hcomp2 : ∀ f, φ (ψ f) = f := fun f ↦ by
        simp only [φ, ψ, MvPowerSeries.coe_substAlgHom]
        rw [← Function.comp_apply (f := MvPowerSeries.subst vφ), MvPowerSeries.subst_comp_subst hψ_has hφ_has]
        have hvec : (fun i : Fin 2 ↦ MvPowerSeries.subst vφ (vψ i)) = MvPowerSeries.X := by
          funext i; fin_cases i
          · change MvPowerSeries.subst vφ (MvPowerSeries.X 1) = MvPowerSeries.X 0
            rw [MvPowerSeries.subst_X hφ_has]; rfl
          · change MvPowerSeries.subst vφ (MvPowerSeries.C b⁻¹ * MvPowerSeries.X 0) = MvPowerSeries.X 1
            rw [← MvPowerSeries.coe_substAlgHom hφ_has, map_mul]
            simp only [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C hφ_has, MvPowerSeries.subst_X hφ_has]
            simp only [vφ, Matrix.cons_val_zero]
            rw [← mul_assoc, ← MvPowerSeries.C_mul, inv_mul_cancel₀ hb, map_one, one_mul]
        rw [hvec, MvPowerSeries.subst_self]; rfl
      refine ⟨RingEquiv.mk (Equiv.mk φ ψ hcomp1 hcomp2) (map_mul φ) (map_add φ), ?_⟩
      show φ (MvPowerSeries.X 0) = l; rw [show φ = MvPowerSeries.substAlgHom hφ_has from rfl, MvPowerSeries.coe_substAlgHom]
      simp [vφ, l, ha, MvPowerSeries.subst_X hφ_has]
  obtain ⟨e, he⟩ := hlin_equiv
  rw [← he]
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr prime_X0_mvPS

/-- If `g ∈ ℂ[[x, y]]` is irreducible and divides `(a X 0 + b X 1 + c)^r` (`a, b, c ∈ ℂ`,
not all zero), then `c = 0` and `Ideal.span {g} = Ideal.span {a X 0 + b X 1}`. -/
lemma ideal_eq_linear_of_dvd_pow {g : MvPowerSeries (Fin 2) ℂ} (hg : Irreducible g)
    {a b c : ℂ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) {r : ℕ}
    (hdvd : g ∣ (MvPowerSeries.C a * MvPowerSeries.X 0 +
      MvPowerSeries.C b * MvPowerSeries.X 1 + MvPowerSeries.C c) ^ r) :
    Ideal.span ({g} : Set (MvPowerSeries (Fin 2) ℂ)) =
      Ideal.span ({MvPowerSeries.C a * MvPowerSeries.X 0 +
        MvPowerSeries.C b * MvPowerSeries.X 1 + MvPowerSeries.C c} :
        Set (MvPowerSeries (Fin 2) ℂ)) := by
  set l : MvPowerSeries (Fin 2) ℂ := MvPowerSeries.C a * MvPowerSeries.X 0 +
    MvPowerSeries.C b * MvPowerSeries.X 1 + MvPowerSeries.C c
  by_cases hc : c ≠ 0
  · exfalso
    have hl_unit : IsUnit l := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp [l, hc]
    exact hg.not_isUnit (isUnit_of_dvd_unit hdvd (hl_unit.pow r))
  · push Not at hc
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      rcases habc with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hc h
    have hl_prime : Prime l := by
      have hl_eq : l = MvPowerSeries.C a * MvPowerSeries.X 0 + MvPowerSeries.C b * MvPowerSeries.X 1 := by
        simp [l, hc]
      rw [hl_eq]
      exact prime_linear_mvPS hab
    have hassoc : Associated l g := by
      induction r with
      | zero => exact absurd (isUnit_of_dvd_one hdvd) hg.not_isUnit
      | succ r ih =>
        by_cases hlg : l ∣ g
        · rcases hlg with ⟨u, hu⟩
          rcases hg.isUnit_or_isUnit hu with hl_u | hu_u
          · exact absurd hl_u hl_prime.not_isUnit
          · exact ⟨hu_u.unit, hu.symm⟩
        · rcases hdvd with ⟨q, hq⟩
          have hl_dvd_gq : l ∣ g * q := ⟨l ^ r, by rw [← hq, pow_succ']⟩
          have hl_dvd_q : l ∣ q := (hl_prime.dvd_or_dvd hl_dvd_gq).resolve_left hlg
          rcases hl_dvd_q with ⟨q', rfl⟩
          have h1 : l * l ^ r = l * (g * q') := by rw [← pow_succ', hq]; ring
          exact ih ⟨q', mul_left_cancel₀ hl_prime.ne_zero h1⟩
    rcases hassoc with ⟨u, hu⟩
    apply le_antisymm
    · rw [Ideal.span_singleton_le_span_singleton]; exact ⟨u, hu.symm⟩
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨↑(u⁻¹), by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩

/-- Multiplying a non-dicritical germ `(A, B)` by a power `l^r` of a nonzero linear polynomial
`l = a x + b y + c` preserves `IsNonDicriticalGerm`. -/
lemma isNonDicriticalGerm_mul_linear_pow {A B : MvPowerSeries (Fin 2) ℂ}
    (hnd : IsNonDicriticalGerm A B) {a b c : ℂ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (r : ℕ) :
    let l := MvPowerSeries.C a * MvPowerSeries.X 0 +
      MvPowerSeries.C b * MvPowerSeries.X 1 + MvPowerSeries.C c
    IsNonDicriticalGerm (l ^ r * A) (l ^ r * B) := by
  intro l
  have hsub :
      { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
        ∃ g, Irreducible g ∧ MvPowerSeries.constantCoeff g = 0 ∧
          g ∣ (l ^ r * A * psDeriv 1 g - l ^ r * B * psDeriv 0 g) ∧ I = Ideal.span {g} } ⊆
      insert (Ideal.span {l})
        { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
          ∃ g, Irreducible g ∧ MvPowerSeries.constantCoeff g = 0 ∧
            g ∣ (A * psDeriv 1 g - B * psDeriv 0 g) ∧ I = Ideal.span {g} } := by
    rintro I ⟨g, hg_irr, hg0, hdvd, rfl⟩
    have hfac : l ^ r * A * psDeriv 1 g - l ^ r * B * psDeriv 0 g =
        l ^ r * (A * psDeriv 1 g - B * psDeriv 0 g) := by ring
    rw [hfac] at hdvd
    by_cases hgl : g ∣ l ^ r
    · left; exact ideal_eq_linear_of_dvd_pow hg_irr habc hgl
    · right
      have hg_dvd_D : g ∣ (A * psDeriv 1 g - B * psDeriv 0 g) := by
        by_cases hc : c ≠ 0
        · have hl_u : IsUnit (l ^ r) :=
            ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (by simp [l, hc])).pow r
          exact (hl_u.dvd_mul_left).mp hdvd
        · push Not at hc
          cases r with
          | zero => simpa using hdvd
          | succ r' =>
            have hab : a ≠ 0 ∨ b ≠ 0 := by
              rcases habc with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hc h
            have hl_prime : Prime l := by
              have hl_eq : l = MvPowerSeries.C a * MvPowerSeries.X 0 + MvPowerSeries.C b * MvPowerSeries.X 1 := by
                simp [l, hc]
              rw [hl_eq]
              exact prime_linear_mvPS hab
            have hnot_lg : ¬ (l ∣ g) := fun ⟨u, hu⟩ ↦ by
              rcases hg_irr.isUnit_or_isUnit hu with hl_u | hu_u
              · exact hl_prime.not_isUnit hl_u
              · rcases hu_u with ⟨u', rfl⟩
                exact hgl ⟨↑(u'⁻¹) * l ^ r', by
                  rw [pow_succ', hu]
                  calc l * l ^ r' = l * ((u' : MvPowerSeries (Fin 2) ℂ) * ↑(u'⁻¹)) * l ^ r' := by
                        rw [Units.mul_inv, mul_one]
                    _ = l * ↑u' * (↑(u'⁻¹) * l ^ r') := by ring⟩
            have hcancel : ∀ k : ℕ, g ∣ l ^ k * (A * psDeriv 1 g - B * psDeriv 0 g) →
                g ∣ (A * psDeriv 1 g - B * psDeriv 0 g) := by
              intro k; induction k with
              | zero => intro h; simpa using h
              | succ k ih =>
                rintro ⟨q, hq⟩
                have hl_dvd_gq : l ∣ g * q := ⟨l ^ k * (A * psDeriv 1 g - B * psDeriv 0 g), by
                  rw [← hq, pow_succ', mul_assoc]⟩
                have hl_dvd_q : l ∣ q := (hl_prime.dvd_or_dvd hl_dvd_gq).resolve_left hnot_lg
                rcases hl_dvd_q with ⟨q', rfl⟩
                have h1 : l * (l ^ k * (A * psDeriv 1 g - B * psDeriv 0 g)) = l * (g * q') := by
                  rw [← mul_assoc, ← pow_succ', hq]; ring
                exact ih ⟨q', mul_left_cancel₀ hl_prime.ne_zero h1⟩
            exact hcancel (r' + 1) hdvd
      exact ⟨g, hg_irr, hg0, hg_dvd_D, rfl⟩
  exact (hnd.insert (Ideal.span {l})).subset hsub

/-- **Carnicer's Global Degree Bound (Zero Custom Axioms)**:
Every reduced non-dicritical invariant projective curve `F` of degree `d` for a saturated
holomorphic foliation `ω : HomogOneForm m` on `ℂℙ²` satisfies `d ≤ m + 2`. -/
theorem carnicer_degree_bound {m d : ℕ}
    (ω : HomogOneForm m) (hsat : ω.IsSaturated)
    (F : MvPolynomial (Fin 3) ℂ) (hF_hom : F.IsHomogeneous d)
    (hnd : ω.IsNonDicriticalCurve F) :
    d ≤ m + 2 := by
  classical
  by_contra hgt
  have hd_ge : m + 3 ≤ d := by omega
  set r := d - (m + 2)
  have hr_pos : 1 ≤ r := by omega
  have hd_eq : d = (m + r) + 2 := by omega
  -- Step 1: Pick an irreducible homogeneous factor `F₁` of `F = F₁ * H` with `1 ≤ d₁`.
  have hF_ne : F ≠ 0 := hnd.1
  have hF_nu : ¬ IsUnit F := fun hu ↦ by
    rcases isUnit_mvPoly_iff_C.mp hu with ⟨c, hc, rfl⟩
    have := hF_hom.totalDegree (MvPolynomial.C_ne_zero.mpr hc)
    simp at this; omega
  obtain ⟨F₁, hF₁_irr, hF₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hF_nu hF_ne
  rcases hF₁_dvd with ⟨H, hFH⟩
  have hH_ne : H ≠ 0 := fun h0 ↦ hF_ne (by rw [hFH, h0, mul_zero])
  obtain ⟨d₁, dH, hF₁_hom, hH_hom, hd_sum⟩ :=
    isHomogeneous_of_mul_homog hF₁_irr.ne_zero hH_ne (hFH ▸ hF_hom)
  have hd₁_pos : 0 < d₁ := by
    by_contra h0; push Not at h0
    have hd10 : d₁ = 0 := by omega
    rw [hd10] at hF₁_hom
    have hC := isHomogeneous_zero_eq_C hF₁_hom
    exact hF₁_irr.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr fun hc ↦
      hF₁_irr.ne_zero (by rw [hC, hc, map_zero])).map MvPolynomial.C)
  -- Step 2: Find a point `p ∈ ℂ³ \ {0}` with `F₁(p) = 0`, `H(p) ≠ 0`, and `∂_{s₀} F₁(p) ≠ 0`.
  have hF₁_prime : Prime F₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF₁_irr
  have hnot_F₁_H : ¬ (F₁ ∣ H) := fun ⟨Q, hQ⟩ ↦
    hF₁_irr.not_isUnit (hnd.2.1 F₁ ⟨Q, by rw [hFH, hQ]; ring⟩)
  -- Some partial derivative `∂_{s₀} F₁` is nonzero (by Euler's identity: `∑ X_s ∂_s F₁ = d₁ F₁ ≠ 0`).
  have hex_s₀ : ∃ s₀ : Fin 3, MvPolynomial.pderiv s₀ F₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have heul := prop_5_1_euler_homogeneous F₁ d₁ hF₁_hom
    simp only [hall, mul_zero, Finset.sum_const_zero] at heul
    have hd1_ne : (d₁ : MvPolynomial (Fin 3) ℂ) ≠ 0 := by
      rw [← map_natCast MvPolynomial.C]
      exact MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact mul_ne_zero hd1_ne hF₁_irr.ne_zero heul.symm
  obtain ⟨s₀, hs₀_ne⟩ := hex_s₀
  have hnot_F₁_dF₁ : ¬ (F₁ ∣ MvPolynomial.pderiv s₀ F₁) := fun ⟨Q, hQ⟩ ↦ by
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hs₀_ne (by rw [hQ, h0, mul_zero])
    have hd_pderiv : (MvPolynomial.pderiv s₀ F₁).IsHomogeneous (d₁ - 1) :=
      isHomogeneous_pderiv_fin3 hF₁_hom s₀
    obtain ⟨a, b, ha, _, hab⟩ := isHomogeneous_of_mul_homog hF₁_irr.ne_zero hQ_ne (hQ ▸ hd_pderiv)
    have ha_eq : d₁ = a := hF₁_hom.inj_right ha hF₁_irr.ne_zero
    omega
  have hnot_F₁_prod : ¬ (F₁ ∣ H * MvPolynomial.pderiv s₀ F₁) := fun hd ↦
    (hF₁_prime.dvd_or_dvd hd).elim hnot_F₁_H hnot_F₁_dF₁
  -- By `exists_proj_point_zero_ne_zero` (from `ProjectiveBezout`), there exists `p ≠ 0` with
  -- `F₁(p) = 0` and `(H * ∂_{s₀} F₁)(p) ≠ 0`!
  obtain ⟨p, hp_ne, hp_F₁, hp_prod⟩ :=
    exists_proj_point_zero_ne_zero' hF₁_hom hd₁_pos hF₁_irr (hH_hom.mul (isHomogeneous_pderiv_fin3 hF₁_hom s₀)) hnot_F₁_prod
  rw [map_mul] at hp_prod
  have hp_H : MvPolynomial.eval p H ≠ 0 := (mul_ne_zero_iff.mp hp_prod).1
  have hp_dF₁ : MvPolynomial.eval p (MvPolynomial.pderiv s₀ F₁) ≠ 0 := (mul_ne_zero_iff.mp hp_prod).2
  -- Step 3: Pick a nonzero homogeneous linear form `L` vanishing at `p` with `¬ (F₁ ∣ L)`.
  -- Since `p ≠ 0`, pick `i₀` with `p i₀ ≠ 0` and the other two coordinates `i₁, i₂`:
  -- `L₁ = C (p i₁) * X i₀ - C (p i₀) * X i₁` and `L₂ = C (p i₂) * X i₀ - C (p i₀) * X i₂`
  -- are two non-associated linear forms vanishing at `p`, so `F₁` cannot divide both!
  have hex_L : ∃ (a₀ a₁ a₂ : ℂ), (a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
      let L := MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1 +
               MvPolynomial.C a₂ * MvPolynomial.X 2
      MvPolynomial.eval p L = 0 ∧ ¬ (F₁ ∣ L) := by
    have hex_i : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hp_ne (funext fun i ↦ by fin_cases i; exact h0.1; exact h0.2.1; exact h0.2.2)
    -- Helper: if `F₁ ∣ L₁` and `F₁ ∣ L₂` where `L₁, L₂` are linearly independent linear forms, contradiction!
    have hnot_both : ∀ (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ),
        (a₀ * b₁ - a₁ * b₀ ≠ 0 ∨ a₀ * b₂ - a₂ * b₀ ≠ 0 ∨ a₁ * b₂ - a₂ * b₁ ≠ 0) →
        ¬ (F₁ ∣ (MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1 +
                  MvPolynomial.C a₂ * MvPolynomial.X 2) ∧
           F₁ ∣ (MvPolynomial.C b₀ * MvPolynomial.X 0 + MvPolynomial.C b₁ * MvPolynomial.X 1 +
                  MvPolynomial.C b₂ * MvPolynomial.X 2)) := by
      intro a₀ a₁ a₂ b₀ b₁ b₂ hind ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
      set L₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1 +
        MvPolynomial.C a₂ * MvPolynomial.X 2
      set L₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.C b₀ * MvPolynomial.X 0 + MvPolynomial.C b₁ * MvPolynomial.X 1 +
        MvPolynomial.C b₂ * MvPolynomial.X 2
      have hL₁_hom : L₁.IsHomogeneous 1 := by
        refine (MvPolynomial.IsHomogeneous.add (MvPolynomial.IsHomogeneous.add ?_ ?_) ?_)
        · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a₀).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3))
        · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a₁).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3))
        · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a₂).mul (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
      have hL₂_hom : L₂.IsHomogeneous 1 := by
        refine (MvPolynomial.IsHomogeneous.add (MvPolynomial.IsHomogeneous.add ?_ ?_) ?_)
        · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) b₀).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3))
        · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) b₁).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3))
        · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) b₂).mul (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
      have hL₁_ne : L₁ ≠ 0 := by
        intro h0
        have hc0 := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 1)) h0
        have hc1 := congr_arg (fun q ↦ q.coeff (Finsupp.single 1 1)) h0
        have hc2 := congr_arg (fun q ↦ q.coeff (Finsupp.single 2 1)) h0
        simp [L₁, MvPolynomial.coeff_X', MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff] at hc0 hc1 hc2
        rcases hind with h | h | h <;> simp [hc0, hc1, hc2] at h
      have hL₂_ne : L₂ ≠ 0 := by
        intro h0
        have hc0 := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 1)) h0
        have hc1 := congr_arg (fun q ↦ q.coeff (Finsupp.single 1 1)) h0
        have hc2 := congr_arg (fun q ↦ q.coeff (Finsupp.single 2 1)) h0
        simp [L₂, MvPolynomial.coeff_X', MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff] at hc0 hc1 hc2
        rcases hind with h | h | h <;> simp [hc0, hc1, hc2] at h
      have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hL₁_ne (by rw [hq₁, h0, mul_zero])
      have hq₂_ne : q₂ ≠ 0 := fun h0 ↦ hL₂_ne (by rw [hq₂, h0, mul_zero])
      obtain ⟨e₁, f₁, he₁, hf₁, hef₁⟩ := isHomogeneous_of_mul_homog hF₁_irr.ne_zero hq₁_ne (hq₁ ▸ hL₁_hom)
      obtain ⟨e₂, f₂, he₂, hf₂, hef₂⟩ := isHomogeneous_of_mul_homog hF₁_irr.ne_zero hq₂_ne (hq₂ ▸ hL₂_hom)
      have he1_eq : d₁ = e₁ := hF₁_hom.inj_right he₁ hF₁_irr.ne_zero
      have he2_eq : d₁ = e₂ := hF₁_hom.inj_right he₂ hF₁_irr.ne_zero
      have hf10 : f₁ = 0 := by omega
      have hf20 : f₂ = 0 := by omega
      rw [hf10] at hf₁; rw [hf20] at hf₂
      set c₁ := q₁.coeff 0
      set c₂ := q₂.coeff 0
      have hq1_C : q₁ = MvPolynomial.C c₁ := isHomogeneous_zero_eq_C hf₁
      have hq2_C : q₂ = MvPolynomial.C c₂ := isHomogeneous_zero_eq_C hf₂
      have hc1_ne : c₁ ≠ 0 := fun h ↦ hq₁_ne (by rw [hq1_C, h, map_zero])
      have hc2_ne : c₂ ≠ 0 := fun h ↦ hq₂_ne (by rw [hq2_C, h, map_zero])
      have hprop : MvPolynomial.C c₂ * L₁ = MvPolynomial.C c₁ * L₂ := by
        rw [hq₁, hq₂, hq1_C, hq2_C]; ring
      have he0 := congr_arg (fun q ↦ q.coeff (Finsupp.single 0 1)) hprop
      have he1 := congr_arg (fun q ↦ q.coeff (Finsupp.single 1 1)) hprop
      have he2 := congr_arg (fun q ↦ q.coeff (Finsupp.single 2 1)) hprop
      simp [L₁, L₂, MvPolynomial.coeff_X', MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff] at he0 he1 he2
      rcases hind with h | h | h
      · exact h (mul_left_cancel₀ hc1_ne (by linear_combination a₁ * he0 - a₀ * he1))
      · exact h (mul_left_cancel₀ hc1_ne (by linear_combination a₂ * he0 - a₀ * he2))
      · exact h (mul_left_cancel₀ hc1_ne (by linear_combination a₂ * he1 - a₁ * he2))
    rcases hex_i with hp0 | hp1 | hp2
    · by_cases h1 : F₁ ∣ (MvPolynomial.C (p 1) * MvPolynomial.X 0 + MvPolynomial.C (-p 0) * MvPolynomial.X 1 + MvPolynomial.C 0 * MvPolynomial.X 2)
      · refine ⟨p 2, 0, -p 0, Or.inr (Or.inr (neg_ne_zero.mpr hp0)), by simp; ring, fun h2 ↦ ?_⟩
        exact hnot_both (p 1) (-p 0) 0 (p 2) 0 (-p 0) (Or.inr (Or.inr (by simp [hp0]))) ⟨h1, h2⟩
      · exact ⟨p 1, -p 0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hp0)), by simp; ring, h1⟩
    · by_cases h1 : F₁ ∣ (MvPolynomial.C (-p 1) * MvPolynomial.X 0 + MvPolynomial.C (p 0) * MvPolynomial.X 1 + MvPolynomial.C 0 * MvPolynomial.X 2)
      · refine ⟨0, p 2, -p 1, Or.inr (Or.inr (neg_ne_zero.mpr hp1)), by simp; ring, fun h2 ↦ ?_⟩
        exact hnot_both (-p 1) (p 0) 0 0 (p 2) (-p 1) (Or.inr (Or.inl (by simp [hp1]))) ⟨h1, h2⟩
      · exact ⟨-p 1, p 0, 0, Or.inl (neg_ne_zero.mpr hp1), by simp; ring, h1⟩
    · by_cases h1 : F₁ ∣ (MvPolynomial.C (-p 2) * MvPolynomial.X 0 + MvPolynomial.C 0 * MvPolynomial.X 1 + MvPolynomial.C (p 0) * MvPolynomial.X 2)
      · refine ⟨0, -p 2, p 1, Or.inr (Or.inl (neg_ne_zero.mpr hp2)), by simp; ring, fun h2 ↦ ?_⟩
        exact hnot_both (-p 2) 0 (p 0) 0 (-p 2) (p 1) (Or.inl (by simp [hp2])) ⟨h1, h2⟩
      · exact ⟨-p 2, 0, p 0, Or.inl (neg_ne_zero.mpr hp2), by simp; ring, h1⟩
  obtain ⟨a₀, a₁, a₂, ha_ne, hp_L, hnot_F₁_L⟩ := hex_L
  set L : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1 +
    MvPolynomial.C a₂ * MvPolynomial.X 2
  have hL_hom : L.IsHomogeneous 1 := by
    refine (MvPolynomial.IsHomogeneous.add (MvPolynomial.IsHomogeneous.add ?_ ?_) ?_)
    · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a₀).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3))
    · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a₁).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3))
    · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a₂).mul (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
  -- Step 4: Form `ω' = L^r • ω : HomogOneForm (m + r)` and verify `ω'.IsNonDicriticalCurve F`!
  let ω' : HomogOneForm (m + r) := {
    A := L ^ r * ω.A
    B := L ^ r * ω.B
    C := L ^ r * ω.C
    homA := by simpa [one_mul, show r + (m + 1) = (m + r) + 1 by omega] using (hL_hom.pow r).mul ω.homA
    homB := by simpa [one_mul, show r + (m + 1) = (m + r) + 1 by omega] using (hL_hom.pow r).mul ω.homB
    homC := by simpa [one_mul, show r + (m + 1) = (m + r) + 1 by omega] using (hL_hom.pow r).mul ω.homC
    euler := by
      calc MvPolynomial.X 0 * (L ^ r * ω.A) + MvPolynomial.X 1 * (L ^ r * ω.B) + MvPolynomial.X 2 * (L ^ r * ω.C)
          = L ^ r * (MvPolynomial.X 0 * ω.A + MvPolynomial.X 1 * ω.B + MvPolynomial.X 2 * ω.C) := by ring
        _ = 0 := by rw [ω.euler, mul_zero]
  }
  have hω'_nd : ω'.IsNonDicriticalCurve F := by
    refine ⟨hnd.1, hnd.2.1, ?_, ?_⟩
    · rcases hnd.2.2.1 with ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases h1 with ⟨q, hq⟩; exact ⟨L ^ r * q, by dsimp [ω']; linear_combination L ^ r * hq⟩
      · rcases h2 with ⟨q, hq⟩; exact ⟨L ^ r * q, by dsimp [ω']; linear_combination L ^ r * hq⟩
      · rcases h3 with ⟨q, hq⟩; exact ⟨L ^ r * q, by dsimp [ω']; linear_combination L ^ r * hq⟩
    · intro q hqF hq_sing
      -- Obtain a non-dicritical chart `M` for `ω` at `q` (either via `hnd` if `ω.IsSingularAt q`,
      -- or via `isNonDicriticalGerm_of_constantCoeff_ne_zero` if `q` is regular for `ω`).
      have hex_M : ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
          IsUnit M.det ∧ (∀ i : Fin 3, M i 2 = q i) ∧ IsNonDicriticalGerm (ω.chartA M) (ω.chartB M) := by
        by_cases hqs : ω.IsSingularAt q
        · exact hnd.2.2.2 q hqF hqs
        · -- `q` is regular for `ω`, so in any invertible chart `M` centered at `q`, `chartA M` or `chartB M`
          -- has nonzero constant term!
          obtain ⟨M, hM_det, hM_col2⟩ := exists_invertible_matrix_col2 q hq_sing.1
          have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
          refine ⟨M, hM_unit, hM_col2, isNonDicriticalGerm_of_constantCoeff_ne_zero ?_⟩
          by_contra h0; push Not at h0
          apply hqs; refine ⟨hq_sing.1, ?_⟩
          -- `constantCoeff (ω.chartA M) = ∑ i, M i 0 * (ω.comp i)(q)` and similarly for `chartB M`,
          -- and `∑ i, M i 2 * (ω.comp i)(q) = (X A + Y B + Z C)(q) = 0`!
          -- Since `M` is invertible, `(ω.A(q), ω.B(q), ω.C(q)) = 0`!
          have hve : M.transpose.mulVec ![MvPolynomial.eval q ω.A, MvPolynomial.eval q ω.B, MvPolynomial.eval q ω.C] = 0 := by
            ext j
            fin_cases j
            · have hconst_chart : ∀ P : MvPolynomial (Fin 3) ℂ,
                  MvPolynomial.constantCoeff (MvPolynomial.aeval (chartLinearSubst M) P) =
                    MvPolynomial.eval q P := fun P ↦ by
                induction P using MvPolynomial.induction_on with
                | C a => simp
                | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
                | mul_X a i ha =>
                  rw [map_mul, map_mul, map_mul, ha]
                  simp [chartLinearSubst, hM_col2 i]
              have hA0 := h0.1
              have hA0' : MvPolynomial.constantCoeff
                  (MvPolynomial.C (M 0 0) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
                   MvPolynomial.C (M 1 0) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
                   MvPolynomial.C (M 2 0) * MvPolynomial.aeval (chartLinearSubst M) ω.C) = 0 := by
                exact hA0
              simp only [map_add, map_mul, MvPolynomial.constantCoeff_C, hconst_chart] at hA0'
              simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hA0'
            · have hconst_chart : ∀ P : MvPolynomial (Fin 3) ℂ,
                  MvPolynomial.constantCoeff (MvPolynomial.aeval (chartLinearSubst M) P) =
                    MvPolynomial.eval q P := fun P ↦ by
                induction P using MvPolynomial.induction_on with
                | C a => simp
                | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
                | mul_X a i ha =>
                  rw [map_mul, map_mul, map_mul, ha]
                  simp [chartLinearSubst, hM_col2 i]
              have hB0 := h0.2
              have hB0' : MvPolynomial.constantCoeff
                  (MvPolynomial.C (M 0 1) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
                   MvPolynomial.C (M 1 1) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
                   MvPolynomial.C (M 2 1) * MvPolynomial.aeval (chartLinearSubst M) ω.C) = 0 := by
                exact hB0
              simp only [map_add, map_mul, MvPolynomial.constantCoeff_C, hconst_chart] at hB0'
              simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hB0'
            · have heul := congr_arg (MvPolynomial.eval q) ω.euler
              simp only [map_add, map_mul, MvPolynomial.eval_X, map_zero] at heul
              simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM_col2] using heul
          have hdetT : IsUnit M.transpose.det := by rwa [Matrix.det_transpose]
          have hv0 : ![MvPolynomial.eval q ω.A, MvPolynomial.eval q ω.B, MvPolynomial.eval q ω.C] = 0 := by
            by_contra hne
            exact hdetT.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hve⟩)
          exact ⟨congr_fun hv0 0, congr_fun hv0 1, congr_fun hv0 2⟩
      obtain ⟨M, hM_unit, hM_col2, hM_nd⟩ := hex_M
      refine ⟨M, hM_unit, hM_col2, ?_⟩
      -- Compute `ω'.chartA M = l^r * ω.chartA M` and `ω'.chartB M = l^r * ω.chartB M`
      -- where `l = mvPolyToPowerSeries (aeval (chartLinearSubst M) L)` is a nonzero linear polynomial!
      set c₀ := a₀ * M 0 0 + a₁ * M 1 0 + a₂ * M 2 0
      set c₁ := a₀ * M 0 1 + a₁ * M 1 1 + a₂ * M 2 1
      set c₂ := a₀ * M 0 2 + a₁ * M 1 2 + a₂ * M 2 2
      have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0 := by
        by_contra h0; push Not at h0
        have hv : M.transpose.mulVec ![a₀, a₁, a₂] = 0 := by
          ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c₀, c₁, c₂,
            mul_comm, h0.1, h0.2.1, h0.2.2]
        have hdetT : IsUnit M.transpose.det := by rwa [Matrix.det_transpose]
        have ha0 : ![a₀, a₁, a₂] = 0 := by
          by_contra hne; exact hdetT.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hv⟩)
        rcases ha_ne with h | h | h
        · exact h (congr_fun ha0 0)
        · exact h (congr_fun ha0 1)
        · exact h (congr_fun ha0 2)
      have hL_chart : mvPolyToPowerSeries (MvPolynomial.aeval (chartLinearSubst M) L) =
          MvPowerSeries.C c₀ * MvPowerSeries.X 0 + MvPowerSeries.C c₁ * MvPowerSeries.X 1 +
          MvPowerSeries.C c₂ := by
        have hpoly : MvPolynomial.aeval (chartLinearSubst M) L =
            MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 +
            MvPolynomial.C c₂ := by
          simp only [L, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            MvPolynomial.aeval_X, chartLinearSubst, c₀, c₁, c₂]
          ring
        rw [hpoly]
        simp [mvPolyToPowerSeries_add'', mvPolyToPowerSeries_mul'', mvPolyToPowerSeries_C'',
          mvPolyToPowerSeries_X'']
      have hA_eq : ω'.chartA M =
          (MvPowerSeries.C c₀ * MvPowerSeries.X 0 + MvPowerSeries.C c₁ * MvPowerSeries.X 1 +
           MvPowerSeries.C c₂) ^ r * ω.chartA M := by
        rw [← hL_chart, ← mvPolyToPowerSeries_pow'']
        unfold HomogOneForm.chartA
        rw [← mvPolyToPowerSeries_mul'']
        congr 1
        simp only [ω', map_mul, map_pow]
        ring
      have hB_eq : ω'.chartB M =
          (MvPowerSeries.C c₀ * MvPowerSeries.X 0 + MvPowerSeries.C c₁ * MvPowerSeries.X 1 +
           MvPowerSeries.C c₂) ^ r * ω.chartB M := by
        rw [← hL_chart, ← mvPolyToPowerSeries_pow'']
        unfold HomogOneForm.chartB
        rw [← mvPolyToPowerSeries_mul'']
        congr 1
        simp only [ω', map_mul, map_pow]
        ring
      rw [hA_eq, hB_eq]
      exact isNonDicriticalGerm_mul_linear_pow hM_nd hc_ne r
  -- Step 5: Apply `constant_residue_of_nonDicritical` to `ω'` and `F` (`deg F = (m + r) + 2`)!
  have hF_hom' : F.IsHomogeneous ((m + r) + 2) := hd_eq ▸ hF_hom
  obtain ⟨lam, hlam⟩ :=
    constant_residue_of_nonDicritical ω' hF_hom' hω'_nd hF₁_irr hF₁_hom hd₁_pos hH_hom hFH
  -- Step 6: Evaluate at `p` (`F₁(p) = 0, L(p) = 0, H(p) ≠ 0, ∂_{s₀} F₁(p) ≠ 0`) → `lam = 0`!
  have hlam0 : lam = 0 := by
    rcases hlam s₀ with ⟨Q, hQ⟩
    have hev := congr_arg (MvPolynomial.eval p) hQ
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, hp_F₁, zero_mul] at hev
    have hcomp_p : MvPolynomial.eval p (ω'.comp s₀) = 0 := by
      fin_cases s₀ <;> simp [HomogOneForm.comp, ω', hp_L, zero_pow (by omega : r ≠ 0)]
    rw [hcomp_p, zero_sub, neg_eq_zero] at hev
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_right hp_dF₁)).resolve_right hp_H)
  -- Step 7: `lam = 0` gives `F₁ ∣ L^r * ω.comp s`, hence `F₁ ∣ ω.comp s` for all `s`, contradicting `hsat`!
  have hF₁_dvd_comp : ∀ s : Fin 3, F₁ ∣ ω.comp s := by
    intro s
    have hdvd_s := hlam s
    rw [hlam0, map_zero, zero_mul, zero_mul, sub_zero] at hdvd_s
    have hcomp_eq : ω'.comp s = L ^ r * ω.comp s := by
      fin_cases s <;> rfl
    rw [hcomp_eq] at hdvd_s
    exact (hF₁_prime.dvd_or_dvd hdvd_s).resolve_left fun h ↦
      hnot_F₁_L (hF₁_prime.dvd_of_dvd_pow h)
  exact hF₁_irr.not_isUnit (hsat F₁ (hF₁_dvd_comp 0) (hF₁_dvd_comp 1) (hF₁_dvd_comp 2))

end LogarithmicRigidity
