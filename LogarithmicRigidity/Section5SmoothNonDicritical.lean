/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section5ExistenceFull
import LogarithmicRigidity.FormalBlowupCore

/-!
# Section 5(2): Non-Dicriticality at Smooth Singularities Along `C_m \ {(0, 0)}`

Proves `foliationFm_smooth_sing_nondicritical`: for any smooth singularity `(x₀, y₀) ≠ (0, 0)`
of `ℱ_m(λ)` on `C_m`, non-resonance of the eigenvalue ratio implies `IsNonDicriticalGerm`.
-/

namespace LogarithmicRigidity

open MvPowerSeries

/-! ## Smooth-Singularity Non-Dicriticality Along `C_m \ {(0, 0)}` -/

/-- `PmVec m lam` as an `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def pmMv (m : ℕ) (lam : ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) (pmPoly m lam + MvPolynomial.X 0 * rmPoly m lam)

/-- `QmVec m lam` as an `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def qmMv (m : ℕ) (lam : ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) (qmPoly m lam + MvPolynomial.X 1 * rmPoly m lam)

/-- `fmPoly m` as an `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def fmMv (m : ℕ) : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ m - MvPolynomial.X 1 ^ m +
    MvPolynomial.X 0 ^ (m + 1) + 2 * MvPolynomial.X 1 ^ (m + 1)

/-- `KmCof m lam` as an `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def kmMv (m : ℕ) (lam : ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((lam : ℂ) * ((m + 1 : ℕ) : ℂ)) * MvPolynomial.X 0 ^ (m - 2) *
    (MvPolynomial.X 0 + MvPolynomial.C ((m : ℂ) / ((m + 1 : ℕ) : ℂ))) *
    (MvPolynomial.X 1 - MvPolynomial.C ((m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))))

lemma eval_pmMv {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (pmMv m lam) = PmVec m (lam : ℂ) x y := by
  have hxm : x ^ m = x ^ (m - 1) * x := by rw [← pow_succ, show m - 1 + 1 = m by omega]
  simp only [pmMv, pmPoly, rmPoly, PmVec, fmDy, MvPolynomial.eval_map, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    Complex.coe_algebraMap, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; rw [hxm]; ring

lemma eval_qmMv {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (qmMv m lam) = QmVec m (lam : ℂ) x y := by
  have hx1 : x ^ (m - 1) = x ^ (m - 2) * x := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [qmMv, qmPoly, rmPoly, QmVec, fmDx, MvPolynomial.eval_map, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, Complex.coe_algebraMap,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; rw [hx1]; field_simp [hm1]; ring

lemma eval_kmMv (m : ℕ) (lam : ℝ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (kmMv m lam) = KmCof m (lam : ℂ) x y := by
  simp only [kmMv, KmCof, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma pderiv_fmMv {m : ℕ} (_hm : 2 ≤ m) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 (fmMv m)) = fmDx m x y ∧
    MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 (fmMv m)) = fmDy m x y := by
  have h0 : MvPolynomial.pderiv (0 : Fin 2) (fmMv m) =
      (m : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 ^ (m - 1) +
        ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 ^ m := by
    unfold fmMv
    rw [map_add, map_add, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz, Derivation.leibniz_pow,
      MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      show MvPolynomial.pderiv (0 : Fin 2) (2 : MvPolynomial (Fin 2) ℂ) = 0 from
        by rw [show (2 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 2 from rfl,
          MvPolynomial.pderiv_C]]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one, mul_zero, zero_mul,
      sub_zero, add_zero]
  have h1 : MvPolynomial.pderiv (1 : Fin 2) (fmMv m) =
      -((m : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 ^ (m - 1)) +
        2 * ((m + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 ^ m := by
    unfold fmMv
    rw [map_add, map_add, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz, Derivation.leibniz_pow,
      MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      show MvPolynomial.pderiv (1 : Fin 2) (2 : MvPolynomial (Fin 2) ℂ) = 0 from
        by rw [show (2 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 2 from rfl,
          MvPolynomial.pderiv_C]]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one, mul_zero, zero_mul,
      zero_sub, add_zero]
    push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [h0]
    simp only [fmDx, map_add, map_mul, map_pow, map_natCast, MvPolynomial.eval_X,
      Matrix.cons_val_zero]
  · rw [h1]
    simp only [fmDy, map_add, map_neg, map_mul, map_pow, map_natCast, map_ofNat,
      MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.head_cons]
    ring

lemma div_pmMv_qmMv {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (x y : ℂ) :
    MvPolynomial.eval ![x, y]
      (MvPolynomial.pderiv 0 (pmMv m lam) + MvPolynomial.pderiv 1 (qmMv m lam)) =
      (lam : ℂ) * divYm m x y := by
  have hpm_eq : pmMv m lam =
      -(MvPolynomial.pderiv 1 (fmMv m)) +
      MvPolynomial.C (lam : ℂ) *
        (MvPolynomial.X 0 ^ (m - 1) * MvPolynomial.X 1 -
          MvPolynomial.C ((m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) * MvPolynomial.X 0 ^ m -
          MvPolynomial.C ((m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) * MvPolynomial.X 0 ^ (m - 1) +
          MvPolynomial.X 0 ^ m * MvPolynomial.X 1) := by
    apply MvPolynomial.funext
    rintro v
    have h1 := eval_pmMv hm lam (v 0) (v 1)
    have h2 := (pderiv_fmMv hm (v 0) (v 1)).2
    have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rw [hv] at h1 h2
    rw [h1]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, h2, PmVec]
    have hx1 : v 0 ^ m = v 0 ^ (m - 1) * v 0 := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    rw [hx1]; ring
  have hqm_eq : qmMv m lam =
      MvPolynomial.pderiv 0 (fmMv m) +
      MvPolynomial.C (lam : ℂ) *
        (MvPolynomial.C ((m : ℂ) / ((m + 1 : ℕ) : ℂ)) *
            MvPolynomial.X 0 ^ (m - 2) * MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 ^ (m - 1) * MvPolynomial.X 1 -
          MvPolynomial.C ((m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) *
            MvPolynomial.X 0 ^ (m - 2) * MvPolynomial.X 1 +
          MvPolynomial.X 0 ^ (m - 1) * MvPolynomial.X 1 ^ 2) := by
    apply MvPolynomial.funext
    rintro v
    have h1 := eval_qmMv hm lam (v 0) (v 1)
    have h2 := (pderiv_fmMv hm (v 0) (v 1)).1
    have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rw [hv] at h1 h2
    rw [h1]
    simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, h2, QmVec]
    have hx1 : v 0 ^ (m - 1) = v 0 ^ (m - 2) * v 0 := by
      rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
    rw [hx1]; ring
  rw [hpm_eq, hqm_eq]
  have hcomm : MvPolynomial.pderiv 0 (-(MvPolynomial.pderiv 1 (fmMv m))) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 (fmMv m)) = 0 := by
    rw [map_neg, MvPolynomial.pderiv_comm, neg_add_cancel]
  have h0_eval := congr_arg (MvPolynomial.eval ![x, y]) hcomm
  simp only [map_add, map_neg, map_zero] at h0_eval
  have hpd0_C_mul : ∀ (c : ℂ) (P : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.pderiv 0 (MvPolynomial.C c * P) =
        MvPolynomial.C c * MvPolynomial.pderiv 0 P := fun c P ↦ by
    rw [Derivation.leibniz, MvPolynomial.pderiv_C]
    simp only [smul_eq_mul, mul_zero, add_zero]
  have hpd1_C_mul : ∀ (c : ℂ) (P : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.pderiv 1 (MvPolynomial.C c * P) =
        MvPolynomial.C c * MvPolynomial.pderiv 1 P := fun c P ↦ by
    rw [Derivation.leibniz, MvPolynomial.pderiv_C]
    simp only [smul_eq_mul, mul_zero, add_zero]
  have hpd0_X0_pow : ∀ k : ℕ, MvPolynomial.pderiv (0 : Fin 2)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k) =
      (k : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 ^ (k - 1) := fun k ↦ by
    rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
  have hpd0_X0_X1 : ∀ k : ℕ, MvPolynomial.pderiv (0 : Fin 2)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k * MvPolynomial.X 1) =
      (k : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1 := fun k ↦ by
    rw [Derivation.leibniz, hpd0_X0_pow,
      MvPolynomial.pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    simp only [smul_eq_mul, mul_zero, zero_add]; ring
  have hpd1_X0_X1 : ∀ k : ℕ, MvPolynomial.pderiv (1 : Fin 2)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k * MvPolynomial.X 1) =
      MvPolynomial.X 0 ^ k := fun k ↦ by
    rw [Derivation.leibniz, Derivation.leibniz_pow,
      MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      MvPolynomial.pderiv_X_self]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, mul_one, add_zero]
  have hpd1_X0_X1_sq : ∀ k : ℕ, MvPolynomial.pderiv (1 : Fin 2)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ k * MvPolynomial.X 1 ^ 2) =
      2 * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 := fun k ↦ by
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
      MvPolynomial.pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      MvPolynomial.pderiv_X_self]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_mul, add_zero, mul_one,
      Nat.add_sub_cancel]
    ring
  simp only [map_add, map_sub, hpd0_C_mul, hpd1_C_mul, mul_assoc, hpd0_X0_pow, hpd0_X0_X1,
    hpd1_X0_X1, hpd1_X0_X1_sq]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_natCast, map_ofNat,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  have hcast : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
    have : m - 1 + 1 = m := by omega
    have hc : (((m - 1 + 1 : ℕ) : ℂ)) = (m : ℂ) := by rw [this]
    push_cast at hc; linear_combination hc
  have hx1 : x ^ (m - 1) = x ^ (m - 2) * x := by
    rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  have hx11 : x ^ (m - 1 - 1) = x ^ (m - 2) := by congr 1
  unfold divYm
  rw [hx11, hx1, hcast]
  linear_combination h0_eval

lemma mvPolyToPowerSeries_C_mul' (c : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPowerSeries (MvPolynomial.C c * p) = C c * mvPolyToPowerSeries p := by
  ext e
  change (MvPolynomial.C c * p).coeff e = coeff e (C c * mvPolyToPowerSeries p)
  rw [MvPolynomial.coeff_C_mul, coeff_C_mul]
  rfl

lemma mvPolyToPowerSeries_neg' (p : MvPolynomial (Fin 2) ℂ) :
    mvPolyToPowerSeries (-p) = -mvPolyToPowerSeries p := by
  ext e
  change (-p).coeff e = -(p.coeff e)
  simp

private lemma eval_aeval_eq {σ τ : Type*} (u : τ → ℂ) (f : σ → MvPolynomial τ ℂ)
    (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval u (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval u (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a j ha => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ha]

lemma linear_coeffs_mvShift (p : MvPolynomial (Fin 2) ℂ) (x₀ y₀ : ℂ) :
    let pShift := MvPolynomial.aeval
      ![MvPolynomial.X 0 + MvPolynomial.C x₀, MvPolynomial.X 1 + MvPolynomial.C y₀] p
    constantCoeff (mvPolyToPowerSeries pShift) = MvPolynomial.eval ![x₀, y₀] p ∧
    coeff (Finsupp.single 0 1) (mvPolyToPowerSeries pShift) =
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 0 p) ∧
    coeff (Finsupp.single 1 1) (mvPolyToPowerSeries pShift) =
      MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 p) := by
  intro pShift
  have hev : ∀ (q : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.eval ![0, 0]
        (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₀, MvPolynomial.X 1 + MvPolynomial.C y₀] q) =
      MvPolynomial.eval ![x₀, y₀] q := by
    intro q
    rw [eval_aeval_eq]
    have harg : (fun i ↦ MvPolynomial.eval ![0, 0]
        (![MvPolynomial.X 0 + MvPolynomial.C x₀, MvPolynomial.X 1 + MvPolynomial.C y₀] i)) =
        ![x₀, y₀] := by
      funext i; fin_cases i <;> simp
    rw [harg]
  have hev0 : ∀ q : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.eval ![0, 0] q = q.coeff 0 := by
    intro q
    rw [MvPolynomial.eval_eq']
    rw [Finset.sum_eq_single (0 : Fin 2 →₀ ℕ)]
    · simp
    · intro e _ hne
      have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
        by_contra h; push Not at h; apply hne; ext i; fin_cases i <;> simp [h.1, h.2]
      rw [Fin.prod_univ_two]
      rcases hex with h | h <;> simp [zero_pow h]
    · intro h0; simp [MvPolynomial.notMem_support_iff.mp h0]
  have hpd : ∀ (i : Fin 2) (q : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.pderiv i
        (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₀, MvPolynomial.X 1 + MvPolynomial.C y₀] q) =
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.C x₀, MvPolynomial.X 1 + MvPolynomial.C y₀]
        (MvPolynomial.pderiv i q) := by
    intro i q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a j ha =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, ha]
      fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff]
    change pShift.coeff 0 = _
    rw [← hev0, hev]
  · change pShift.coeff (Finsupp.single 0 1) = _
    have hc : (MvPolynomial.pderiv 0 pShift).coeff 0 = pShift.coeff (Finsupp.single 0 1) := by
      rw [MvPolynomial.coeff_pderiv]; simp
    rw [← hc, ← hev0]
    dsimp only [pShift]
    rw [hpd, hev]
  · change pShift.coeff (Finsupp.single 1 1) = _
    have hc : (MvPolynomial.pderiv 1 pShift).coeff 0 = pShift.coeff (Finsupp.single 1 1) := by
      rw [MvPolynomial.coeff_pderiv]; simp
    rw [← hc, ← hev0]
    dsimp only [pShift]
    rw [hpd, hev]

lemma fmPoly_special_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    fmPoly m (-(m : ℂ) / ((m + 1 : ℕ) : ℂ)) ((m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) ≠ 0 := by
  intro h0
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm1C : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  set u : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hu : 0 < u := by positivity
  have hR : ((((-u) ^ m - (u / 2) ^ m + (-u) ^ (m + 1) + 2 * (u / 2) ^ (m + 1) : ℝ) : ℂ)) = 0 := by
    have h1 : (-(m : ℂ) / ((m + 1 : ℕ) : ℂ)) = ((-u : ℝ) : ℂ) := by
      dsimp [u]; push_cast; ring
    have h2 : ((m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) = ((u / 2 : ℝ) : ℂ) := by
      dsimp [u]; push_cast; field_simp [hm1C]; ring
    rw [h1, h2] at h0
    unfold fmPoly at h0
    push_cast at h0 ⊢
    exact h0
  have hR' := Complex.ofReal_eq_zero.mp hR
  have h1mu : 1 - u = 1 / ((m + 1 : ℕ) : ℝ) := by
    dsimp [u]; field_simp [hm1]; rw [hcast]; ring
  have hfac : (u ^ m / ((m + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ m - 1 / 2 ^ m) = 0 := by
    have hpow1 : (-u) ^ m = (-1 : ℝ) ^ m * u ^ m := by rw [neg_eq_neg_one_mul, mul_pow]
    have hpow2 : (-u) ^ (m + 1) = -((-1 : ℝ) ^ m * u ^ m * u) := by
      rw [pow_succ, hpow1]; ring
    have hpow3 : (u / 2) ^ m = u ^ m / 2 ^ m := div_pow u 2 m
    have hpow4 : (u / 2) ^ (m + 1) = (u ^ m / 2 ^ m) * (u / 2) := by
      rw [pow_succ, div_pow]
    calc (u ^ m / ((m + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ m - 1 / 2 ^ m)
        = u ^ m * (1 - u) * ((-1 : ℝ) ^ m - 1 / 2 ^ m) := by rw [h1mu]; ring
      _ = (-u) ^ m - (u / 2) ^ m + (-u) ^ (m + 1) + 2 * (u / 2) ^ (m + 1) := by
          rw [hpow1, hpow2, hpow3, hpow4]; ring
      _ = 0 := hR'
  have hzero : (-1 : ℝ) ^ m - 1 / 2 ^ m = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (div_ne_zero (pow_ne_zero m (ne_of_gt hu)) hm1)
  have h2m : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  have hlt : (1 : ℝ) / 2 ^ m < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hsign : (-1 : ℝ) ^ m = 1 := by
      rw [hk, show k + k = 2 * k by omega, pow_mul]; norm_num
    rw [hsign] at hzero; linarith
  · have hsign : (-1 : ℝ) ^ m = -1 := by
      rw [hk, pow_add, pow_mul]; norm_num
    rw [hsign] at hzero
    have hpos : (0 : ℝ) < 1 / 2 ^ m := by positivity
    linarith

/-- **Smooth-Singularity Non-Dicriticality**: For `lam` from
`exists_good_lam_smooth_nondicritical`, every singularity `p = [x₀ : y₀ : 1]` of
`foliationFm m hm lam` on `C_m \ {(0, 0)}` is non-dicritical. -/
theorem foliationFm_smooth_sing_nondicritical {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlam0 : lam ≠ 0)
    (hgood : ∀ t : ℂ, 1 + 2 * t ^ (m + 1) ≠ 0 → gmPoly m (lam : ℂ) t = 0 →
      KmTilde m (xParam m t) (yParam m t) ≠ 0 ∧
      (∀ q : ℚ, 0 ≤ q →
        divYm m (xParam m t) (yParam m t) / KmTilde m (xParam m t) (yParam m t) - 1 ≠ (q : ℂ)))
    (x₀ y₀ : ℂ) (hxy : x₀ ≠ 0 ∨ y₀ ≠ 0) (hf : fmPoly m x₀ y₀ = 0)
    (hsing : (foliationFm m hm lam).IsSingularAt ![x₀, y₀, 1]) :
    (foliationFm m hm lam).IsNonDicriticalAt ![x₀, y₀, 1] := by
  have hP0 : PmVec m (lam : ℂ) x₀ y₀ = 0 := by
    have h := hsing.2.2.1
    rw [(foliationFm_eval_one hm lam x₀ y₀).2.1, neg_eq_zero] at h
    exact h
  have hQ0 : QmVec m (lam : ℂ) x₀ y₀ = 0 := by
    have h := hsing.2.1
    rw [(foliationFm_eval_one hm lam x₀ y₀).1] at h
    exact h
  obtain ⟨h00, hy0⟩ | ⟨t, hden, rfl, rfl⟩ := lemma_5_2_param_surjective hm x₀ y₀ hxy hf
  · exfalso
    rw [h00, hy0] at hP0
    exact (lemma_5_3_Pm_Qm_coprime hm (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam0)).1.2 hP0
  · have hx_ne : xParam m t ≠ 0 := by
      intro h0
      have hy0' : yParam m t = 0 := by unfold yParam; rw [h0, mul_zero]
      exact hxy.elim (fun h ↦ h h0) (fun h ↦ h hy0')
    have hgm0 : gmPoly m (lam : ℂ) t = 0 := by
      by_cases hy_eq : yParam m t - (m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)) = 0
      · have hy_val : yParam m t = (m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)) := sub_eq_zero.mp hy_eq
        have hxm_ne : xParam m t + (m : ℂ) / ((m + 1 : ℕ) : ℂ) ≠ 0 := by
          intro h0
          have hx_val : xParam m t = -(m : ℂ) / ((m + 1 : ℕ) : ℂ) := by linear_combination h0
          rw [hx_val, hy_val] at hf
          exact fmPoly_special_ne_zero hm hf
        have hQfac := (prop_5_4_param_factorization hm (lam : ℂ) t hden).2
        rw [hQ0] at hQfac
        exact (mul_eq_zero.mp hQfac.symm).resolve_left
          (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx_ne) hxm_ne)
            (div_ne_zero hx_ne (mul_ne_zero (by norm_num) hden)))
      · by_cases ht0 : t = 0
        · subst ht0
          have hQ0' := hQ0
          simp only [xParam, yParam, zero_pow (by omega : m ≠ 0), zero_pow (by omega : m + 1 ≠ 0),
            zero_sub, mul_zero, add_zero, div_one, QmVec, fmDx] at hQ0'
          have hpm : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m - 1) * (-1) := by
            rw [← pow_succ, show m - 1 + 1 = m by omega]
          rw [hpm] at hQ0'
          have hpow : (-1 : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          exfalso; apply hpow; push_cast at hQ0'; linear_combination -hQ0'
        · have hPfac := (prop_5_4_param_factorization hm (lam : ℂ) t hden).1
          rw [hP0] at hPfac
          exact (mul_eq_zero.mp hPfac.symm).resolve_left
            (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hx_ne)) hy_eq)
              (div_ne_zero (pow_ne_zero _ ht0) hden))
    obtain ⟨hKm_ne, hnonres⟩ := hgood t hden hgm0
    let x₁ := xParam m t
    let y₁ := yParam m t
    let M : Matrix (Fin 3) (Fin 3) ℂ := ![![1, 0, x₁], ![0, 1, y₁], ![0, 0, 1]]
    have hMdet : M.det = 1 := by
      rw [Matrix.det_fin_three]; simp [M]
    refine ⟨M, by rw [hMdet]; exact isUnit_one, fun i ↦ by fin_cases i <;> rfl, ?_⟩
    have hsubst : ∀ u : Fin 2 → ℂ,
        (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i)) = ![u 0 + x₁, u 1 + y₁, 1] := by
      intro u; funext i; fin_cases i <;> simp [chartLinearSubst, M]
    have hchartA : (foliationFm m hm lam).chartA M =
        mvPolyToPowerSeries (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
          (qmMv m lam)) := by
      unfold HomogOneForm.chartA
      congr 1
      apply MvPolynomial.funext
      intro u
      have hM00 : M 0 0 = 1 := rfl
      have hM10 : M 1 0 = 0 := rfl
      have hM20 : M 2 0 = 0 := rfl
      simp only [map_add, map_mul, MvPolynomial.eval_C, hM00, hM10, hM20, zero_mul, add_zero,
        one_mul, eval_aeval_eq]
      have harg : (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i)) = ![u 0 + x₁, u 1 + y₁, 1] :=
        hsubst u
      have hL : MvPolynomial.eval (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i))
          (foliationFm m hm lam).A = QmVec m (lam : ℂ) (u 0 + x₁) (u 1 + y₁) := by
        rw [harg, (foliationFm_eval_one hm lam (u 0 + x₁) (u 1 + y₁)).1]
      have hR : MvPolynomial.eval (fun i ↦ MvPolynomial.eval u
          (![MvPolynomial.X 0 + MvPolynomial.C x₁,
             MvPolynomial.X 1 + MvPolynomial.C y₁] i)) (qmMv m lam) =
          QmVec m (lam : ℂ) (u 0 + x₁) (u 1 + y₁) := by
        have hv : (fun i ↦ MvPolynomial.eval u
            (![MvPolynomial.X 0 + MvPolynomial.C x₁,
               MvPolynomial.X 1 + MvPolynomial.C y₁] i)) = ![u 0 + x₁, u 1 + y₁] := by
          funext i; fin_cases i <;> simp
        rw [hv, eval_qmMv hm]
      exact hL.trans hR.symm
    have hchartB : (foliationFm m hm lam).chartB M =
        mvPolyToPowerSeries (-MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
          (pmMv m lam)) := by
      unfold HomogOneForm.chartB
      congr 1
      apply MvPolynomial.funext
      intro u
      have hM01 : M 0 1 = 0 := rfl
      have hM11 : M 1 1 = 1 := rfl
      have hM21 : M 2 1 = 0 := rfl
      simp only [map_add, map_neg, map_mul, MvPolynomial.eval_C, hM01, hM11, hM21, zero_mul,
        zero_add, add_zero, one_mul, eval_aeval_eq]
      have harg : (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i)) = ![u 0 + x₁, u 1 + y₁, 1] :=
        hsubst u
      have hL : MvPolynomial.eval (fun i ↦ MvPolynomial.eval u (chartLinearSubst M i))
          (foliationFm m hm lam).B = -PmVec m (lam : ℂ) (u 0 + x₁) (u 1 + y₁) := by
        rw [harg, (foliationFm_eval_one hm lam (u 0 + x₁) (u 1 + y₁)).2.1]
      have hR : -(MvPolynomial.eval (fun i ↦ MvPolynomial.eval u
          (![MvPolynomial.X 0 + MvPolynomial.C x₁,
             MvPolynomial.X 1 + MvPolynomial.C y₁] i)) (pmMv m lam)) =
          -PmVec m (lam : ℂ) (u 0 + x₁) (u 1 + y₁) := by
        have hv : (fun i ↦ MvPolynomial.eval u
            (![MvPolynomial.X 0 + MvPolynomial.C x₁,
               MvPolynomial.X 1 + MvPolynomial.C y₁] i)) = ![u 0 + x₁, u 1 + y₁] := by
          funext i; fin_cases i <;> simp
        rw [hv, eval_pmMv hm]
      exact hL.trans hR.symm
    rw [hchartA, hchartB, mvPolyToPowerSeries_neg']
    have hca := linear_coeffs_mvShift (qmMv m lam) x₁ y₁
    have hcb := linear_coeffs_mvShift (pmMv m lam) x₁ y₁
    have ha0 : constantCoeff (mvPolyToPowerSeries (MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
        (qmMv m lam))) = 0 := by
      rw [hca.1, eval_qmMv hm]; exact hQ0
    have hb0 : constantCoeff (-mvPolyToPowerSeries (MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
        (pmMv m lam))) = 0 := by
      rw [map_neg, hcb.1, eval_pmMv hm, hP0, neg_zero]
    -- Differentiate `P_m f_x + Q_m f_y = K_m f` to get `(tr J - K) * K = det J`.
    have hcof_poly : pmMv m lam * MvPolynomial.pderiv 0 (fmMv m) +
        qmMv m lam * MvPolynomial.pderiv 1 (fmMv m) = kmMv m lam * fmMv m := by
      apply MvPolynomial.funext
      intro v
      have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
      simp only [map_add, map_mul]
      rw [← hv, eval_pmMv hm, eval_qmMv hm, eval_kmMv,
        (pderiv_fmMv hm (v 0) (v 1)).1, (pderiv_fmMv hm (v 0) (v 1)).2]
      have hfm : MvPolynomial.eval ![v 0, v 1] (fmMv m) = fmPoly m (v 0) (v 1) := by
        simp only [fmMv, fmPoly, map_add, map_sub, map_mul, map_pow, map_ofNat,
          MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hfm]
      exact (lemma_5_3_foliation_Fm_cofactor_origin hm).1 (lam : ℂ) (v 0) (v 1)
    have hpd0 := congr_arg (MvPolynomial.eval ![x₁, y₁] ∘ MvPolynomial.pderiv 0) hcof_poly
    have hpd1 := congr_arg (MvPolynomial.eval ![x₁, y₁] ∘ MvPolynomial.pderiv 1) hcof_poly
    simp only [Function.comp_apply, map_add, MvPolynomial.pderiv_mul, map_mul] at hpd0 hpd1
    rw [eval_pmMv hm, eval_qmMv hm, eval_kmMv, hP0, hQ0, zero_mul, zero_mul, add_zero, add_zero,
      (pderiv_fmMv hm x₁ y₁).1, (pderiv_fmMv hm x₁ y₁).2] at hpd0 hpd1
    have hfm_xy : MvPolynomial.eval ![x₁, y₁] (fmMv m) = 0 := by
      simp only [fmMv, map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hf
    rw [hfm_xy, mul_zero, zero_add] at hpd0 hpd1
    set px := MvPolynomial.eval ![x₁, y₁] (MvPolynomial.pderiv 0 (pmMv m lam))
    set py := MvPolynomial.eval ![x₁, y₁] (MvPolynomial.pderiv 1 (pmMv m lam))
    set qx := MvPolynomial.eval ![x₁, y₁] (MvPolynomial.pderiv 0 (qmMv m lam))
    set qy := MvPolynomial.eval ![x₁, y₁] (MvPolynomial.pderiv 1 (qmMv m lam))
    set fx := fmDx m x₁ y₁
    set fy := fmDy m x₁ y₁
    set K := KmCof m (lam : ℂ) x₁ y₁
    have hgrad_ne : fx ≠ 0 ∨ fy ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact (lemma_5_2_curve_Cm_geometry hm).2 x₁ y₁ hxy hnot.1 hnot.2 hf
    have hchar : (px + qy - K) * K = px * qy - py * qx := by
      have hdet_eq : ((px - K) * (qy - K) - py * qx) = 0 := by
        rcases hgrad_ne with hfx | hfy
        · have hmul : ((px - K) * (qy - K) - py * qx) * fx = 0 := by
            linear_combination (qy - K) * hpd0 - qx * hpd1
          exact (mul_eq_zero.mp hmul).resolve_right hfx
        · have hmul : ((px - K) * (qy - K) - py * qx) * fy = 0 := by
            linear_combination (px - K) * hpd1 - py * hpd0
          exact (mul_eq_zero.mp hmul).resolve_right hfy
      linear_combination -hdet_eq
    have htr_eq : px + qy = (lam : ℂ) * divYm m x₁ y₁ := by
      have h := div_pmMv_qmMv hm lam x₁ y₁
      simpa [px, qy, map_add] using h
    have hK_eq : K = (lam : ℂ) * KmTilde m x₁ y₁ := by
      unfold K KmCof KmTilde
      ring
    set μ₁ : ℂ := (lam : ℂ) * (divYm m x₁ y₁ - KmTilde m x₁ y₁)
    set μ₂ : ℂ := (lam : ℂ) * KmTilde m x₁ y₁
    have hsum : μ₁ + μ₂ =
        -(coeff (Finsupp.single 0 1) (-mvPolyToPowerSeries (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
          (pmMv m lam)))) +
        coeff (Finsupp.single 1 1) (mvPolyToPowerSeries (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
          (qmMv m lam))) := by
      rw [map_neg, neg_neg, hcb.2.1, hca.2.2]
      change μ₁ + μ₂ = px + qy
      rw [htr_eq]
      dsimp [μ₁, μ₂]; ring
    have hprod : μ₁ * μ₂ =
        (-(coeff (Finsupp.single 0 1) (-mvPolyToPowerSeries (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
          (pmMv m lam))))) *
        coeff (Finsupp.single 1 1) (mvPolyToPowerSeries (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
          (qmMv m lam))) -
        (-(coeff (Finsupp.single 1 1) (-mvPolyToPowerSeries (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
          (pmMv m lam))))) *
        coeff (Finsupp.single 0 1) (mvPolyToPowerSeries (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C x₁, MvPolynomial.X 1 + MvPolynomial.C y₁]
          (qmMv m lam))) := by
      rw [map_neg, map_neg, neg_neg, neg_neg, hcb.2.1, hcb.2.2, hca.2.1, hca.2.2]
      change μ₁ * μ₂ = px * qy - py * qx
      rw [← hchar, htr_eq, hK_eq]
      dsimp [μ₁, μ₂]; ring
    have hres : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → (s : ℂ) * μ₁ ≠ (r : ℂ) * μ₂ := by
      intro r s hr hs hEq
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0
      have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hEq' : (lam : ℂ) * ((s : ℂ) * (divYm m x₁ y₁ - KmTilde m x₁ y₁) -
          (r : ℂ) * KmTilde m x₁ y₁) = 0 := by
        dsimp [μ₁, μ₂] at hEq; linear_combination hEq
      have h0 := (mul_eq_zero.mp hEq').resolve_left hlamC
      have hq : divYm m x₁ y₁ / KmTilde m x₁ y₁ - 1 = (((r : ℚ) / (s : ℚ) : ℚ) : ℂ) := by
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_sub_one hKm_ne,
          div_eq_div_iff hKm_ne hsC]
        linear_combination h0
      exact hnonres ((r : ℚ) / (s : ℚ)) (by positivity) hq
    exact isNonDicriticalGerm_of_eigenvalues _ _ ha0 hb0 μ₁ μ₂ hsum hprod hres

end LogarithmicRigidity
