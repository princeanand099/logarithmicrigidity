/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity.Section4HarnackCurveOdd

/-!
# Section 4: Even-Degree Harnack Curve Core Engine (Log-Ratio & Collar Constructors)

Provides the reusable polynomial definitions and `SmoothOval` constructors for even degrees
`m = 2k ≥ 4`:
1. `evenSupport m`, `evenViroSign`, `evenQMod`, `evenViroPoly`: the modified hexagonal Viro
   polynomial dropping odd boundary lattice points and adding a `+1/4` boundary weight bump.
2. `smoothOval_of_hexStar_ratio`: constructs a `SmoothOval f` on a hexagonal star annulus
   `[r_min, R]` from a positive-sum splitting `sgn * f = f_opp - f_same` using the ratio
   `φ = f_opp / f_same - 1`, whose derivative depends only on the translation-invariant
   softmax difference `E_opp[⟨p, u⟩_Q] - E_same[⟨p, u⟩_Q]`.
3. `smoothOval_of_collar_ratio`: constructs a `SmoothOval f` in the first quadrant `(0, ∞)²`
   along a smooth `2π`-periodic outward collar `p(s, θ) = p₀(θ) + s * n(θ)` for `s ∈ [0, s_max]`,
   proving nonzero signed area by two linear homotopies from the barycenter to `p₀` and from
   `p₀` to `p(s_fn(θ), θ)`.
-/

namespace LogarithmicRigidity

open MvPolynomial

/-! ## 1. Even-Degree Modified Hexagonal Viro Polynomial -/

/-- Support `S_m` for even `m`: all `(i, j)` with `i + j ≤ m` excluding odd boundary points. -/
def evenSupport (m : ℕ) : Finset (ℕ × ℕ) :=
  (hexTri m).filter (fun p ↦
    (p.1 = 0 → Even p.2) ∧ (p.2 = 0 → Even p.1) ∧ (p.1 + p.2 = m → Even p.1))

lemma mem_evenSupport {m : ℕ} {p : ℕ × ℕ} :
    p ∈ evenSupport m ↔
      p.1 + p.2 ≤ m ∧ (p.1 = 0 → Even p.2) ∧ (p.2 = 0 → Even p.1) ∧ (p.1 + p.2 = m → Even p.1) := by
  simp only [evenSupport, Finset.mem_filter, mem_hexTri]

lemma evenSupport_subset_hexTri (m : ℕ) : evenSupport m ⊆ hexTri m :=
  Finset.filter_subset _ _

lemma evenSupport_card_le (m : ℕ) : (evenSupport m).card ≤ (m + 1) ^ 2 :=
  le_trans (Finset.card_le_card (evenSupport_subset_hexTri m)) (hexTri_card_le m)

lemma hexInt_subset_evenSupport (m : ℕ) : hexInt m ⊆ evenSupport m := by
  intro p hp
  rw [mem_hexInt] at hp
  rw [mem_evenSupport]
  refine ⟨by omega, ?_, ?_, ?_⟩ <;> intro h <;> omega

/-- Sign function for even `m`: `+1` if both `i` and `j` are even, `-1` otherwise. -/
def evenViroSign (i j : ℕ) : ℝ :=
  if Even i ∧ Even j then 1 else -1

/-- Boundary indicator bump: `1/4` on `∂Δ_m`, `0` in the interior. -/
noncomputable def evenBdyBump (m i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 ∨ i + j = m then (1 / 4 : ℝ) else 0

/-- Modified quadratic weight `q_mod(i, j) = hexQ i j + evenBdyBump m i j`. -/
noncomputable def evenQMod (m i j : ℕ) : ℝ :=
  hexQ (i : ℝ) (j : ℝ) + evenBdyBump m i j

lemma evenBdyBump_nonneg (m i j : ℕ) : 0 ≤ evenBdyBump m i j := by
  unfold evenBdyBump; split_ifs <;> norm_num

lemma evenBdyBump_interior {m i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j ≤ m - 1) :
    evenBdyBump m i j = 0 := by
  unfold evenBdyBump
  rw [ite_eq_right]; omega

/-- Modified hexagonal Viro polynomial for even degree `m ≥ 4`. -/
noncomputable def evenViroPoly (m : ℕ) (L : ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ p ∈ evenSupport m,
    C (evenViroSign p.1 p.2 * Real.exp (-L * evenQMod m p.1 p.2)) *
      (X 0) ^ p.1 * (X 1) ^ p.2

lemma evenViroPoly_totalDegree_le (m : ℕ) (L : ℝ) :
    (evenViroPoly m L).totalDegree ≤ m := by
  unfold evenViroPoly
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro p hp
  rw [mem_evenSupport] at hp
  have h1 : (C (evenViroSign p.1 p.2 * Real.exp (-L * evenQMod m p.1 p.2)) *
      (X 0 : MvPolynomial (Fin 2) ℝ) ^ p.1).totalDegree ≤ p.1 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
  have h2 : ((X 1 : MvPolynomial (Fin 2) ℝ) ^ p.2).totalDegree ≤ p.2 :=
    le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)

lemma Hnodal_even {m : ℕ} (heven : Even m) : Hnodal m = (m - 1) * (m - 2) / 2 + 1 := by
  unfold Hnodal aVal
  rw [ite_eq_left heven]

/-- Effective sign of monomial `(i, j)` in quadrant `((-1)^j₀, (-1)^i₀)` relative to `(i₀, j₀)`. -/
def evenEffSign (i₀ j₀ i j : ℕ) : ℝ :=
  -(evenViroSign i₀ j₀ * (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀)) *
    evenViroSign i j * (-1 : ℝ) ^ (j₀ * i + i₀ * j)

lemma evenEffSign_eq_oddEffSign (i₀ j₀ i j : ℕ) :
    evenEffSign i₀ j₀ i j = oddEffSign i₀ j₀ i j := by
  unfold evenEffSign oddEffSign evenViroSign oddViroSign
  split_ifs <;> ring

lemma evenEffSign_parity (i₀ j₀ i j : ℕ) :
    evenEffSign i₀ j₀ i j =
      if (Even i ↔ Even i₀) ∧ (Even j ↔ Even j₀) then -1 else 1 := by
  rw [evenEffSign_eq_oddEffSign]
  have hpow0 : (-1 : ℝ) ^ (j₀ * i₀ + i₀ * j₀) = 1 :=
    Even.neg_one_pow ⟨i₀ * j₀, by ring⟩
  have hpow1 : (-1 : ℝ) ^ (j₀ * i + i₀ * j) =
      ((-1 : ℝ) ^ j₀) ^ i * ((-1 : ℝ) ^ i₀) ^ j := by
    rw [pow_add, pow_mul, pow_mul]
  unfold oddEffSign oddViroSign
  rw [hpow0, hpow1]
  rcases Nat.even_or_odd i₀ with hi₀ | hi₀ <;>
  rcases Nat.even_or_odd j₀ with hj₀ | hj₀ <;>
  rcases Nat.even_or_odd i with hi | hi <;>
  rcases Nat.even_or_odd j with hj | hj <;>
  simp [hi₀, hj₀, hi, hj, hi₀.neg_one_pow, hj₀.neg_one_pow, hi.neg_one_pow, hj.neg_one_pow,
    Nat.not_even_iff_odd.mpr]

/-- Every non-`(Even, Even)` point in `evenSupport m` (for even `m`) is strictly interior. -/
lemma evenSupport_interior_of_sign_neg {m : ℕ} (heven : Even m) {p : ℕ × ℕ}
    (hp : p ∈ evenSupport m) (hneg : evenViroSign p.1 p.2 = -1) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ m - 1 := by
  rw [mem_evenSupport] at hp
  have hnot : ¬ (Even p.1 ∧ Even p.2) := by
    intro h; unfold evenViroSign at hneg; rw [ite_eq_left h] at hneg; norm_num at hneg
  refine ⟨?_, ?_, ?_⟩
  · by_contra h0; push Not at h0
    have hp1 : p.1 = 0 := by omega
    exact hnot ⟨by rw [hp1]; exact ⟨0, rfl⟩, hp.2.1 hp1⟩
  · by_contra h0; push Not at h0
    have hp2 : p.2 = 0 := by omega
    exact hnot ⟨hp.2.2.1 hp2, by rw [hp2]; exact ⟨0, rfl⟩⟩
  · by_contra h0; push Not at h0
    have hp12 : p.1 + p.2 = m := by omega
    have h1 : Even p.1 := hp.2.2.2 hp12
    have h2 : Even p.2 := by
      rcases heven with ⟨k, hk⟩
      rcases h1 with ⟨a, ha⟩
      exact ⟨k - a, by omega⟩
    exact hnot ⟨h1, h2⟩

/-! ## 2. Ratio-Based `SmoothOval` Constructor on Hexagonal Star Annulus -/

private noncomputable def ratioPsi (σx σy L cα cβ θ r : ℝ) : ℝ × ℝ :=
  hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)

private noncomputable def ratioEval (f : MvPolynomial (Fin 2) ℝ) (σx σy L cα cβ θ r : ℝ) : ℝ :=
  MvPolynomial.eval ![(ratioPsi σx σy L cα cβ θ r).1, (ratioPsi σx σy L cα cβ θ r).2] f

private noncomputable def ratioDr (f : MvPolynomial (Fin 2) ℝ) (σx σy L cα cβ θ r : ℝ) : ℝ :=
  MvPolynomial.eval ![(ratioPsi σx σy L cα cβ θ r).1, (ratioPsi σx σy L cα cβ θ r).2] (pderiv 0 f) *
    ((ratioPsi σx σy L cα cβ θ r).1 * (L * (2 * hexDirA θ + hexDirB θ))) +
  MvPolynomial.eval ![(ratioPsi σx σy L cα cβ θ r).1, (ratioPsi σx σy L cα cβ θ r).2] (pderiv 1 f) *
    ((ratioPsi σx σy L cα cβ θ r).2 * (L * (hexDirA θ + 2 * hexDirB θ)))

private noncomputable def ratioDθ (f : MvPolynomial (Fin 2) ℝ) (σx σy L cα cβ θ r : ℝ) : ℝ :=
  MvPolynomial.eval ![(ratioPsi σx σy L cα cβ θ r).1, (ratioPsi σx σy L cα cβ θ r).2] (pderiv 0 f) *
    ((ratioPsi σx σy L cα cβ θ r).1 * (L * r * (2 * hexDirA' θ + hexDirB' θ))) +
  MvPolynomial.eval ![(ratioPsi σx σy L cα cβ θ r).1, (ratioPsi σx σy L cα cβ θ r).2] (pderiv 1 f) *
    ((ratioPsi σx σy L cα cβ θ r).2 * (L * r * (hexDirA' θ + 2 * hexDirB' θ)))

private noncomputable def ratioPhi (f_opp f_same : MvPolynomial (Fin 2) ℝ)
    (σx σy L cα cβ θ r : ℝ) : ℝ :=
  ratioEval f_opp σx σy L cα cβ θ r / ratioEval f_same σx σy L cα cβ θ r - 1

private noncomputable def ratioPhiR (f_opp f_same : MvPolynomial (Fin 2) ℝ)
    (σx σy L cα cβ θ r : ℝ) : ℝ :=
  (ratioDr f_opp σx σy L cα cβ θ r * ratioEval f_same σx σy L cα cβ θ r -
   ratioEval f_opp σx σy L cα cβ θ r * ratioDr f_same σx σy L cα cβ θ r) /
  (ratioEval f_same σx σy L cα cβ θ r) ^ 2

private noncomputable def ratioPhiΘ (f_opp f_same : MvPolynomial (Fin 2) ℝ)
    (σx σy L cα cβ θ r : ℝ) : ℝ :=
  (ratioDθ f_opp σx σy L cα cβ θ r * ratioEval f_same σx σy L cα cβ θ r -
   ratioEval f_opp σx σy L cα cβ θ r * ratioDθ f_same σx σy L cα cβ θ r) /
  (ratioEval f_same σx σy L cα cβ θ r) ^ 2

set_option maxHeartbeats 800000 in
-- algebraic/analytic elaboration budget
private lemma ratioPhi_cont_and_derivs (f_opp f_same : MvPolynomial (Fin 2) ℝ)
    (σx σy L cα cβ : ℝ)
    (hsame_pos : ∀ θ r : ℝ, 0 < ratioEval f_same σx σy L cα cβ θ r) :
    Continuous (fun p : ℝ × ℝ ↦ ratioPhi f_opp f_same σx σy L cα cβ p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ ratioPhiR f_opp f_same σx σy L cα cβ p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ ratioPhiΘ f_opp f_same σx σy L cα cβ p.1 p.2) ∧
    (∀ θ r, HasDerivAt (fun u ↦ ratioPhi f_opp f_same σx σy L cα cβ θ u)
      (ratioPhiR f_opp f_same σx σy L cα cβ θ r) r) ∧
    (∀ θ r, HasDerivAt (fun t ↦ ratioPhi f_opp f_same σx σy L cα cβ t r)
      (ratioPhiΘ f_opp f_same σx σy L cα cβ θ r) θ) := by
  let Ψ := ratioPsi σx σy L cα cβ
  let A := ratioEval f_opp σx σy L cα cβ
  let B := ratioEval f_same σx σy L cα cβ
  let A_r := ratioDr f_opp σx σy L cα cβ
  let B_r := ratioDr f_same σx σy L cα cβ
  let A_θ := ratioDθ f_opp σx σy L cα cβ
  let B_θ := ratioDθ f_same σx σy L cα cβ
  have hB_ne : ∀ θ r, B θ r ≠ 0 := fun θ r ↦ ne_of_gt (hsame_pos θ r)
  have hDA_cont : Continuous hexDirA :=
    Real.continuous_cos.sub (Real.continuous_sin.div_const _)
  have hDB_cont : Continuous hexDirB :=
    (continuous_const.mul Real.continuous_sin).div_const _
  have hDA'_cont : Continuous hexDirA' :=
    Real.continuous_sin.neg.sub (Real.continuous_cos.div_const _)
  have hDB'_cont : Continuous hexDirB' :=
    (continuous_const.mul Real.continuous_cos).div_const _
  have hΨ_cont : Continuous (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) := by
    have hα : Continuous (fun p : ℝ × ℝ ↦ cα + p.2 * hexDirA p.1) :=
      continuous_const.add (continuous_snd.mul (hDA_cont.comp continuous_fst))
    have hβ : Continuous (fun p : ℝ × ℝ ↦ cβ + p.2 * hexDirB p.1) :=
      continuous_const.add (continuous_snd.mul (hDB_cont.comp continuous_fst))
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul hα).add hβ)))).prodMk
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (hα.add (continuous_const.mul hβ)))))
  have hA_cont : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2) :=
    (continuous_eval_mv2 f_opp).comp hΨ_cont
  have hB_cont : Continuous (fun p : ℝ × ℝ ↦ B p.1 p.2) :=
    (continuous_eval_mv2 f_same).comp hΨ_cont
  have hφ_cont : Continuous (fun p : ℝ × ℝ ↦ ratioPhi f_opp f_same σx σy L cα cβ p.1 p.2) :=
    (hA_cont.div hB_cont (fun p ↦ hB_ne p.1 p.2)).sub continuous_const
  have hAr_cont : Continuous (fun p : ℝ × ℝ ↦ A_r p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 f_opp)).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 f_opp)).comp hΨ_cont
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul
      (continuous_const.mul ((continuous_const.mul (hDA_cont.comp continuous_fst)).add
        (hDB_cont.comp continuous_fst))))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul
        (continuous_const.mul ((hDA_cont.comp continuous_fst).add
          (continuous_const.mul (hDB_cont.comp continuous_fst))))))
  have hBr_cont : Continuous (fun p : ℝ × ℝ ↦ B_r p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 f_same)).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 f_same)).comp hΨ_cont
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul
      (continuous_const.mul ((continuous_const.mul (hDA_cont.comp continuous_fst)).add
        (hDB_cont.comp continuous_fst))))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul
        (continuous_const.mul ((hDA_cont.comp continuous_fst).add
          (continuous_const.mul (hDB_cont.comp continuous_fst))))))
  have hAθ_cont : Continuous (fun p : ℝ × ℝ ↦ A_θ p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 f_opp)).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 f_opp)).comp hΨ_cont
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul
      ((continuous_const.mul continuous_snd).mul
        ((continuous_const.mul (hDA'_cont.comp continuous_fst)).add
          (hDB'_cont.comp continuous_fst))))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul
        ((continuous_const.mul continuous_snd).mul
          ((hDA'_cont.comp continuous_fst).add
            (continuous_const.mul (hDB'_cont.comp continuous_fst))))))
  have hBθ_cont : Continuous (fun p : ℝ × ℝ ↦ B_θ p.1 p.2) := by
    have hf0 := (continuous_eval_mv2 (pderiv 0 f_same)).comp hΨ_cont
    have hf1 := (continuous_eval_mv2 (pderiv 1 f_same)).comp hΨ_cont
    exact (hf0.mul ((continuous_fst.comp hΨ_cont).mul
      ((continuous_const.mul continuous_snd).mul
        ((continuous_const.mul (hDA'_cont.comp continuous_fst)).add
          (hDB'_cont.comp continuous_fst))))).add
      (hf1.mul ((continuous_snd.comp hΨ_cont).mul
        ((continuous_const.mul continuous_snd).mul
          ((hDA'_cont.comp continuous_fst).add
            (continuous_const.mul (hDB'_cont.comp continuous_fst))))))
  have hφ_r_cont : Continuous (fun p : ℝ × ℝ ↦ ratioPhiR f_opp f_same σx σy L cα cβ p.1 p.2) :=
    ((hAr_cont.mul hB_cont).sub (hA_cont.mul hBr_cont)).div (hB_cont.pow 2)
      (fun p ↦ pow_ne_zero 2 (hB_ne p.1 p.2))
  have hφ_θ_cont : Continuous (fun p : ℝ × ℝ ↦ ratioPhiΘ f_opp f_same σx σy L cα cβ p.1 p.2) :=
    ((hAθ_cont.mul hB_cont).sub (hA_cont.mul hBθ_cont)).div (hB_cont.pow 2)
      (fun p ↦ pow_ne_zero 2 (hB_ne p.1 p.2))
  have hφ_dr : ∀ θ r, HasDerivAt (fun u ↦ ratioPhi f_opp f_same σx σy L cα cβ θ u)
      (ratioPhiR f_opp f_same σx σy L cα cβ θ r) r := fun θ r ↦ by
    have hx : HasDerivAt (fun u ↦ (Ψ θ u).1)
        ((Ψ θ r).1 * (L * (2 * hexDirA θ + hexDirB θ))) r := by
      have hlin : HasDerivAt (fun u ↦ L * (2 * (cα + u * hexDirA θ) + (cβ + u * hexDirB θ)))
          (L * (2 * hexDirA θ + hexDirB θ)) r := by
        have h1 := (((hasDerivAt_id r).mul_const (hexDirA θ)).const_add cα).const_mul 2
        have h2 := ((hasDerivAt_id r).mul_const (hexDirB θ)).const_add cβ
        have h3 := (h1.add h2).const_mul L
        simpa [Pi.add_apply, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm] using h3
      have hexp := hlin.exp.const_mul σx
      have hfn : (fun u ↦ (Ψ θ u).1) = (fun u ↦ σx * Real.exp (L * (2 * (cα + u * hexDirA θ) + (cβ + u * hexDirB θ)))) := by
        ext u; simp [Ψ, ratioPsi, hexLogMap]
      rw [hfn]; convert hexp using 1; simp [Ψ, ratioPsi, hexLogMap]; ring
    have hy : HasDerivAt (fun u ↦ (Ψ θ u).2)
        ((Ψ θ r).2 * (L * (hexDirA θ + 2 * hexDirB θ))) r := by
      have hlin : HasDerivAt (fun u ↦ L * ((cα + u * hexDirA θ) + 2 * (cβ + u * hexDirB θ)))
          (L * (hexDirA θ + 2 * hexDirB θ)) r := by
        have h1 := ((hasDerivAt_id r).mul_const (hexDirA θ)).const_add cα
        have h2 := (((hasDerivAt_id r).mul_const (hexDirB θ)).const_add cβ).const_mul 2
        have h3 := (h1.add h2).const_mul L
        simpa [Pi.add_apply, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm] using h3
      have hexp := hlin.exp.const_mul σy
      have hfn : (fun u ↦ (Ψ θ u).2) = (fun u ↦ σy * Real.exp (L * ((cα + u * hexDirA θ) + 2 * (cβ + u * hexDirB θ)))) := by
        ext u; simp [Ψ, ratioPsi, hexLogMap]
      rw [hfn]; convert hexp using 1; simp [Ψ, ratioPsi, hexLogMap]; ring
    have hAd := hasDerivAt_eval_mv2 f_opp hx hy
    have hBd := hasDerivAt_eval_mv2 f_same hx hy
    exact (hAd.div hBd (hB_ne θ r)).sub_const 1
  have hφ_dθ : ∀ θ r, HasDerivAt (fun t ↦ ratioPhi f_opp f_same σx σy L cα cβ t r)
      (ratioPhiΘ f_opp f_same σx σy L cα cβ θ r) θ := fun θ r ↦ by
    have hx : HasDerivAt (fun t ↦ (Ψ t r).1)
        ((Ψ θ r).1 * (L * r * (2 * hexDirA' θ + hexDirB' θ))) θ := by
      have hlin : HasDerivAt (fun t ↦ L * (2 * (cα + r * hexDirA t) + (cβ + r * hexDirB t)))
          (L * r * (2 * hexDirA' θ + hexDirB' θ)) θ := by
        have h1 := (((hasDerivAt_hexDirA θ).const_mul r).const_add cα).const_mul 2
        have h2 := ((hasDerivAt_hexDirB θ).const_mul r).const_add cβ
        have h3 := (h1.add h2).const_mul L
        convert h3 using 1
        · ring
      have hexp := hlin.exp.const_mul σx
      have hfn : (fun t ↦ (Ψ t r).1) = (fun t ↦ σx * Real.exp (L * (2 * (cα + r * hexDirA t) + (cβ + r * hexDirB t)))) := by
        ext t; simp [Ψ, ratioPsi, hexLogMap]
      rw [hfn]; convert hexp using 1; simp [Ψ, ratioPsi, hexLogMap]; ring
    have hy : HasDerivAt (fun t ↦ (Ψ t r).2)
        ((Ψ θ r).2 * (L * r * (hexDirA' θ + 2 * hexDirB' θ))) θ := by
      have hlin : HasDerivAt (fun t ↦ L * ((cα + r * hexDirA t) + 2 * (cβ + r * hexDirB t)))
          (L * r * (hexDirA' θ + 2 * hexDirB' θ)) θ := by
        have h1 := ((hasDerivAt_hexDirA θ).const_mul r).const_add cα
        have h2 := (((hasDerivAt_hexDirB θ).const_mul r).const_add cβ).const_mul 2
        have h3 := (h1.add h2).const_mul L
        convert h3 using 1
        · ring
      have hexp := hlin.exp.const_mul σy
      have hfn : (fun t ↦ (Ψ t r).2) = (fun t ↦ σy * Real.exp (L * ((cα + r * hexDirA t) + 2 * (cβ + r * hexDirB t)))) := by
        ext t; simp [Ψ, ratioPsi, hexLogMap]
      rw [hfn]; convert hexp using 1; simp [Ψ, ratioPsi, hexLogMap]; ring
    have hAd := hasDerivAt_eval_mv2 f_opp hx hy
    have hBd := hasDerivAt_eval_mv2 f_same hx hy
    exact (hAd.div hBd (hB_ne θ r)).sub_const 1
  exact ⟨hφ_cont, hφ_r_cont, hφ_θ_cont, hφ_dr, hφ_dθ⟩

/-- Abstract continuity and implicit-function differentiability for a monotone root `r_fn`
of `φ θ r = 0` in `(r_min, R)`. Keeping `φ, φ_θ, φ_r, r_fn` abstract avoids unfolding `ratioPhi`
during kernel `whnf`. -/
private lemma implicit_root_continuous_and_deriv
    (φ φ_θ φ_r : ℝ → ℝ → ℝ) (r_min R : ℝ) (r_fn : ℝ → ℝ)
    (hφ_cont : Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2))
    (hφ_r_cont : Continuous (fun p : ℝ × ℝ ↦ φ_r p.1 p.2))
    (hφ_θ_cont : Continuous (fun p : ℝ × ℝ ↦ φ_θ p.1 p.2))
    (hφ_dr : ∀ θ r, HasDerivAt (fun r' ↦ φ θ r') (φ_r θ r) r)
    (hφ_dθ : ∀ θ r, HasDerivAt (fun θ' ↦ φ θ' r) (φ_θ θ r) θ)
    (hφ_r_pos : ∀ θ, ∀ r ∈ Set.Icc r_min R, 0 < φ_r θ r)
    (hmono : ∀ θ, StrictMonoOn (fun r ↦ φ θ r) (Set.Icc r_min R))
    (hr_mem : ∀ θ, r_fn θ ∈ Set.Ioo r_min R)
    (hr_zero : ∀ θ, φ θ (r_fn θ) = 0) :
    Continuous r_fn ∧
      (∀ θ, HasDerivAt r_fn (-φ_θ θ (r_fn θ) / φ_r θ (r_fn θ)) θ) ∧
      Continuous (fun θ ↦ -φ_θ θ (r_fn θ) / φ_r θ (r_fn θ)) := by
  have hr_cont : Continuous r_fn := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    set r₀ := r_fn θ₀
    set ε' := min (ε / 2) (min (r₀ - r_min) (R - r₀))
    have hε'_pos : 0 < ε' := by
      have h1 := (hr_mem θ₀).1; have h2 := (hr_mem θ₀).2; positivity
    have hmem1 : r₀ - ε' ∈ Set.Icc r_min R :=
      ⟨by linarith [min_le_right (ε / 2) (min (r₀ - r_min) (R - r₀)),
            min_le_left (r₀ - r_min) (R - r₀)],
       by linarith [(hr_mem θ₀).2]⟩
    have hmem2 : r₀ + ε' ∈ Set.Icc r_min R :=
      ⟨by linarith [(hr_mem θ₀).1],
       by linarith [min_le_right (ε / 2) (min (r₀ - r_min) (R - r₀)),
            min_le_right (r₀ - r_min) (R - r₀)]⟩
    have hlo_lt : φ θ₀ (r₀ - ε') < 0 := by
      have := hmono θ₀ hmem1 ⟨le_of_lt (hr_mem θ₀).1, le_of_lt (hr_mem θ₀).2⟩ (by linarith)
      dsimp only at this; rwa [hr_zero θ₀] at this
    have hhi_gt : 0 < φ θ₀ (r₀ + ε') := by
      have := hmono θ₀ ⟨le_of_lt (hr_mem θ₀).1, le_of_lt (hr_mem θ₀).2⟩ hmem2 (by linarith)
      dsimp only at this; rwa [hr_zero θ₀] at this
    have hcont_lo : ContinuousAt (fun θ ↦ φ θ (r₀ - ε')) θ₀ :=
      (hφ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hcont_hi : ContinuousAt (fun θ ↦ φ θ (r₀ + ε')) θ₀ :=
      (hφ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp (hcont_lo.eventually (gt_mem_nhds hlo_lt))
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp (hcont_hi.eventually (lt_mem_nhds hhi_gt))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ ↦ ?_⟩
    have hlo' : φ θ (r₀ - ε') < 0 := h1 (lt_of_lt_of_le hθ (min_le_left _ _))
    have hhi' : 0 < φ θ (r₀ + ε') := h2 (lt_of_lt_of_le hθ (min_le_right _ _))
    have hlt1 : r₀ - ε' < r_fn θ := by
      by_contra hge; push Not at hge
      have := (hmono θ).monotoneOn ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩ hmem1 hge
      rw [hr_zero θ] at this; linarith
    have hlt2 : r_fn θ < r₀ + ε' := by
      by_contra hge; push Not at hge
      have := (hmono θ).monotoneOn hmem2 ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩ hge
      rw [hr_zero θ] at this; linarith
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith
  have hr_deriv : ∀ θ, HasDerivAt r_fn (-φ_θ θ (r_fn θ) / φ_r θ (r_fn θ)) θ := fun θ ↦ by
    have hφ_r_ne : φ_r θ (r_fn θ) ≠ 0 :=
      ne_of_gt (hφ_r_pos θ (r_fn θ) ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩)
    exact hasDerivAt_implicit_1d
      (fun p : ℝ × ℝ ↦ φ p.1 p.2)
      (fun p : ℝ × ℝ ↦ φ_θ p.1 p.2)
      (fun p : ℝ × ℝ ↦ φ_r p.1 p.2)
      r_fn θ
      (Filter.Eventually.of_forall hr_zero)
      (hφ_dθ θ (r_fn θ))
      (Filter.Eventually.of_forall fun p ↦ hφ_dr p.1 p.2)
      hφ_r_cont.continuousAt
      hφ_r_ne
      hr_cont.continuousAt
  have hr'_cont : Continuous (fun θ ↦ -φ_θ θ (r_fn θ) / φ_r θ (r_fn θ)) :=
    (hφ_θ_cont.comp (continuous_id.prodMk hr_cont)).neg.div
      (hφ_r_cont.comp (continuous_id.prodMk hr_cont))
      (fun θ ↦ ne_of_gt (hφ_r_pos θ (r_fn θ) ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩))
  exact ⟨hr_cont, hr_deriv, hr'_cont⟩

/-- Root function `r_fn` and its derivative `r_fn'` for `ratioPhi = 0` on `[r_min, R]`. -/
private lemma smoothOval_of_hexStar_ratio_root (f_opp f_same : MvPolynomial (Fin 2) ℝ)
    (σx σy L cα cβ r_min R : ℝ)
    (hr_min : 0 < r_min) (hR : r_min < R)
    (hsame_pos : ∀ θ r : ℝ, 0 < ratioEval f_same σx σy L cα cβ θ r)
    (hneg : ∀ θ : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) r_min,
      ratioEval f_opp σx σy L cα cβ θ r < ratioEval f_same σx σy L cα cβ θ r)
    (hpos : ∀ θ : ℝ,
      ratioEval f_same σx σy L cα cβ θ R < ratioEval f_opp σx σy L cα cβ θ R)
    (hderiv_pos : ∀ θ : ℝ, ∀ r ∈ Set.Icc r_min R,
      0 < ratioDr f_opp σx σy L cα cβ θ r * ratioEval f_same σx σy L cα cβ θ r -
          ratioEval f_opp σx σy L cα cβ θ r * ratioDr f_same σx σy L cα cβ θ r) :
    ∃ r_fn r_fn' : ℝ → ℝ,
      (∀ θ, r_fn θ ∈ Set.Ioo r_min R) ∧
      (∀ θ, ratioPhi f_opp f_same σx σy L cα cβ θ (r_fn θ) = 0) ∧
      (∀ θ r, r ∈ Set.Icc r_min R → ratioPhi f_opp f_same σx σy L cα cβ θ r = 0 → r = r_fn θ) ∧
      (∀ θ, r_fn (θ + 2 * Real.pi) = r_fn θ) ∧
      Continuous r_fn ∧
      (∀ θ, HasDerivAt r_fn (r_fn' θ) θ) ∧
      Continuous r_fn' := by
  obtain ⟨hφ_cont, hφ_r_cont, hφ_θ_cont, hφ_dr, hφ_dθ⟩ :=
    ratioPhi_cont_and_derivs f_opp f_same σx σy L cα cβ hsame_pos
  have hφ_r_pos : ∀ θ, ∀ r ∈ Set.Icc r_min R, 0 < ratioPhiR f_opp f_same σx σy L cα cβ θ r :=
    fun θ r hr ↦ div_pos (hderiv_pos θ r hr) (sq_pos_of_pos (hsame_pos θ r))
  have hmono : ∀ θ, StrictMonoOn (fun r ↦ ratioPhi f_opp f_same σx σy L cα cβ θ r) (Set.Icc r_min R) :=
    fun θ ↦ by
      apply strictMonoOn_of_deriv_pos (convex_Icc r_min R)
      · exact (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      · intro r hr
        rw [interior_Icc] at hr
        rw [(hφ_dr θ r).deriv]
        exact hφ_r_pos θ r ⟨le_of_lt hr.1, le_of_lt hr.2⟩
  have hex_r : ∀ θ : ℝ, ∃ r ∈ Set.Ioo r_min R, ratioPhi f_opp f_same σx σy L cα cβ θ r = 0 :=
    fun θ ↦ by
      have hcont_r : ContinuousOn (fun r ↦ ratioPhi f_opp f_same σx σy L cα cβ θ r) (Set.Icc r_min R) :=
        (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hlo : ratioPhi f_opp f_same σx σy L cα cβ θ r_min < 0 := by
        dsimp only [ratioPhi]; rw [sub_neg, div_lt_one (hsame_pos θ r_min)]
        exact hneg θ r_min ⟨le_of_lt hr_min, le_rfl⟩
      have hhi : 0 < ratioPhi f_opp f_same σx σy L cα cβ θ R := by
        dsimp only [ratioPhi]; rw [sub_pos, one_lt_div (hsame_pos θ R)]
        exact hpos θ
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (le_of_lt hR) hcont_r ⟨le_of_lt hlo, le_of_lt hhi⟩
      have hr1 : r_min < r := lt_of_le_of_ne hr_mem.1 (fun h0 ↦ by rw [← h0] at hr_eq; linarith)
      have hr2 : r < R := lt_of_le_of_ne hr_mem.2 (fun h0 ↦ by rw [h0] at hr_eq; linarith)
      exact ⟨r, ⟨hr1, hr2⟩, hr_eq⟩
  choose r_fn hr_mem hr_zero using hex_r
  have hr_uniq : ∀ θ r, r ∈ Set.Icc r_min R → ratioPhi f_opp f_same σx σy L cα cβ θ r = 0 → r = r_fn θ :=
    fun θ r hr h0 ↦
      (hmono θ).injOn hr ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩ (h0.trans (hr_zero θ).symm)
  have hr_per : ∀ θ, r_fn (θ + 2 * Real.pi) = r_fn θ := fun θ ↦ by
    refine (hr_uniq (θ + 2 * Real.pi) (r_fn θ) ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩ ?_).symm
    have hΨ_per : ratioPsi σx σy L cα cβ (θ + 2 * Real.pi) (r_fn θ) =
        ratioPsi σx σy L cα cβ θ (r_fn θ) := by
      simp only [ratioPsi, hexDirA_periodic, hexDirB_periodic]
    have hEq : ratioPhi f_opp f_same σx σy L cα cβ (θ + 2 * Real.pi) (r_fn θ) =
        ratioPhi f_opp f_same σx σy L cα cβ θ (r_fn θ) := by
      simp only [ratioPhi, ratioEval, hΨ_per]
    rw [hEq]; exact hr_zero θ
  obtain ⟨hr_cont, hr_deriv, hr'_cont⟩ :=
    implicit_root_continuous_and_deriv
      (ratioPhi f_opp f_same σx σy L cα cβ)
      (ratioPhiΘ f_opp f_same σx σy L cα cβ)
      (ratioPhiR f_opp f_same σx σy L cα cβ)
      r_min R r_fn hφ_cont hφ_r_cont hφ_θ_cont hφ_dr hφ_dθ hφ_r_pos hmono hr_mem hr_zero
  exact ⟨r_fn, fun θ ↦ -ratioPhiΘ f_opp f_same σx σy L cα cβ θ (r_fn θ) /
    ratioPhiR f_opp f_same σx σy L cα cβ θ (r_fn θ),
    hr_mem, hr_zero, hr_uniq, hr_per, hr_cont, hr_deriv, hr'_cont⟩

set_option maxHeartbeats 1600000 in
-- algebraic/analytic elaboration budget
/-- Construct a `SmoothOval f` on a hexagonal star annulus `[r_min, R]` from a positive-sum
splitting `sgn * f = f_opp - f_same` where `f_opp, f_same > 0` on the quadrant, `f_opp < f_same`
on `[0, r_min]`, `f_same < f_opp` at `R`, and the log-ratio derivative
`f_opp' * f_same - f_opp * f_same' > 0` on `[r_min, R]`. -/
lemma smoothOval_of_hexStar_ratio (f f_opp f_same : MvPolynomial (Fin 2) ℝ)
    (σx σy sgn L cα cβ r_min R : ℝ)
    (hσx : σx = 1 ∨ σx = -1) (hσy : σy = 1 ∨ σy = -1) (hsgn : sgn = 1 ∨ sgn = -1)
    (hL : 0 < L) (hr_min : 0 < r_min) (hR : r_min < R)
    (hsplit : ∀ x y : ℝ, sgn * MvPolynomial.eval ![x, y] f =
      MvPolynomial.eval ![x, y] f_opp - MvPolynomial.eval ![x, y] f_same)
    (hsplit_d0 : ∀ x y : ℝ, sgn * MvPolynomial.eval ![x, y] (pderiv 0 f) =
      MvPolynomial.eval ![x, y] (pderiv 0 f_opp) - MvPolynomial.eval ![x, y] (pderiv 0 f_same))
    (hsplit_d1 : ∀ x y : ℝ, sgn * MvPolynomial.eval ![x, y] (pderiv 1 f) =
      MvPolynomial.eval ![x, y] (pderiv 1 f_opp) - MvPolynomial.eval ![x, y] (pderiv 1 f_same))
    (hsame_pos : ∀ θ r : ℝ,
      0 < MvPolynomial.eval
        ![(hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).1,
          (hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).2] f_same)
    (hneg : ∀ θ : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) r_min,
      MvPolynomial.eval
        ![(hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).1,
          (hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).2] f_opp <
      MvPolynomial.eval
        ![(hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).1,
          (hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)).2] f_same)
    (hpos : ∀ θ : ℝ,
      MvPolynomial.eval
        ![(hexLogMap σx σy L (cα + R * hexDirA θ) (cβ + R * hexDirB θ)).1,
          (hexLogMap σx σy L (cα + R * hexDirA θ) (cβ + R * hexDirB θ)).2] f_same <
      MvPolynomial.eval
        ![(hexLogMap σx σy L (cα + R * hexDirA θ) (cβ + R * hexDirB θ)).1,
          (hexLogMap σx σy L (cα + R * hexDirA θ) (cβ + R * hexDirB θ)).2] f_opp)
    (hderiv_pos : ∀ θ : ℝ, ∀ r ∈ Set.Icc r_min R,
      let p := hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ)
      let dx := p.1 * (L * (2 * hexDirA θ + hexDirB θ))
      let dy := p.2 * (L * (hexDirA θ + 2 * hexDirB θ))
      let d_opp := MvPolynomial.eval ![p.1, p.2] (pderiv 0 f_opp) * dx +
        MvPolynomial.eval ![p.1, p.2] (pderiv 1 f_opp) * dy
      let d_same := MvPolynomial.eval ![p.1, p.2] (pderiv 0 f_same) * dx +
        MvPolynomial.eval ![p.1, p.2] (pderiv 1 f_same) * dy
      0 < d_opp * MvPolynomial.eval ![p.1, p.2] f_same -
          MvPolynomial.eval ![p.1, p.2] f_opp * d_same) :
    ∃ O : SmoothOval f,
      O.T = 2 * Real.pi ∧
      O.W = {p : ℝ × ℝ | 0 < σx * p.1 ∧ 0 < σy * p.2 ∧
        hexQ ((hexLogInv L p.1 p.2).1 - cα) ((hexLogInv L p.1 p.2).2 - cβ) < R ^ 2} ∧
      ∀ θ : ℝ, ∃ r ∈ Set.Ioo r_min R,
        O.γ θ = hexLogMap σx σy L (cα + r * hexDirA θ) (cβ + r * hexDirB θ) := by
  have hσx_abs : |σx| = 1 := by rcases hσx with rfl | rfl <;> norm_num
  have hσy_abs : |σy| = 1 := by rcases hσy with rfl | rfl <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  obtain ⟨r_fn, r_fn', hr_mem, hr_zero, hr_uniq, hr_per, hr_cont, hr_deriv, hr'_cont⟩ :=
    smoothOval_of_hexStar_ratio_root f_opp f_same σx σy L cα cβ r_min R
      hr_min hR hsame_pos hneg hpos hderiv_pos
  let Ψ := ratioPsi σx σy L cα cβ
  let A := ratioEval f_opp σx σy L cα cβ
  let B := ratioEval f_same σx σy L cα cβ
  let φ := ratioPhi f_opp f_same σx σy L cα cβ
  have hB_pos : ∀ θ r, 0 < B θ r := hsame_pos
  have hB_ne : ∀ θ r, B θ r ≠ 0 := fun θ r ↦ ne_of_gt (hB_pos θ r)
  have hDA_cont : Continuous hexDirA :=
    Real.continuous_cos.sub (Real.continuous_sin.div_const _)
  have hDB_cont : Continuous hexDirB :=
    (continuous_const.mul Real.continuous_sin).div_const _
  have hDA'_cont : Continuous hexDirA' :=
    Real.continuous_sin.neg.sub (Real.continuous_cos.div_const _)
  have hDB'_cont : Continuous hexDirB' :=
    (continuous_const.mul Real.continuous_cos).div_const _
  have hΨ_cont : Continuous (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) := by
    have hα : Continuous (fun p : ℝ × ℝ ↦ cα + p.2 * hexDirA p.1) :=
      continuous_const.add (continuous_snd.mul (hDA_cont.comp continuous_fst))
    have hβ : Continuous (fun p : ℝ × ℝ ↦ cβ + p.2 * hexDirB p.1) :=
      continuous_const.add (continuous_snd.mul (hDB_cont.comp continuous_fst))
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul hα).add hβ)))).prodMk
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (hα.add (continuous_const.mul hβ)))))
  let γ : ℝ → ℝ × ℝ := fun θ ↦ Ψ θ (r_fn θ)
  let α' : ℝ → ℝ := fun θ ↦ r_fn' θ * hexDirA θ + r_fn θ * hexDirA' θ
  let β' : ℝ → ℝ := fun θ ↦ r_fn' θ * hexDirB θ + r_fn θ * hexDirB' θ
  let γ' : ℝ → ℝ × ℝ := fun θ ↦
    ((γ θ).1 * (L * (2 * α' θ + β' θ)), (γ θ).2 * (L * (α' θ + 2 * β' θ)))
  let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < σx * p.1 ∧ 0 < σy * p.2 ∧
    hexQ ((hexLogInv L p.1 p.2).1 - cα) ((hexLogInv L p.1 p.2).2 - cβ) < R ^ 2}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hx_ne : p.1 ≠ 0 := fun h0 ↦ by have := hp.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    have hy_ne : p.2 ≠ 0 := fun h0 ↦ by have := hp.2.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ σx * q.1) p :=
      (continuous_const.mul continuous_fst).continuousAt
    have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ σy * q.2) p :=
      (continuous_const.mul continuous_snd).continuousAt
    have hcQ : ContinuousAt (fun q : ℝ × ℝ ↦
        hexQ ((hexLogInv L q.1 q.2).1 - cα) ((hexLogInv L q.1 q.2).2 - cβ)) p := by
      have hinv := continuous_hexLogInv hL hx_ne hy_ne
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (hexLogInv L q.1 q.2).1 - cα) p :=
        (continuous_fst.continuousAt.comp hinv).sub continuousAt_const
      have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (hexLogInv L q.1 q.2).2 - cβ) p :=
        (continuous_snd.continuousAt.comp hinv).sub continuousAt_const
      exact ((h1.pow 2).add (h2.pow 2)).add (h1.mul h2)
    filter_upwards [hc1.eventually (lt_mem_nhds hp.1), hc2.eventually (lt_mem_nhds hp.2.1),
      hcQ.eventually (gt_mem_nhds hp.2.2)] with q hq1 hq2 hq3
    exact ⟨hq1, hq2, hq3⟩
  have hAB_eq : ∀ θ, A θ (r_fn θ) = B θ (r_fn θ) := fun θ ↦ by
    have h0 := hr_zero θ
    dsimp only [φ, ratioPhi, ratioEval] at h0
    have h1 : A θ (r_fn θ) / B θ (r_fn θ) = 1 := sub_eq_zero.mp h0
    exact (div_eq_one_iff_eq (hB_ne θ (r_fn θ))).mp h1
  refine ⟨{
    T := 2 * Real.pi
    hT := by linarith [Real.pi_pos]
    γ := γ
    γ' := γ'
    hper := fun θ ↦ by simp only [γ, Ψ, ratioPsi, hr_per, hexDirA_periodic, hexDirB_periodic]
    hderiv := fun θ ↦ by
      have hαd : HasDerivAt (fun t ↦ cα + r_fn t * hexDirA t) (α' θ) θ :=
        ((hr_deriv θ).mul (hasDerivAt_hexDirA θ)).const_add cα
      have hβd : HasDerivAt (fun t ↦ cβ + r_fn t * hexDirB t) (β' θ) θ :=
        ((hr_deriv θ).mul (hasDerivAt_hexDirB θ)).const_add cβ
      have hx : HasDerivAt (fun t ↦ (γ t).1) ((γ θ).1 * (L * (2 * α' θ + β' θ))) θ := by
        have hlin := ((hαd.const_mul 2).add hβd).const_mul L
        have hfn : (fun t ↦ (γ t).1) = (fun t ↦ σx * Real.exp (L * (2 * (cα + r_fn t * hexDirA t) + (cβ + r_fn t * hexDirB t)))) := by
          ext t; simp [γ, Ψ, ratioPsi, hexLogMap]
        rw [hfn]; convert hlin.exp.const_mul σx using 1; simp [γ, Ψ, ratioPsi, hexLogMap]; ring
      have hy : HasDerivAt (fun t ↦ (γ t).2) ((γ θ).2 * (L * (α' θ + 2 * β' θ))) θ := by
        have hlin := (hαd.add (hβd.const_mul 2)).const_mul L
        have hfn : (fun t ↦ (γ t).2) = (fun t ↦ σy * Real.exp (L * ((cα + r_fn t * hexDirA t) + 2 * (cβ + r_fn t * hexDirB t)))) := by
          ext t; simp [γ, Ψ, ratioPsi, hexLogMap]
        rw [hfn]; convert hlin.exp.const_mul σy using 1; simp [γ, Ψ, ratioPsi, hexLogMap]; ring
      exact hx.prodMk hy
    hcont' := by
      have hα'_cont : Continuous α' := (hr'_cont.mul hDA_cont).add (hr_cont.mul hDA'_cont)
      have hβ'_cont : Continuous β' := (hr'_cont.mul hDB_cont).add (hr_cont.mul hDB'_cont)
      have hγ_cont : Continuous γ := hΨ_cont.comp (continuous_id.prodMk hr_cont)
      exact ((continuous_fst.comp hγ_cont).mul
        (continuous_const.mul ((continuous_const.mul hα'_cont).add hβ'_cont))).prodMk
        ((continuous_snd.comp hγ_cont).mul
          (continuous_const.mul (hα'_cont.add (continuous_const.mul hβ'_cont))))
    hγ'_ne := fun θ h0 ↦ by
      have h1 := congr_arg Prod.fst h0
      have h2 := congr_arg Prod.snd h0
      dsimp only [γ'] at h1 h2
      have hx_ne : (γ θ).1 ≠ 0 := by
        have hq := (hexLogMap_quad_pos (L := L) (α := cα + r_fn θ * hexDirA θ)
          (β := cβ + r_fn θ * hexDirB θ) hσx hσy).1
        intro hz; dsimp only [γ, Ψ, ratioPsi] at hz; rw [hz, mul_zero] at hq; exact lt_irrefl 0 hq
      have hy_ne : (γ θ).2 ≠ 0 := by
        have hq := (hexLogMap_quad_pos (L := L) (α := cα + r_fn θ * hexDirA θ)
          (β := cβ + r_fn θ * hexDirB θ) hσx hσy).2
        intro hz; dsimp only [γ, Ψ, ratioPsi] at hz; rw [hz, mul_zero] at hq; exact lt_irrefl 0 hq
      have hLne : L ≠ 0 := ne_of_gt hL
      have hA : 2 * α' θ + β' θ = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hx_ne
        · exact (mul_eq_zero.mp h).resolve_left hLne
      have hB : α' θ + 2 * β' θ = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h hy_ne
        · exact (mul_eq_zero.mp h).resolve_left hLne
      have hα'0 : α' θ = 0 := by linarith
      have hβ'0 : β' θ = 0 := by linarith
      have hdet : hexDirA θ * β' θ - hexDirB θ * α' θ = r_fn θ * (2 / Real.sqrt 3) := by
        have := hexDir_det θ
        simp only [α', β']; linear_combination r_fn θ * this
      rw [hα'0, hβ'0, mul_zero, mul_zero, sub_zero] at hdet
      have hrpos : 0 < r_fn θ := lt_trans hr_min (hr_mem θ).1
      have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have : 0 < r_fn θ * (2 / Real.sqrt 3) := by positivity
      linarith
    hinj := fun s hs t ht hEq ↦ by
      have hEq' : (fun p : ℝ × ℝ ↦ hexLogMap σx σy L p.1 p.2)
            (cα + r_fn s * hexDirA s, cβ + r_fn s * hexDirB s) =
          (fun p : ℝ × ℝ ↦ hexLogMap σx σy L p.1 p.2)
            (cα + r_fn t * hexDirA t, cβ + r_fn t * hexDirB t) := hEq
      have hinj_log := hexLogMap_injective hσx_abs hσy_abs hL hEq'
      have h1 : r_fn s * hexDirA s = r_fn t * hexDirA t := by
        have := congr_arg Prod.fst hinj_log; linarith
      have h2 : r_fn s * hexDirB s = r_fn t * hexDirB t := by
        have := congr_arg Prod.snd hinj_log; linarith
      have hr_sq : r_fn s ^ 2 = r_fn t ^ 2 := by
        have hQs : hexQ (r_fn s * hexDirA s) (r_fn s * hexDirB s) = r_fn s ^ 2 := by
          have := hexQ_hexDir s; unfold hexQ at this ⊢; linear_combination r_fn s ^ 2 * this
        have hQt : hexQ (r_fn t * hexDirA t) (r_fn t * hexDirB t) = r_fn t ^ 2 := by
          have := hexQ_hexDir t; unfold hexQ at this ⊢; linear_combination r_fn t ^ 2 * this
        rw [← hQs, h1, h2, hQt]
      have hrs : r_fn s = r_fn t := by
        have hs0 : 0 < r_fn s := lt_trans hr_min (hr_mem s).1
        have ht0 : 0 < r_fn t := lt_trans hr_min (hr_mem t).1
        nlinarith
      have hrne : r_fn s ≠ 0 := ne_of_gt (lt_trans hr_min (hr_mem s).1)
      have hA : hexDirA s = hexDirA t := mul_left_cancel₀ hrne (h1.trans (by rw [hrs]))
      have hB : hexDirB s = hexDirB t := mul_left_cancel₀ hrne (h2.trans (by rw [hrs]))
      have hcs := (hexDir_to_cos_sin (hexDirA t) (hexDirB t) s).mp ⟨hA.symm, hB.symm⟩
      have hct := (hexDir_to_cos_sin (hexDirA t) (hexDirB t) t).mp ⟨rfl, rfl⟩
      have hcos : Real.cos s = Real.cos t := hcs.1.trans hct.1.symm
      have hsin : Real.sin s = Real.sin t := hcs.2.trans hct.2.symm
      have hsub : Real.cos (s - t) = 1 := by
        rw [Real.cos_sub, hcos, hsin]; nlinarith [Real.cos_sq_add_sin_sq t]
      rw [Real.cos_eq_one_iff] at hsub
      rcases hsub with ⟨k, hk⟩
      have hk0 : k = 0 := by
        have hpi := Real.pi_pos
        have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hs.1, ht.2]
        have h2 : (k : ℝ) < 1 := by nlinarith [hs.2, ht.1]
        have h1z : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2z : k < 1 := by exact_mod_cast h2
        omega
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hk
      linarith
    hon := fun θ ↦ by
      have h := hsplit (γ θ).1 (γ θ).2
      have hab : A θ (r_fn θ) = B θ (r_fn θ) := hAB_eq θ
      change MvPolynomial.eval ![(γ θ).1, (γ θ).2] f_opp =
        MvPolynomial.eval ![(γ θ).1, (γ θ).2] f_same at hab
      rw [hab, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_left hsgn_ne
    hgrad := fun θ ↦ by
      by_contra h
      push Not at h
      have hdp := hderiv_pos θ (r_fn θ) ⟨le_of_lt (hr_mem θ).1, le_of_lt (hr_mem θ).2⟩
      have hab : A θ (r_fn θ) = B θ (r_fn θ) := hAB_eq θ
      have hd0 := hsplit_d0 (γ θ).1 (γ θ).2
      have hd1 := hsplit_d1 (γ θ).1 (γ θ).2
      rw [h.1, mul_zero] at hd0
      rw [h.2, mul_zero] at hd1
      have h0eq : MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 0 f_opp) =
          MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 0 f_same) := sub_eq_zero.mp hd0.symm
      have h1eq : MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 1 f_opp) =
          MvPolynomial.eval ![(γ θ).1, (γ θ).2] (pderiv 1 f_same) := sub_eq_zero.mp hd1.symm
      dsimp only [γ, A, B, Ψ, ratioEval, ratioPsi] at h0eq h1eq hab
      dsimp only at hdp
      rw [h0eq, h1eq, hab] at hdp
      linarith
    harea := hexStar_signedArea_ne_zero hσx hσy hL r_fn r_fn'
      (fun θ ↦ lt_trans hr_min (hr_mem θ).1) hr_per hr_deriv hr'_cont
    W := W
    hW_open := hW_open
    hγW := fun p hp ↦ by
      rcases hp with ⟨θ, rfl⟩
      refine ⟨(hexLogMap_quad_pos hσx hσy).1, (hexLogMap_quad_pos hσx hσy).2, ?_⟩
      dsimp only [γ, Ψ, ratioPsi]
      rw [hexLogInv_hexLogMap hσx_abs hσy_abs hL]
      simp only [add_sub_cancel_left]
      have hQ : hexQ (r_fn θ * hexDirA θ) (r_fn θ * hexDirB θ) = r_fn θ ^ 2 := by
        have := hexQ_hexDir θ; unfold hexQ at this ⊢; linear_combination r_fn θ ^ 2 * this
      rw [hQ]
      have h1 := (hr_mem θ).1; have h2 := (hr_mem θ).2; nlinarith
    hW_isol := fun p hp hf0 ↦ by
      set α := (hexLogInv L p.1 p.2).1
      set β := (hexLogInv L p.1 p.2).2
      have hp_eq : p = hexLogMap σx σy L α β := (hexLogMap_hexLogInv hσx hσy hL hp.1 hp.2.1).symm
      by_cases h0 : α - cα = 0 ∧ β - cβ = 0
      · exfalso
        have hαc : α = cα := sub_eq_zero.mp h0.1
        have hβc : β = cβ := sub_eq_zero.mp h0.2
        have hneg0 := hneg 0 0 ⟨le_rfl, le_of_lt hr_min⟩
        simp only [zero_mul, add_zero] at hneg0
        have hs0 := hsplit p.1 p.2
        rw [hf0, mul_zero] at hs0
        rw [hp_eq, hαc, hβc] at hs0
        linarith
      · have hne : α - cα ≠ 0 ∨ β - cβ ≠ 0 := by tauto
        obtain ⟨r, hr_pos, θ, _, hαr, hβr, hr_sq⟩ := hexDir_polar_exists hne
        have hα_eq : α = cα + r * hexDirA θ := by linarith
        have hβ_eq : β = cβ + r * hexDirB θ := by linarith
        have hr_lt_R : r < R := by
          have hlt := hp.2.2; rw [← hr_sq] at hlt; nlinarith [lt_trans hr_min hR]
        have hφ0 : φ θ r = 0 := by
          have hs0 := hsplit p.1 p.2
          rw [hf0, mul_zero] at hs0
          have heq : A θ r = B θ r := by
            dsimp only [A, B, Ψ, ratioEval, ratioPsi]; rw [← hα_eq, ← hβ_eq, ← hp_eq]; exact sub_eq_zero.mp hs0.symm
          dsimp only [φ, ratioPhi]; rw [show ratioEval f_opp σx σy L cα cβ θ r = ratioEval f_same σx σy L cα cβ θ r from heq, div_self (hB_ne θ r), sub_self]
        have hr_gt_min : r_min < r := by
          by_contra hle; push Not at hle
          have h1 := hneg θ r ⟨le_of_lt hr_pos, hle⟩
          have h2 := hB_pos θ r
          have hlt : φ θ r < 0 := by dsimp only [φ, ratioPhi]; rw [sub_neg, div_lt_one h2]; exact h1
          linarith
        have hreq : r = r_fn θ := hr_uniq θ r ⟨le_of_lt hr_gt_min, le_of_lt hr_lt_R⟩ hφ0
        exact ⟨θ, by simp only [γ, Ψ, ratioPsi, ← hreq, ← hα_eq, ← hβ_eq, hp_eq]⟩
  }, rfl, rfl, fun θ ↦ ⟨r_fn θ, hr_mem θ, rfl⟩⟩

/-! ## 3. Signed-Area Homotopy Lemma for Q1 Outward Collars -/

/-- General Green's-theorem homotopy derivative for a `C¹` family `(α_t, β_t)` in `hexLogMap 1 1 L`.
If `α(t, θ) = α₀(θ) + t * dα(θ)` and `β(t, θ) = β₀(θ) + t * dβ(θ)` are `2π`-periodic and
`det((dα, dβ), (α₀' + t dα', β₀' + t dβ')) > 0` for all `t ∈ [0, 1]` and `θ`, then the signed area
strictly decreases from `t = 0` to `t = 1`. -/
lemma hexLogMap_collar_signedArea_lt {L : ℝ} (hL : 0 < L)
    (α₀ α₀' β₀ β₀' dα dα' dβ dβ' : ℝ → ℝ)
    (hα₀_per : ∀ θ, α₀ (θ + 2 * Real.pi) = α₀ θ)
    (hβ₀_per : ∀ θ, β₀ (θ + 2 * Real.pi) = β₀ θ)
    (hdα_per : ∀ θ, dα (θ + 2 * Real.pi) = dα θ)
    (hdβ_per : ∀ θ, dβ (θ + 2 * Real.pi) = dβ θ)
    (hα₀_d : ∀ θ, HasDerivAt α₀ (α₀' θ) θ)
    (hβ₀_d : ∀ θ, HasDerivAt β₀ (β₀' θ) θ)
    (hdα_d : ∀ θ, HasDerivAt dα (dα' θ) θ)
    (hdβ_d : ∀ θ, HasDerivAt dβ (dβ' θ) θ)
    (hα₀'_c : Continuous α₀') (hβ₀'_c : Continuous β₀')
    (hdα'_c : Continuous dα') (hdβ'_c : Continuous dβ')
    (hdet_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ,
      0 < dα θ * (β₀' θ + t * dβ' θ) - dβ θ * (α₀' θ + t * dα' θ)) :
    let γ : ℝ → ℝ → ℝ × ℝ := fun t θ ↦ hexLogMap 1 1 L (α₀ θ + t * dα θ) (β₀ θ + t * dβ θ)
    let γ' : ℝ → ℝ → ℝ × ℝ := fun t θ ↦
      ((γ t θ).1 * (L * (2 * (α₀' θ + t * dα' θ) + (β₀' θ + t * dβ' θ))),
       (γ t θ).2 * (L * ((α₀' θ + t * dα' θ) + 2 * (β₀' θ + t * dβ' θ))))
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (γ 1 θ).2 * (γ' 1 θ).1) <
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (γ 0 θ).2 * (γ' 0 θ).1) := by
  intro γ γ'
  have hα₀_c : Continuous α₀ := continuous_iff_continuousAt.mpr fun θ ↦ (hα₀_d θ).continuousAt
  have hβ₀_c : Continuous β₀ := continuous_iff_continuousAt.mpr fun θ ↦ (hβ₀_d θ).continuousAt
  have hdα_c : Continuous dα := continuous_iff_continuousAt.mpr fun θ ↦ (hdα_d θ).continuousAt
  have hdβ_c : Continuous dβ := continuous_iff_continuousAt.mpr fun θ ↦ (hdβ_d θ).continuousAt
  let u : ℝ → ℝ → ℝ := fun t θ ↦ L * (2 * (α₀ θ + t * dα θ) + (β₀ θ + t * dβ θ))
  let v : ℝ → ℝ → ℝ := fun t θ ↦ L * ((α₀ θ + t * dα θ) + 2 * (β₀ θ + t * dβ θ))
  let u_θ : ℝ → ℝ → ℝ := fun t θ ↦ L * (2 * (α₀' θ + t * dα' θ) + (β₀' θ + t * dβ' θ))
  let v_θ : ℝ → ℝ → ℝ := fun t θ ↦ L * ((α₀' θ + t * dα' θ) + 2 * (β₀' θ + t * dβ' θ))
  let u_t : ℝ → ℝ := fun θ ↦ L * (2 * dα θ + dβ θ)
  let v_t : ℝ → ℝ := fun θ ↦ L * (dα θ + 2 * dβ θ)
  let X : ℝ → ℝ → ℝ := fun t θ ↦ Real.exp (u t θ)
  let Y : ℝ → ℝ → ℝ := fun t θ ↦ Real.exp (v t θ)
  let X_θ : ℝ → ℝ → ℝ := fun t θ ↦ X t θ * u_θ t θ
  let Y_θ : ℝ → ℝ → ℝ := fun t θ ↦ Y t θ * v_θ t θ
  let X_t : ℝ → ℝ → ℝ := fun t θ ↦ X t θ * u_t θ
  let Y_t : ℝ → ℝ → ℝ := fun t θ ↦ Y t θ * v_t θ
  let J : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), Y t θ * X_θ t θ
  let J' : ℝ → ℝ := fun t ↦
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Y_t t θ * X_θ t θ - Y_θ t θ * X_t t θ)
  -- Show `J` has derivative `J'` on `[0, 1]` via differentiation under the integral sign + IBP.
  have hXY_eq : ∀ t θ, (γ t θ).2 * (γ' t θ).1 = Y t θ * X_θ t θ := fun t θ ↦ by
    simp only [γ, γ', hexLogMap, one_mul, Y, X_θ, X, u, v, u_θ]
  simp_rw [hXY_eq]
  change J 1 < J 0
  have hdet_eq : ∀ t θ, Y_t t θ * X_θ t θ - Y_θ t θ * X_t t θ =
      -(3 * L ^ 2 * X t θ * Y t θ *
        (dα θ * (β₀' θ + t * dβ' θ) - dβ θ * (α₀' θ + t * dα' θ))) := fun t θ ↦ by
    dsimp only [Y_t, X_θ, Y_θ, X_t, u_t, v_t, u_θ, v_θ]; ring
  have hJ'_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, J' t < 0 := fun t ht ↦ by
    have hcont_int : Continuous (fun θ ↦ Y_t t θ * X_θ t θ - Y_θ t θ * X_t t θ) := by
      have hu_c : Continuous (u t) :=
        continuous_const.mul ((continuous_const.mul (hα₀_c.add (continuous_const.mul hdα_c))).add
          (hβ₀_c.add (continuous_const.mul hdβ_c)))
      have hv_c : Continuous (v t) :=
        continuous_const.mul ((hα₀_c.add (continuous_const.mul hdα_c)).add
          (continuous_const.mul (hβ₀_c.add (continuous_const.mul hdβ_c))))
      have huθ_c : Continuous (u_θ t) :=
        continuous_const.mul ((continuous_const.mul (hα₀'_c.add (continuous_const.mul hdα'_c))).add
          (hβ₀'_c.add (continuous_const.mul hdβ'_c)))
      have hvθ_c : Continuous (v_θ t) :=
        continuous_const.mul ((hα₀'_c.add (continuous_const.mul hdα'_c)).add
          (continuous_const.mul (hβ₀'_c.add (continuous_const.mul hdβ'_c))))
      have hut_c : Continuous u_t :=
        continuous_const.mul ((continuous_const.mul hdα_c).add hdβ_c)
      have hvt_c : Continuous v_t :=
        continuous_const.mul (hdα_c.add (continuous_const.mul hdβ_c))
      exact (((Real.continuous_exp.comp hv_c).mul hvt_c).mul
        ((Real.continuous_exp.comp hu_c).mul huθ_c)).sub
        (((Real.continuous_exp.comp hv_c).mul hvθ_c).mul
          ((Real.continuous_exp.comp hu_c).mul hut_c))
    have hneg_pt : ∀ θ, Y_t t θ * X_θ t θ - Y_θ t θ * X_t t θ < 0 := fun θ ↦ by
      rw [hdet_eq]
      have h1 : 0 < 3 * L ^ 2 * X t θ * Y t θ := by
        dsimp only [X, Y]; positivity
      have h2 := hdet_pos t ht θ
      nlinarith
    have hpos_neg : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), -(Y_t t θ * X_θ t θ - Y_θ t θ * X_t t θ) :=
      intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        hcont_int.neg.continuousOn (fun θ _ ↦ le_of_lt (neg_pos.mpr (hneg_pt θ)))
        ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, neg_pos.mpr (hneg_pt 0)⟩
    rw [intervalIntegral.integral_neg] at hpos_neg
    linarith
  -- Compute `J 1 - J 0 = ∫ t in 0..1, J' t < 0` using Fubini + FTC on `[0, 1] × [0, 2π]`
  -- via `intervalIntegral.integral_eq_sub_of_hasDerivAt` after verifying `HasDerivAt J (J' t) t`.
  have hJ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt J (J' t) t := fun t₀ _ ↦ by
    -- Exact `t`-derivative of the integrand `g(t, θ) = Y t θ * X_θ t θ`:
    -- `∂_t (Y * X_θ) = (Y_t * X_θ - Y_θ * X_t) + ∂_θ (Y * X_t)`.
    let g : ℝ → ℝ → ℝ := fun t θ ↦ Y t θ * X_θ t θ
    let g_t : ℝ → ℝ → ℝ := fun t θ ↦
      Y_t t θ * X_θ t θ + Y t θ * (X_t t θ * u_θ t θ + X t θ * (L * (2 * dα' θ + dβ' θ)))
    have hg_deriv : ∀ t θ, HasDerivAt (fun s ↦ g s θ) (g_t t θ) t := fun t θ ↦ by
      have hu_d : HasDerivAt (fun s ↦ u s θ) (u_t θ) t := by
        have h1 := ((hasDerivAt_id t).mul_const (dα θ)).const_add (α₀ θ)
        have h2 := ((hasDerivAt_id t).mul_const (dβ θ)).const_add (β₀ θ)
        convert ((h1.const_mul 2).add h2).const_mul L using 1
        · ext s; simp only [u, Pi.add_apply, id_eq]
        · dsimp only [u_t]; ring
      have hv_d : HasDerivAt (fun s ↦ v s θ) (v_t θ) t := by
        have h1 := ((hasDerivAt_id t).mul_const (dα θ)).const_add (α₀ θ)
        have h2 := ((hasDerivAt_id t).mul_const (dβ θ)).const_add (β₀ θ)
        convert (h1.add (h2.const_mul 2)).const_mul L using 1
        · ext s; simp only [v, Pi.add_apply, id_eq]
        · dsimp only [v_t]; ring
      have huθ_d : HasDerivAt (fun s ↦ u_θ s θ) (L * (2 * dα' θ + dβ' θ)) t := by
        have h1 := ((hasDerivAt_id t).mul_const (dα' θ)).const_add (α₀' θ)
        have h2 := ((hasDerivAt_id t).mul_const (dβ' θ)).const_add (β₀' θ)
        convert ((h1.const_mul 2).add h2).const_mul L using 1
        · ext s; simp only [u_θ, Pi.add_apply, id_eq]
        · ring
      have hY_d : HasDerivAt (fun s ↦ Y s θ) (Y_t t θ) t := by
        convert hv_d.exp using 1
      have hX_d : HasDerivAt (fun s ↦ X s θ) (X_t t θ) t := by
        convert hu_d.exp using 1
      have hXθ_d : HasDerivAt (fun s ↦ X_θ s θ)
          (X_t t θ * u_θ t θ + X t θ * (L * (2 * dα' θ + dβ' θ))) t :=
        hX_d.mul huθ_d
      exact hY_d.mul hXθ_d
    have hgt_cont : Continuous (fun p : ℝ × ℝ ↦ g_t p.1 p.2) := by
      have hα_c : Continuous (fun p : ℝ × ℝ ↦ α₀ p.2 + p.1 * dα p.2) :=
        (hα₀_c.comp continuous_snd).add (continuous_fst.mul (hdα_c.comp continuous_snd))
      have hβ_c : Continuous (fun p : ℝ × ℝ ↦ β₀ p.2 + p.1 * dβ p.2) :=
        (hβ₀_c.comp continuous_snd).add (continuous_fst.mul (hdβ_c.comp continuous_snd))
      have hα'_c : Continuous (fun p : ℝ × ℝ ↦ α₀' p.2 + p.1 * dα' p.2) :=
        (hα₀'_c.comp continuous_snd).add (continuous_fst.mul (hdα'_c.comp continuous_snd))
      have hβ'_c : Continuous (fun p : ℝ × ℝ ↦ β₀' p.2 + p.1 * dβ' p.2) :=
        (hβ₀'_c.comp continuous_snd).add (continuous_fst.mul (hdβ'_c.comp continuous_snd))
      have hX_c : Continuous (fun p : ℝ × ℝ ↦ X p.1 p.2) :=
        Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul hα_c).add hβ_c))
      have hY_c : Continuous (fun p : ℝ × ℝ ↦ Y p.1 p.2) :=
        Real.continuous_exp.comp (continuous_const.mul (hα_c.add (continuous_const.mul hβ_c)))
      have huθ_c : Continuous (fun p : ℝ × ℝ ↦ u_θ p.1 p.2) :=
        continuous_const.mul ((continuous_const.mul hα'_c).add hβ'_c)
      have hut_c : Continuous (fun p : ℝ × ℝ ↦ u_t p.2) :=
        continuous_const.mul ((continuous_const.mul (hdα_c.comp continuous_snd)).add
          (hdβ_c.comp continuous_snd))
      have hvt_c : Continuous (fun p : ℝ × ℝ ↦ v_t p.2) :=
        continuous_const.mul ((hdα_c.comp continuous_snd).add
          (continuous_const.mul (hdβ_c.comp continuous_snd)))
      have hdut_c : Continuous (fun p : ℝ × ℝ ↦ L * (2 * dα' p.2 + dβ' p.2)) :=
        continuous_const.mul ((continuous_const.mul (hdα'_c.comp continuous_snd)).add
          (hdβ'_c.comp continuous_snd))
      exact ((hY_c.mul hvt_c).mul (hX_c.mul huθ_c)).add
        (hY_c.mul (((hX_c.mul hut_c).mul huθ_c).add (hX_c.mul hdut_c)))
    -- Uniform bound on `|g_t t θ|` for `t ∈ [t₀ - 1, t₀ + 1]` and `θ ∈ [0, 2π]`.
    have hK_comp : IsCompact (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hgt_cont.continuousOn
    have hg_cont : ∀ t : ℝ, Continuous (fun θ ↦ g t θ) := fun t ↦ by
      have hu_c : Continuous (u t) :=
        continuous_const.mul ((continuous_const.mul (hα₀_c.add (continuous_const.mul hdα_c))).add
          (hβ₀_c.add (continuous_const.mul hdβ_c)))
      have hv_c : Continuous (v t) :=
        continuous_const.mul ((hα₀_c.add (continuous_const.mul hdα_c)).add
          (continuous_const.mul (hβ₀_c.add (continuous_const.mul hdβ_c))))
      have huθ_c : Continuous (u_θ t) :=
        continuous_const.mul ((continuous_const.mul (hα₀'_c.add (continuous_const.mul hdα'_c))).add
          (hβ₀'_c.add (continuous_const.mul hdβ'_c)))
      exact (Real.continuous_exp.comp hv_c).mul ((Real.continuous_exp.comp hu_c).mul huθ_c)
    have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Filter.Eventually.of_forall fun t ↦ (hg_cont t).aestronglyMeasurable)
      ((hg_cont t₀).intervalIntegrable 0 (2 * Real.pi))
      (hgt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ hθ t ht ↦ by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        exact hM (t, θ) ⟨⟨by linarith, by linarith⟩, ⟨le_of_lt hθ.1, hθ.2⟩⟩)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ M) MeasureTheory.volume 0 (2 * Real.pi))
      (Filter.Eventually.of_forall fun θ _ t _ ↦ hg_deriv t θ)
    -- Show `∫ g_t t₀ θ dθ = J' t₀` since `g_t t₀ θ - (Y_t X_θ - Y_θ X_t) = ∂_θ (Y * X_t)` integrates to 0.
    have hIBP : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Y_θ t₀ θ * X_t t₀ θ + Y t₀ θ * (X_t t₀ θ * u_θ t₀ θ + X t₀ θ * (L * (2 * dα' θ + dβ' θ)))) = 0 := by
      have hderiv_θ : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s ↦ Y t₀ s * X_t t₀ s)
            (Y_θ t₀ θ * X_t t₀ θ + Y t₀ θ * (X_t t₀ θ * u_θ t₀ θ + X t₀ θ * (L * (2 * dα' θ + dβ' θ)))) θ := by
        intro θ _
        have hu_d : HasDerivAt (fun s ↦ u t₀ s) (u_θ t₀ θ) θ := by
          have h1 := (hα₀_d θ).add ((hdα_d θ).const_mul t₀)
          have h2 := (hβ₀_d θ).add ((hdβ_d θ).const_mul t₀)
          convert ((h1.const_mul 2).add h2).const_mul L using 1
        have hv_d : HasDerivAt (fun s ↦ v t₀ s) (v_θ t₀ θ) θ := by
          have h1 := (hα₀_d θ).add ((hdα_d θ).const_mul t₀)
          have h2 := (hβ₀_d θ).add ((hdβ_d θ).const_mul t₀)
          convert (h1.add (h2.const_mul 2)).const_mul L using 1
        have hut_d : HasDerivAt u_t (L * (2 * dα' θ + dβ' θ)) θ := by
          convert (((hdα_d θ).const_mul 2).add (hdβ_d θ)).const_mul L using 1
        have hY_d : HasDerivAt (fun s ↦ Y t₀ s) (Y_θ t₀ θ) θ := by convert hv_d.exp using 1
        have hX_d : HasDerivAt (fun s ↦ X t₀ s) (X_θ t₀ θ) θ := by convert hu_d.exp using 1
        have hXt_d : HasDerivAt (fun s ↦ X_t t₀ s)
            (X_t t₀ θ * u_θ t₀ θ + X t₀ θ * (L * (2 * dα' θ + dβ' θ))) θ := by
          convert hX_d.mul hut_d using 1; dsimp only [X_θ, X_t]; ring
        exact hY_d.mul hXt_d
      have hcont_d : Continuous (fun θ ↦
          Y_θ t₀ θ * X_t t₀ θ + Y t₀ θ * (X_t t₀ θ * u_θ t₀ θ + X t₀ θ * (L * (2 * dα' θ + dβ' θ)))) := by
        have h1 : Continuous (fun θ ↦ g_t t₀ θ) := hgt_cont.comp (continuous_const.prodMk continuous_id)
        have h2 : Continuous (fun θ ↦ Y_t t₀ θ * X_θ t₀ θ - Y_θ t₀ θ * X_t t₀ θ) := by
          have hu_c : Continuous (u t₀) :=
            continuous_const.mul ((continuous_const.mul (hα₀_c.add (continuous_const.mul hdα_c))).add
              (hβ₀_c.add (continuous_const.mul hdβ_c)))
          have hv_c : Continuous (v t₀) :=
            continuous_const.mul ((hα₀_c.add (continuous_const.mul hdα_c)).add
              (continuous_const.mul (hβ₀_c.add (continuous_const.mul hdβ_c))))
          have huθ_c : Continuous (u_θ t₀) :=
            continuous_const.mul ((continuous_const.mul (hα₀'_c.add (continuous_const.mul hdα'_c))).add
              (hβ₀'_c.add (continuous_const.mul hdβ'_c)))
          have hvθ_c : Continuous (v_θ t₀) :=
            continuous_const.mul ((hα₀'_c.add (continuous_const.mul hdα'_c)).add
              (continuous_const.mul (hβ₀'_c.add (continuous_const.mul hdβ'_c))))
          have hut_c : Continuous u_t :=
            continuous_const.mul ((continuous_const.mul hdα_c).add hdβ_c)
          have hvt_c : Continuous v_t :=
            continuous_const.mul (hdα_c.add (continuous_const.mul hdβ_c))
          exact (((Real.continuous_exp.comp hv_c).mul hvt_c).mul
            ((Real.continuous_exp.comp hu_c).mul huθ_c)).sub
            (((Real.continuous_exp.comp hv_c).mul hvθ_c).mul
              ((Real.continuous_exp.comp hu_c).mul hut_c))
        convert h1.sub h2 using 1; ext θ; dsimp only [Pi.sub_apply, g_t]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_θ (hcont_d.intervalIntegrable _ _)]
      have hper : Y t₀ (2 * Real.pi) * X_t t₀ (2 * Real.pi) = Y t₀ 0 * X_t t₀ 0 := by
        have h1 := hα₀_per 0; have h2 := hβ₀_per 0; have h3 := hdα_per 0; have h4 := hdβ_per 0
        simp only [zero_add] at h1 h2 h3 h4
        simp only [Y, X_t, X, u, v, u_t, h1, h2, h3, h4]
      linarith
    have heq_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), g_t t₀ θ = J' t₀ := by
      have hdecomp : ∀ θ, g_t t₀ θ = (Y_t t₀ θ * X_θ t₀ θ - Y_θ t₀ θ * X_t t₀ θ) +
          (Y_θ t₀ θ * X_t t₀ θ + Y t₀ θ * (X_t t₀ θ * u_θ t₀ θ + X t₀ θ * (L * (2 * dα' θ + dβ' θ)))) :=
        fun θ ↦ by dsimp only [g_t]; ring
      simp_rw [hdecomp]
      have hint1 : IntervalIntegrable (fun θ ↦ Y_t t₀ θ * X_θ t₀ θ - Y_θ t₀ θ * X_t t₀ θ)
          MeasureTheory.volume 0 (2 * Real.pi) := by
        have hu_c : Continuous (u t₀) :=
          continuous_const.mul ((continuous_const.mul (hα₀_c.add (continuous_const.mul hdα_c))).add
            (hβ₀_c.add (continuous_const.mul hdβ_c)))
        have hv_c : Continuous (v t₀) :=
          continuous_const.mul ((hα₀_c.add (continuous_const.mul hdα_c)).add
            (continuous_const.mul (hβ₀_c.add (continuous_const.mul hdβ_c))))
        have huθ_c : Continuous (u_θ t₀) :=
          continuous_const.mul ((continuous_const.mul (hα₀'_c.add (continuous_const.mul hdα'_c))).add
            (hβ₀'_c.add (continuous_const.mul hdβ'_c)))
        have hvθ_c : Continuous (v_θ t₀) :=
          continuous_const.mul ((hα₀'_c.add (continuous_const.mul hdα'_c)).add
            (continuous_const.mul (hβ₀'_c.add (continuous_const.mul hdβ'_c))))
        have hut_c : Continuous u_t :=
          continuous_const.mul ((continuous_const.mul hdα_c).add hdβ_c)
        have hvt_c : Continuous v_t :=
          continuous_const.mul (hdα_c.add (continuous_const.mul hdβ_c))
        exact ((((Real.continuous_exp.comp hv_c).mul hvt_c).mul
          ((Real.continuous_exp.comp hu_c).mul huθ_c)).sub
          (((Real.continuous_exp.comp hv_c).mul hvθ_c).mul
            ((Real.continuous_exp.comp hu_c).mul hut_c))).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ ↦
          Y_θ t₀ θ * X_t t₀ θ + Y t₀ θ * (X_t t₀ θ * u_θ t₀ θ + X t₀ θ * (L * (2 * dα' θ + dβ' θ))))
          MeasureTheory.volume 0 (2 * Real.pi) := by
        have h1 : IntervalIntegrable (fun θ ↦ g_t t₀ θ) MeasureTheory.volume 0 (2 * Real.pi) :=
          (hgt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        convert h1.sub hint1 using 1; ext θ; dsimp only [g_t]; ring
      rw [intervalIntegral.integral_add hint1 hint2, hIBP, add_zero]
    rw [heq_int] at hdiff
    exact hdiff.2
  have hanti : StrictAntiOn J (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · exact continuousOn_iff_continuous_domRestrict.mpr
        (continuous_iff_continuousAt.mpr fun t ↦
          (hJ_deriv t.1 t.2).continuousAt.comp continuous_subtype_val.continuousAt)
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hJ_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
      exact hJ'_neg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  exact hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

end LogarithmicRigidity
