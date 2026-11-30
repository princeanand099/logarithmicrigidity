/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib

/-!
# Public Definitions for Logarithmic Rigidity and Algebraic Limit Cycles

This module contains **only** concrete, genuine mathematical definitions built directly
on Lean 4 core and Mathlib `v4.35.0` (zero `opaque` types, zero custom axioms, zero
hypothesis-bundle wrappers) for Prince Anand (November 2026),
*Logarithmic Rigidity and Algebraic Limit Cycles of Non-Dicritical Foliations*.
-/

namespace LogarithmicRigidity

/-! ## Section 1–2: Combinatorial Oval Bounds and Non-Dicriticality Criterion -/

/-- Parity indicator `a_m`: `1` if `m` is even, `0` if `m` is odd (Equation (1.2)). -/
def aVal (m : ℕ) : ℕ :=
  if Even m then 1 else 0

/-- Nodal algebraic limit cycle bound `H_nodal(m) = (m - 1)(m - 2) / 2 + a_m` (Equation (1.2)). -/
def Hnodal (m : ℕ) : ℕ :=
  (m - 1) * (m - 2) / 2 + aVal m

/-- Extended Harnack oval bound function `h : ℕ → ℕ` (Equation (2.3)). -/
def hBound : ℕ → ℕ
  | 0 => 0
  | d => (d - 1) * (d - 2) / 2 + aVal d

/-- Sharpened upper bound for `r ≢ 0` in Theorem 1.4(1). -/
def rNonZeroBound : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | m => m * (m - 1) / 2 - 1 + aVal (m + 1)

/-- Projectively invariant ratio `τ = (tr J)² / det J` at a non-degenerate singularity (Eq. (2.2)). -/
noncomputable def tauRatio (tr det : ℂ) : ℂ :=
  tr ^ 2 / det

/-- Predicate asserting that `τ` lies in the real ray `[4, ∞)`. -/
def InRealRayFour (τ : ℂ) : Prop :=
  τ.im = 0 ∧ (4 : ℝ) ≤ τ.re

/-- Predicate asserting that `τ ∉ [4, ∞)` (algebraic non-dicriticality criterion, Lemma 2.1). -/
def IsNonDicriticalTau (τ : ℂ) : Prop :=
  ¬ InRealRayFour τ

/-- Induced homogeneous 1-form `(A, B, C)` of degree `m + 1` from an affine system
`P = p + x * r`, `Q = q + y * r` (Equation (2.1)). -/
structure InducedOneForm (R : Type*) [CommRing R] where
  X : R
  Y : R
  Z : R
  Ph : R
  Qh : R
  Rh : R

/-- Component `A = Z * Qh + Y * Rh` of the induced homogeneous 1-form (2.1). -/
def InducedOneForm.A {R : Type*} [CommRing R] (ω : InducedOneForm R) : R :=
  ω.Z * ω.Qh + ω.Y * ω.Rh

/-- Component `B = -(Z * Ph + X * Rh)` of the induced homogeneous 1-form (2.1). -/
def InducedOneForm.B {R : Type*} [CommRing R] (ω : InducedOneForm R) : R :=
  -(ω.Z * ω.Ph + ω.X * ω.Rh)

/-- Component `C = Y * Ph - X * Qh` of the induced homogeneous 1-form (2.1). -/
def InducedOneForm.C {R : Type*} [CommRing R] (ω : InducedOneForm R) : R :=
  ω.Y * ω.Ph - ω.X * ω.Qh

/-! ## Genuine Projective Foliations, Formal Separatrices, and Planar Limit Cycles -/

/-- Formal partial derivative `∂/∂x_i` on `ℂ[[x, y]] = MvPowerSeries (Fin 2) ℂ`. -/
noncomputable def psDeriv (i : Fin 2) (p : MvPowerSeries (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.mk fun n ↦ ((n i + 1 : ℕ) : ℂ) * MvPowerSeries.coeff (n + Finsupp.single i 1) p

/-- Embedding of `ℂ[x, y]` into `ℂ[[x, y]]`. -/
noncomputable def mvPolyToPowerSeries (p : MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.mk fun n ↦ MvPolynomial.coeff n p

/-- A local foliation germ `a dx + b dy` on `(ℂ², 0)` is *non-dicritical* if only finitely
many distinct formal separatrix ideals `(g)` (`g ∈ ℂ[[x, y]]` irreducible, `g(0, 0) = 0`,
`g ∣ (a ∂_y g - b ∂_x g)`) pass through the origin (Section 2, p. 4). -/
def IsNonDicriticalGerm (a b : MvPowerSeries (Fin 2) ℂ) : Prop :=
  Set.Finite
    { I : Ideal (MvPowerSeries (Fin 2) ℂ) |
      ∃ g : MvPowerSeries (Fin 2) ℂ,
        Irreducible g ∧
        MvPowerSeries.constantCoeff g = 0 ∧
        g ∣ (a * psDeriv 1 g - b * psDeriv 0 g) ∧
        I = Ideal.span {g} }

/-- A holomorphic singular foliation `ℱ` of degree `m` on `ℂℙ²` defined by a homogeneous
polynomial 1-form `ω = A dX + B dY + C dZ` of degree `m + 1` satisfying Euler's projective
condition `X A + Y B + Z C = 0` (Section 2, p. 3). -/
structure HomogOneForm (m : ℕ) where
  A : MvPolynomial (Fin 3) ℂ
  B : MvPolynomial (Fin 3) ℂ
  C : MvPolynomial (Fin 3) ℂ
  homA : A.IsHomogeneous (m + 1)
  homB : B.IsHomogeneous (m + 1)
  homC : C.IsHomogeneous (m + 1)
  euler : MvPolynomial.X 0 * A + MvPolynomial.X 1 * B + MvPolynomial.X 2 * C = 0

/-- Saturation condition `gcd(A, B, C) = 1` in `ℂ[X, Y, Z]` (Section 2, p. 3). -/
def HomogOneForm.IsSaturated {m : ℕ} (ω : HomogOneForm m) : Prop :=
  ∀ H : MvPolynomial (Fin 3) ℂ, H ∣ ω.A → H ∣ ω.B → H ∣ ω.C → IsUnit H

/-- A projective point `[p₀ : p₁ : p₂] ∈ ℂℙ²` (`p ≠ 0`) lies in `Sing(ℱ)`. -/
def HomogOneForm.IsSingularAt {m : ℕ} (ω : HomogOneForm m) (p : Fin 3 → ℂ) : Prop :=
  p ≠ 0 ∧ MvPolynomial.eval p ω.A = 0 ∧ MvPolynomial.eval p ω.B = 0 ∧ MvPolynomial.eval p ω.C = 0

/-- Linear coordinate change `M : Fin 3 → Fin 3 → ℂ` restricted to the affine chart `Z = 1`:
maps `(x, y) ↦ M · (x, y, 1)ᵀ`. -/
noncomputable def chartLinearSubst (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (M i 0) * MvPolynomial.X 0 +
  MvPolynomial.C (M i 1) * MvPolynomial.X 1 +
  MvPolynomial.C (M i 2)

/-- First component `a(x, y)` of the pullback `M*ω` restricted to the affine chart `Z = 1`. -/
noncomputable def HomogOneForm.chartA {m : ℕ} (ω : HomogOneForm m)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  mvPolyToPowerSeries
    (MvPolynomial.C (M 0 0) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
     MvPolynomial.C (M 1 0) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
     MvPolynomial.C (M 2 0) * MvPolynomial.aeval (chartLinearSubst M) ω.C)

/-- Second component `b(x, y)` of the pullback `M*ω` restricted to the affine chart `Z = 1`. -/
noncomputable def HomogOneForm.chartB {m : ℕ} (ω : HomogOneForm m)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  mvPolyToPowerSeries
    (MvPolynomial.C (M 0 1) * MvPolynomial.aeval (chartLinearSubst M) ω.A +
     MvPolynomial.C (M 1 1) * MvPolynomial.aeval (chartLinearSubst M) ω.B +
     MvPolynomial.C (M 2 1) * MvPolynomial.aeval (chartLinearSubst M) ω.C)

/-- A singularity `p ∈ Sing(ℱ)` is *non-dicritical* if in local affine coordinates centered
at `p` (via an invertible projective linear change `M ∈ GL₃(ℂ)` with `M e₂ = p`), the
restricted foliation germ `a dx + b dy` is non-dicritical. -/
def HomogOneForm.IsNonDicriticalAt {m : ℕ} (ω : HomogOneForm m) (p : Fin 3 → ℂ) : Prop :=
  ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
    IsUnit M.det ∧ (∀ i : Fin 3, M i 2 = p i) ∧
    IsNonDicriticalGerm (ω.chartA M) (ω.chartB M)

/-- A homogeneous polynomial `F ∈ ℂ[X, Y, Z]` defines an `ℱ`-invariant curve if
`ω ∧ dF ≡ 0 (mod F)` (Section 2, p. 4). -/
def HomogOneForm.IsInvariantCurve {m : ℕ} (ω : HomogOneForm m)
    (F : MvPolynomial (Fin 3) ℂ) : Prop :=
  F ∣ (ω.B * MvPolynomial.pderiv 2 F - ω.C * MvPolynomial.pderiv 1 F) ∧
  F ∣ (ω.C * MvPolynomial.pderiv 0 F - ω.A * MvPolynomial.pderiv 2 F) ∧
  F ∣ (ω.A * MvPolynomial.pderiv 1 F - ω.B * MvPolynomial.pderiv 0 F)

/-- A reduced `ℱ`-invariant algebraic curve `S = {F = 0} ⊂ ℂℙ²` is *non-dicritical* if
every singularity of `ℱ` on `S` is non-dicritical. -/
def HomogOneForm.IsNonDicriticalCurve {m : ℕ} (ω : HomogOneForm m)
    (F : MvPolynomial (Fin 3) ℂ) : Prop :=
  F ≠ 0 ∧ Squarefree F ∧ ω.IsInvariantCurve F ∧
  ∀ p : Fin 3 → ℂ, MvPolynomial.eval p F = 0 → ω.IsSingularAt p → ω.IsNonDicriticalAt p

/-- A foliation `ω` is *logarithmic* with respect to a reduced curve `F = ∏_{i : Fin k} F_i`
if there exist `λ_i ∈ ℂ*` with `∑ λ_i deg F_i = 0` such that
`ω = ∑_i λ_i (∏_{j ≠ i} F_j) dF_i` (equivalently `ω / F = ∑_i λ_i dF_i / F_i`, Theorem 1.1). -/
def HomogOneForm.IsLogarithmic {m : ℕ} (ω : HomogOneForm m)
    (k : ℕ) (F_i : Fin k → MvPolynomial (Fin 3) ℂ) (d_i : Fin k → ℕ) : Prop :=
  ∃ lam : Fin k → ℂ,
    (∀ i, lam i ≠ 0) ∧
    (∑ i : Fin k, lam i * (d_i i : ℂ)) = 0 ∧
    ω.A = ∑ i : Fin k, MvPolynomial.C (lam i) *
      (∏ j ∈ Finset.univ.erase i, F_i j) * MvPolynomial.pderiv 0 (F_i i) ∧
    ω.B = ∑ i : Fin k, MvPolynomial.C (lam i) *
      (∏ j ∈ Finset.univ.erase i, F_i j) * MvPolynomial.pderiv 1 (F_i i) ∧
    ω.C = ∑ i : Fin k, MvPolynomial.C (lam i) *
      (∏ j ∈ Finset.univ.erase i, F_i j) * MvPolynomial.pderiv 2 (F_i i)

/-- A homogeneous polynomial `F ∈ ℂ[X, Y, Z]` defines a *smooth* projective curve if
`F_X = F_Y = F_Z = 0` has no nonzero solution in `ℂ³`. -/
def IsSmoothProjectiveCurve (F : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∀ p : Fin 3 → ℂ, p ≠ 0 →
    MvPolynomial.eval p (MvPolynomial.pderiv 0 F) ≠ 0 ∨
    MvPolynomial.eval p (MvPolynomial.pderiv 1 F) ≠ 0 ∨
    MvPolynomial.eval p (MvPolynomial.pderiv 2 F) ≠ 0

/-- A homogeneous 1-form `ω` is *real* if all coefficients of `A, B, C` are real. -/
def HomogOneForm.IsReal {m : ℕ} (ω : HomogOneForm m) : Prop :=
  (∀ e, (MvPolynomial.coeff e ω.A).im = 0) ∧
  (∀ e, (MvPolynomial.coeff e ω.B).im = 0) ∧
  (∀ e, (MvPolynomial.coeff e ω.C).im = 0)

/-- Real planar polynomial vector field `𝒳 = P(x, y) ∂_x + Q(x, y) ∂_y`. -/
structure PlanarPolyVF where
  P : MvPolynomial (Fin 2) ℝ
  Q : MvPolynomial (Fin 2) ℝ

/-- Evaluation of a real planar polynomial vector field at `(x, y) ∈ ℝ²`. -/
noncomputable def PlanarPolyVF.evalAt (X : PlanarPolyVF) (p : ℝ × ℝ) : ℝ × ℝ :=
  (MvPolynomial.eval ![p.1, p.2] X.P, MvPolynomial.eval ![p.1, p.2] X.Q)

/-- A standard degree-`m` real planar polynomial system (Eq. (1.1), `r ≡ 0`). -/
def PlanarPolyVF.IsStandardDeg (X : PlanarPolyVF) (m : ℕ) : Prop :=
  max X.P.totalDegree X.Q.totalDegree = m

/-- A real planar polynomial system of the form (1.3) with `r ≢ 0` homogeneous of degree `m`. -/
def PlanarPolyVF.IsForm13Nonzero (X : PlanarPolyVF) (m : ℕ) : Prop :=
  ∃ (p q r : MvPolynomial (Fin 2) ℝ),
    r ≠ 0 ∧ r.IsHomogeneous m ∧
    max (max p.totalDegree q.totalDegree) m = m ∧
    X.P = p + MvPolynomial.X 0 * r ∧
    X.Q = q + MvPolynomial.X 1 * r

/-- Homogenization of `f ∈ ℝ[x, y]` of degree `≤ d` into `ℂ[X, Y, Z]`. -/
noncomputable def homogenizeC (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 3) ℂ :=
  ∑ e ∈ f.support,
    MvPolynomial.monomial
      (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) +
        Finsupp.single 2 (d - (e 0 + e 1)))
      ((MvPolynomial.coeff e f : ℝ) : ℂ)

/-- Saturated projective foliation `ℱ` of degree `m'` induced by a real planar polynomial
vector field `X` (Section 2, Eq. (2.1)). -/
def PlanarPolyVF.InducesSaturatedFoliation (X : PlanarPolyVF) (m m' : ℕ)
    (ω : HomogOneForm m') : Prop :=
  ω.IsSaturated ∧
  ∃ H : MvPolynomial (Fin 3) ℂ, H ≠ 0 ∧ H.IsHomogeneous (m - m') ∧
    (let Ph := homogenizeC (m + 1) X.P
     let Qh := homogenizeC (m + 1) X.Q
     MvPolynomial.X 2 * (H * ω.A) = MvPolynomial.X 2 * Qh ∧
     MvPolynomial.X 2 * (H * ω.B) = -(MvPolynomial.X 2 * Ph) ∧
     H * ω.C = MvPolynomial.X 1 * (homogenizeC m X.P) - MvPolynomial.X 0 * (homogenizeC m X.Q) ∨
     ∃ (p q r : MvPolynomial (Fin 2) ℝ),
       p.totalDegree ≤ m ∧ q.totalDegree ≤ m ∧ (r = 0 ∨ r.IsHomogeneous m) ∧
       X.P = p + MvPolynomial.X 0 * r ∧ X.Q = q + MvPolynomial.X 1 * r ∧
       H * ω.A = MvPolynomial.X 2 * homogenizeC m q + MvPolynomial.X 1 * homogenizeC m r ∧
       H * ω.B = -(MvPolynomial.X 2 * homogenizeC m p + MvPolynomial.X 0 * homogenizeC m r) ∧
       H * ω.C = MvPolynomial.X 1 * homogenizeC m p - MvPolynomial.X 0 * homogenizeC m q)

/-- Genuine `C¹` periodic orbit `γ : ℝ → ℝ × ℝ` of minimal period `T > 0` for `X`. -/
def PlanarPolyVF.IsPeriodicOrbit (X : PlanarPolyVF) (T : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  0 < T ∧
  (∀ t, HasDerivAt (fun s ↦ (γ s).1) (X.evalAt (γ t)).1 t) ∧
  (∀ t, HasDerivAt (fun s ↦ (γ s).2) (X.evalAt (γ t)).2 t) ∧
  (∀ t, γ (t + T) = γ t) ∧
  (∀ s ∈ Set.Ioo (0 : ℝ) T, γ s ≠ γ 0)

/-- An *isolated periodic orbit* (limit cycle) of `X`. -/
def PlanarPolyVF.IsLimitCycle (X : PlanarPolyVF) (T : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  X.IsPeriodicOrbit T γ ∧
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Set.range γ ⊆ U ∧
    ∀ T' γ', X.IsPeriodicOrbit T' γ' → Set.range γ' ⊆ U → Set.range γ' = Set.range γ

/-- An *algebraic limit cycle* of `X`: a limit cycle lying on a nonzero invariant algebraic curve. -/
def PlanarPolyVF.IsAlgebraicLimitCycle (X : PlanarPolyVF) (T : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  X.IsLimitCycle T γ ∧
  ∃ (f K : MvPolynomial (Fin 2) ℝ),
    f ≠ 0 ∧
    X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f = K * f ∧
    ∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0

/-- A *hyperbolic repelling algebraic limit cycle* on a smooth invariant curve `{f = 0}` with
normal Floquet multiplier `exp(∫_0^T K(γ(t)) dt) > 1`. -/
def PlanarPolyVF.IsHyperbolicRepellingAlgebraicLimitCycle (X : PlanarPolyVF)
    (T : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  X.IsLimitCycle T γ ∧
  ∃ (f K : MvPolynomial (Fin 2) ℝ),
    f ≠ 0 ∧
    X.P * MvPolynomial.pderiv 0 f + X.Q * MvPolynomial.pderiv 1 f = K * f ∧
    (∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] f = 0) ∧
    (∀ t, MvPolynomial.eval ![(γ t).1, (γ t).2] (MvPolynomial.pderiv 0 f) ≠ 0 ∨
          MvPolynomial.eval ![(γ t).1, (γ t).2] (MvPolynomial.pderiv 1 f) ≠ 0) ∧
    1 < Real.exp (∫ t in (0 : ℝ)..T, MvPolynomial.eval ![(γ t).1, (γ t).2] K)

/-- The set of distinct algebraic limit cycle orbits (as subsets of `ℝ²`) of `X`. -/
def PlanarPolyVF.algebraicLimitCycleSet (X : PlanarPolyVF) : Set (Set (ℝ × ℝ)) :=
  { Γ : Set (ℝ × ℝ) | ∃ T γ, X.IsAlgebraicLimitCycle T γ ∧ Γ = Set.range γ }

/-! ## Section 5: Jacobian Syzygies and Degree-`(m + 1)` Irreducible Curves -/

/-- A triple `(P₁, P₂, P₃)` in `ℂ[X, Y, Z]` is a Jacobian syzygy of `F` if
`P₁ F_X + P₂ F_Y + P₃ F_Z = 0` (Proposition 5.1). -/
def IsJacobianSyzygy (F P₁ P₂ P₃ : MvPolynomial (Fin 3) ℂ) : Prop :=
  P₁ * MvPolynomial.pderiv 0 F + P₂ * MvPolynomial.pderiv 1 F + P₃ * MvPolynomial.pderiv 2 F = 0

/-- Homogeneous 1-form `ω = i_V i_E Ω` associated to a triple `V = (P₁, P₂, P₃)` in `ℂ[X, Y, Z]`,
with components `(P₂ Z - P₃ Y, P₃ X - P₁ Z, P₁ Y - P₂ X)` (Proposition 5.1(1)). -/
noncomputable def formOfSyzygy (P₁ P₂ P₃ : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ × MvPolynomial (Fin 3) ℂ × MvPolynomial (Fin 3) ℂ :=
  (P₂ * MvPolynomial.X 2 - P₃ * MvPolynomial.X 1,
   P₃ * MvPolynomial.X 0 - P₁ * MvPolynomial.X 2,
   P₁ * MvPolynomial.X 1 - P₂ * MvPolynomial.X 0)

/-- A triple `(a, b, c)` in a commutative ring `R` is a regular sequence of length 3. -/
def IsRegularSeq3 {R : Type*} [CommRing R] (a b c : R) : Prop :=
  (∀ x : R, x * a = 0 → x = 0) ∧
  (∀ x y : R, x * b = y * a → ∃ w : R, x = w * a) ∧
  (∀ x y z : R, x * c = y * a + z * b → ∃ u v : R, x = u * a + v * b)

/-- Section 5 curve `f_m(x, y) = x^m - y^m + x^{m+1} + 2 y^{m+1}` (Equation (5.2)). -/
def fmPoly (m : ℕ) (x y : ℂ) : ℂ :=
  x ^ m - y ^ m + x ^ (m + 1) + 2 * y ^ (m + 1)

/-- Partial derivative `∂f_m/∂x = (m + 1) x^{m-1} (x + m/(m+1))`. -/
def fmDx (m : ℕ) (x _y : ℂ) : ℂ :=
  (m : ℂ) * x ^ (m - 1) + ((m + 1 : ℕ) : ℂ) * x ^ m

/-- Partial derivative `∂f_m/∂y = 2(m + 1) y^{m-1} (y - m/(2(m+1)))`. -/
def fmDy (m : ℕ) (_x y : ℂ) : ℂ :=
  -((m : ℂ) * y ^ (m - 1)) + 2 * ((m + 1 : ℕ) : ℂ) * y ^ m

/-- Rational parametrization `x(t) = (t^m - 1) / (1 + 2 t^{m+1})` (Equation (5.5)). -/
noncomputable def xParam (m : ℕ) (t : ℂ) : ℂ :=
  (t ^ m - 1) / (1 + 2 * t ^ (m + 1))

/-- Rational parametrization `y(t) = t * x(t)` (Equation (5.5)). -/
noncomputable def yParam (m : ℕ) (t : ℂ) : ℂ :=
  t * xParam m t

/-- Vector field component `P_m(x, y; λ)` (Equation (5.3)). -/
noncomputable def PmVec (m : ℕ) (lam x y : ℂ) : ℂ :=
  -fmDy m x y + lam * x ^ (m - 1) * (x + 1) * (y - (m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)))

/-- Vector field component `Q_m(x, y; λ)` (Equation (5.4)). -/
noncomputable def QmVec (m : ℕ) (lam x y : ℂ) : ℂ :=
  fmDx m x y + lam * x ^ (m - 2) * y * (y - (1 : ℂ) / 2) * (x + (m : ℂ) / ((m + 1 : ℕ) : ℂ))

/-- Cofactor `K_m(x, y; λ)` (Equation (5.6)). -/
noncomputable def KmCof (m : ℕ) (lam x y : ℂ) : ℂ :=
  lam * ((m + 1 : ℕ) : ℂ) * x ^ (m - 2) *
    (x + (m : ℂ) / ((m + 1 : ℕ) : ℂ)) * (y - (m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)))

/-- Auxiliary polynomial `g_m(t; λ) = 2(m + 1)(2 t^{m+1} + 1) - λ t(2t + 1)` (Proposition 5.4). -/
def gmPoly (m : ℕ) (lam t : ℂ) : ℂ :=
  2 * ((m + 1 : ℕ) : ℂ) * (2 * t ^ (m + 1) + 1) - lam * t * (2 * t + 1)

/-- Linear `λ`-coefficient of `ρ_j(λ)` at a root `ω` of `2 ω^{m+1} + 1 = 0` (Proposition 5.4). -/
noncomputable def rhoLinearCoeff (m : ℕ) (ω : ℂ) : ℂ :=
  ((((m : ℂ) - 1) / 2 - ω) * (2 * ω + 1)) / (2 * (((m + 1 : ℕ) : ℂ) ^ 3) * (ω ^ m - 1))

/-- Divergence `div(𝒴_m)(x, y)` of the `λ`-perturbation vector field `𝒴_m` (Proposition 5.4). -/
noncomputable def divYm (m : ℕ) (x y : ℂ) : ℂ :=
  ((m : ℂ) * x ^ (m - 1) * y - (m : ℂ) ^ 2 / (2 * ((m + 1 : ℕ) : ℂ)) * x ^ (m - 1) +
    ((m - 1 : ℕ) : ℂ) * x ^ (m - 2) * y -
    (m : ℂ) * ((m - 1 : ℕ) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)) * x ^ (m - 2)) +
  (2 * x ^ (m - 1) * y - (1 : ℂ) / 2 * x ^ (m - 1) +
    2 * (m : ℂ) / ((m + 1 : ℕ) : ℂ) * x ^ (m - 2) * y -
    (m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)) * x ^ (m - 2))

/-- Scaled cofactor `K̃_m(x, y) = K_m(x, y; λ) / λ` (Proposition 5.4). -/
noncomputable def KmTilde (m : ℕ) (x y : ℂ) : ℂ :=
  ((m + 1 : ℕ) : ℂ) * x ^ (m - 2) *
    (x + (m : ℂ) / ((m + 1 : ℕ) : ℂ)) * (y - (m : ℂ) / (2 * ((m + 1 : ℕ) : ℂ)))

/-! ## Section 6 & Appendix A: Explicit 2-Nodal Quartic and Degree-3 Counterexample -/

/-- Explicit 2-nodal quartic `f(x, y)` (Equation (6.1)). -/
def quarticF {R : Type*} [CommRing R] (x y : R) : R :=
  2 * x ^ 4 + x ^ 3 - 2 * x ^ 2 * y ^ 2 + x ^ 2 * y - 8 * x ^ 2 + 2 * y ^ 4 + 4 * y ^ 2 + 2

/-- Partial derivative `∂f/∂x` of the quartic (6.1). -/
def quarticFx {R : Type*} [CommRing R] (x y : R) : R :=
  8 * x ^ 3 + 3 * x ^ 2 - 4 * x * y ^ 2 + 2 * x * y - 16 * x

/-- Partial derivative `∂f/∂y` of the quartic (6.1). -/
def quarticFy {R : Type*} [CommRing R] (x y : R) : R :=
  -4 * x ^ 2 * y + x ^ 2 + 8 * y ^ 3 + 8 * y

/-- Leading homogeneous quartic part `F_4(X, Y) = 2(X⁴ - X²Y² + Y⁴)`. -/
def quarticF4 {R : Type*} [CommRing R] (X Y : R) : R :=
  2 * (X ^ 4 - X ^ 2 * Y ^ 2 + Y ^ 4)

/-- Vector field component `P(x, y)` (Equation (6.2)). -/
def vecP {R : Type*} [CommRing R] (x y : R) : R :=
  8 * x ^ 3 + 172 * x ^ 2 * y - 39 * x ^ 2 + 48 * x * y ^ 3 + 12 * x * y ^ 2 -
    48 * x * y - 4 * x - 312 * y ^ 3 - 312 * y

/-- Vector field component `Q(x, y)` (Equation (6.2)). -/
def vecQ {R : Type*} [CommRing R] (x y : R) : R :=
  320 * x ^ 3 + 16 * x ^ 2 * y + 21 * x ^ 2 - 144 * x * y ^ 2 + 78 * x * y -
    612 * x + 48 * y ^ 4 + 8 * y ^ 3 + 48 * y ^ 2 + 8 * y

/-- Explicit 2-nodal quartic `f(x, y) ∈ ℝ[x, y]` as an `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def quarticFMv : MvPolynomial (Fin 2) ℝ :=
  quarticF (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Explicit degree-3 counterexample vector field (6.2) as a `PlanarPolyVF`. -/
noncomputable def counterexampleVF : PlanarPolyVF where
  P := vecP (MvPolynomial.X 0) (MvPolynomial.X 1)
  Q := vecQ (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Induced homogeneous 1-form of the degree-3 counterexample (6.2) restricted to
`L_∞ = {Z = 0}` via Equation (2.1). -/
def counterexampleLinfForm {R : Type*} [CommRing R] (X Y : R) : InducedOneForm R where
  X := X
  Y := Y
  Z := 0
  Ph := 8 * X ^ 3 + 172 * X ^ 2 * Y - 312 * Y ^ 3
  Qh := 320 * X ^ 3 + 16 * X ^ 2 * Y - 144 * X * Y ^ 2 + 8 * Y ^ 3
  Rh := 48 * Y ^ 3

/-- Cofactor `K(x, y)` for the counterexample system (Proposition 6.2). -/
def cofactorK {R : Type*} [CommRing R] (x y : R) : R :=
  32 * x ^ 2 + 48 * x * y + 192 * y ^ 3 + 32 * y ^ 2

/-- Jacobian trace `tr J(x, y) = P_x + Q_y` of the counterexample system (6.2). -/
def jacTr {R : Type*} [CommRing R] (x y : R) : R :=
  (24 * x ^ 2 + 344 * x * y - 78 * x + 48 * y ^ 3 + 12 * y ^ 2 - 48 * y - 4) +
  (16 * x ^ 2 - 288 * x * y + 78 * x + 192 * y ^ 3 + 24 * y ^ 2 + 96 * y + 8)

/-- Jacobian determinant `det J(x, y) = P_x Q_y - P_y Q_x` of the counterexample system (6.2). -/
def jacDet {R : Type*} [CommRing R] (x y : R) : R :=
  (24 * x ^ 2 + 344 * x * y - 78 * x + 48 * y ^ 3 + 12 * y ^ 2 - 48 * y - 4) *
    (16 * x ^ 2 - 288 * x * y + 78 * x + 192 * y ^ 3 + 24 * y ^ 2 + 96 * y + 8) -
  (172 * x ^ 2 + 144 * x * y ^ 2 + 24 * x * y - 48 * x - 936 * y ^ 2 - 312) *
    (960 * x ^ 2 + 32 * x * y + 42 * x - 144 * y ^ 2 + 78 * y - 612)

/-- Irreducible degree-4 resultant factor `q_4(x)` (Proposition 6.2). -/
def q4Poly {R : Type*} [CommRing R] (x : R) : R :=
  2304 * x ^ 4 - 44160 * x ^ 3 + 352880 * x ^ 2 - 1354536 * x + 2169793

/-- Irreducible degree-6 resultant factor `q_6(x)` (Proposition 6.2). -/
def q6Poly {R : Type*} [CommRing R] (x : R) : R :=
  6144000 * x ^ 6 + 2645104 * x ^ 5 - 36117968 * x ^ 4 - 10114508 * x ^ 3 +
    70562515 * x ^ 2 + 9639428 * x - 45929728

/-- Minimal polynomial `M_4(τ)` of `τ` on the `q_4 = 0` stratum (Appendix A). -/
def M4Poly {R : Type*} [CommRing R] (τ : R) : R :=
  90300372977677627797217040238637109248 * τ ^ 4 -
  2279558135214916933942611069746197644288 * τ ^ 3 +
  21580251865599942120239917323725565102528 * τ ^ 2 -
  90801612796538526687818920091684644325136 * τ +
  143276813705244499010518737554045186664681

/-- Minimal polynomial `M_6(τ)` of `τ` on the `q_6 = 0` stratum (Appendix A). -/
def M6Poly {R : Type*} [CommRing R] (τ : R) : R :=
  9085066411799807613360657507731924859835476058112 * τ ^ 6 -
  148638225088493798824420464853313190892178489600 * τ ^ 5 +
  1011925311981483113020798910403905630277557568 * τ ^ 4 -
  3673940314571771932230387313318209571442400 * τ ^ 3 +
  7506981684801179908056588918973370174874 * τ ^ 2 -
  8177684530001167096699229867010973851 * τ +
  3696784356897634041034466249235600

/-- Scaled auxiliary polynomial `32000 * g_1(x, y)` (Proposition 6.3). -/
def g1Scaled {R : Type*} [CommRing R] (x y : R) : R :=
  -2713 * x ^ 3 + 678 * x ^ 2 * y - 15081 * x ^ 2 - 18 * x * y ^ 2 +
    2399 * x * y - 6176 * x + 111 * y ^ 3 + 2186 * y ^ 2 + 1537 * y

/-- Scaled shifted cofactor `32000 * H_1(x, y) = 32000 * (K + P g_{1,x} + Q g_{1,y})`. -/
def H1Scaled {R : Type*} [CommRing R] (x y : R) : R :=
  32000 * cofactorK x y +
    vecP x y * (-8139 * x ^ 2 + 1356 * x * y - 30162 * x - 18 * y ^ 2 + 2399 * y - 6176) +
    vecQ x y * (678 * x ^ 2 - 36 * x * y + 2399 * x + 333 * y ^ 2 + 4372 * y + 1537)

/-- Scaled auxiliary polynomial `3200 * g_2(x, y)` (Proposition 6.3). -/
def g2Scaled {R : Type*} [CommRing R] (x y : R) : R :=
  762 * x ^ 2 + 77 * x * y + 879 * x - 510 * y ^ 2 - 142 * y

/-- Scaled shifted cofactor `3200 * H_2(x, y) = 3200 * (K + P g_{2,x} + Q g_{2,y})`. -/
def H2Scaled {R : Type*} [CommRing R] (x y : R) : R :=
  3200 * cofactorK x y +
    vecP x y * (1524 * x + 77 * y + 879) +
    vecQ x y * (77 * x - 1020 * y - 142)

end LogarithmicRigidity
