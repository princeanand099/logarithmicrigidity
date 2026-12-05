# Manuscript-to-Lean Correspondence

All 5 locked headline theorems in `comparator/Challenge.lean` are proved unconditionally in `LogarithmicRigidity` using only Mathlib `v4.35.0` and `[propext, Classical.choice, Quot.sound]` (0 custom axioms, 0 `sorry`, 0 `opaque` interfaces).

| Manuscript Result | Section | Entry Module | Locked Declaration | Axioms |
|---|---|---|---|---|
| **Lemma 2.1** (non-dicritical germ criterion) | §2 | `LogarithmicRigidity/FormalSeparatrix.lean` | `lemma_2_1_nondicritical_germ` | Standard 3 only |
| **Theorem 1.1** (logarithmic rigidity & `k ≥ 3`) | §1, §3 | `LogarithmicRigidity/Section3CarnicerFull.lean` | `theorem_1_1_logarithmic_rigidity` | Standard 3 only |
| **Theorem 1.2** (standard bound `≤ H_nodal(m)` & sharpness) | §1, §4 | `LogarithmicRigidity/Section4HarnackCurve.lean` | `theorem_1_2_standard_bound_and_sharpness` | Standard 3 only |
| **Theorem 1.3** (degree `m + 1` nonexistence & existence) | §1, §5 | `LogarithmicRigidity/Section5Part1Full.lean`, `Section5OriginNonDicritical.lean` | `theorem_1_3_degree_m_plus_one` | Standard 3 only |
| **Theorem 1.4** (`r ≢ 0` bounds & `m = 3` quartic counterexample) | §1, §6, App. A | `LogarithmicRigidity/Section6Part1Full.lean`, `Section6LimitCyclesFull.lean` | `theorem_1_4_r_nonzero_bounds_and_counterexample` | Standard 3 only |

## Key Supporting Pillars

- **§2 Formal Geometry & Blow-ups**: `Preliminaries.lean`, `FormalPowerSeriesCalculus.lean`, `FormalBlowupCore.lean`, `FormalBlowupShift.lean`, `WeierstrassPrep.lean`, `FormalSeparatrix.lean`.
- **§3 Carnicer's Bound, Valuations & Logarithmic Rigidity**: `ProjectiveBezoutCore.lean`, `Section3ValuationCore.lean`, `Section3AlgebraicCoreA.lean`, `Section3ResidueValuation.lean`, `Section3LocalCarnicer.lean`, `Section3BlowupRigidity.lean`, `Section3CarnicerBridge.lean`, `Section3CarnicerFull.lean`.
- **§4 Real Logarithmic Obstruction, Harnack Curves & Christopher Construction**: `RealLogarithmicCalculus.lean`, `Section4UpperBound.lean`, `Section4SharpnessLinear.lean`, `Section4ChristopherForm.lean`, `Section4ChristopherDynamics.lean`, `Section4ChristopherGeneric.lean`, `Section4HarnackExistenceCore.lean`, `Section4HarnackCurveOdd.lean`, `Section4HarnackCurveEvenCore.lean`, `Section4HarnackCurveCollarBase.lean`, `Section4HarnackCurveCollarGaps.lean`, `Section4HarnackCurveCollar.lean`, `Section4HarnackCurveEven.lean`, `Section4HarnackCurve.lean`.
- **§5 Degree `m + 1` Rigidity & Existence**: `JacobianSyzygies.lean`, `SyzygyKoszul.lean`, `Section5Completeness.lean`, `Section5Part1Full.lean`, `Section5ExistenceFull.lean`, `Section5OriginNonDicritical.lean`.
- **§6 `r ≢ 0` Bounds & Explicit Quartic Counterexample**: `CaseRNonZero.lean`, `CounterexampleCert.lean`, `Section6GeometryCert.lean`, `Section6ElimCert.lean`, `Section6RealSingFree.lean`, `Section6Q4Cert.lean`, `Section6Q6Cert.lean`, `Section6Part1Quartic.lean`, `Section6Part1Full.lean`, `Section6LimitCyclesFull.lean`.
- **Export & Verification**: `LogarithmicRigidity/HeadlineTheorems.lean`, `LogarithmicRigidity/AuditAxioms.lean`, `LogarithmicRigidity.lean`, `comparator/ChallengeDefs.lean`, `comparator/Challenge.lean`, `comparator/Solution.lean`.
