# Proof Architecture

1. **Formal Power Series, Blow-Ups, and Non-Dicritical Germs (Section 2)**
   - `Preliminaries` establishes the induced projective 1-form Euler identity, the $\tau$-ratio criterion (`lemma_2_1_tau_ratio_criterion`), and monotonicity/superadditivity of `hBound` (`lemma_2_4_hBound_mono_superadd`).
   - `FormalPowerSeriesCalculus`, `FormalBlowupCore`, `FormalBlowupShift`, `WeierstrassPrep`, and `FormalSeparatrix` develop bivariate formal power series derivations, Weierstrass preparation, formal diagonalization, and finiteness of formal separatrix ideals, proving `lemma_2_1_nondicritical_germ`.
   - `ProjectiveBezoutCore` and `ProjectiveBezout` prove Sylvester resultant homogeneity, existence of common projective roots, and regular-sequence properties of smooth projective curves.

2. **Carnicer's Bound, Valuations, and Logarithmic Rigidity (Section 3)**
   - `Section3Discriminant`, `Section3LocalCarnicer`, `Section3CarnicerTangency`, `Section3BlowupRigidity`, and `Section3CarnicerMain` prove the local tangency and blow-up order inequality (`local_carnicer_order_le`).
   - `Section3ValuationCore`, `Section3AlgebraicCoreA`, `Section3AlgebraicCore`, `Section3ResidueValuation`, and `Section3CarnicerBridge` establish local valuation-ring membership for Poincaré residues (`residue_mem_valuationSubring`) and complex residue fields on curve function fields.
   - `Section3CarnicerDegreeBound`, `Section3Part2Full`, and `Section3CarnicerFull` prove Carnicer's degree bound (`carnicer_degree_bound`), the component lower bound $k \ge 3$ (`theorem_1_1_part2_ge_three`), and `theorem_1_1_logarithmic_rigidity_full`.

3. **Real Logarithmic Obstruction, Harnack Curves, and Sharpness (Section 4)**
   - `RealLogarithmicCalculus`, `Section4RealDescent`, `Section4PeriodAnnulus`, and `Section4Prop41Full` prove the real logarithmic first-integral obstruction (`prop_4_1_no_purely_real_logarithmic_limit_cycle`) and affine degree bound.
   - `Section4HarnackBoundCore`, `Section4HarnackBound`, `Section4UpperBoundCore`, and `Section4UpperBound` prove the standard upper bound $\le H_{\mathrm{nodal}}(m)$ (`theorem_1_2_standard_upper_bound`).
   - `Section4SharpnessLinear`, `Section4ChristopherForm`, `Section4ChristopherDynamics`, `Section4ChristopherGenericCore`, `Section4ChristopherGeneric`, `Section4HarnackExistenceCore`, `Section4HarnackExistence`, `Section4HarnackCurveCore`, `Section4HarnackCurveHex`, `Section4HarnackCurveOdd`, `Section4HarnackCurveEvenCore`, `Section4HarnackCurveCollarBase`, `Section4HarnackCurveCollarGaps`, `Section4HarnackCurveCollar`, `Section4HarnackCurveLens`, `Section4HarnackCurveEven`, and `Section4HarnackCurve` construct maximal real Harnack curves for odd and even degrees together with Christopher's perturbation, proving `theorem_1_2_full`.

4. **Degree $m + 1$ Invariant Curves (Section 5)**
   - `JacobianSyzygies`, `SyzygyKoszul`, and `Section5Part1Full` establish the Euler–Koszul syzygy correspondence (`prop_5_1_syzygy_correspondence`) and nonexistence of smooth irreducible non-dicritical invariant curves of degree $m + 1$ (`theorem_1_3_part1_full`).
   - `Section5Completeness`, `Section5SmoothNonDicritical`, `Section5ExistenceFull`, and `Section5OriginNonDicritical` construct the real saturated degree-$m$ foliation and real irreducible non-dicritical curve of degree $m + 1$ for every $m \ge 2$ (`theorem_1_3_part2_existence_full`).

5. **Nonzero $r$ Bounds and Explicit Quartic Counterexample (Section 6)**
   - `CaseRNonZero`, `Section6Part1Base`, `Section6Part1Core`, `Section6SingularSyzygy`, `Section6Part1NodalCore`, `Section6Part1Nodal`, `Section6Part1QuarticCore`, `Section6Part1Quartic`, and `Section6Part1Full` prove the $r \not\equiv 0$ algebraic limit cycle upper bound $\le \mathrm{rNonZeroBound}(m)$ for foliation degree $m$ (`theorem_1_4_part1_full`).
   - `CounterexampleCert`, `Section6GeometryCert`, `Section6ElimCert`, `Section6RealSingFree`, `Section6Q4Cert`, `Section6Q6Cert`, `Section6ProjectiveFull`, and `Section6LimitCyclesFull` verify the geometry, irreducibility, global non-dicriticality, and positive Floquet integrals of two distinct hyperbolic repelling algebraic limit cycles on `quarticFMv` (`theorem_1_4_part2_counterexample_full`).

6. **Verification**
   - `HeadlineTheorems` exports Theorems 1.1–1.4 together with the 2 merged main challenge theorems (`logarithmic_rigidity_and_invariant_curves`, `algebraic_limit_cycles_nondicritical_foliations`) locked in `comparator/Challenge.lean`.
   - `SanityChecks` verifies small-case evaluations of `Hnodal`, `hBound`, `rNonZeroBound`, and concrete witnesses.
   - `AuditAxioms` prints axiom dependencies for 45 declarations.
   - `comparator/` provides standalone statement definitions (`ChallengeDefs.lean`), challenge statements (`Challenge.lean`), and proofs (`Solution.lean`) checked by `lake comparator`.
