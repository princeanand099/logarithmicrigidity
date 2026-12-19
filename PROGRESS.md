# Module Inventory

73 library modules under `LogarithmicRigidity/`, together with standalone comparator modules under `comparator/`.

| Module | Contents |
| :--- | :--- |
| `LogarithmicRigidity.Preliminaries` | Induced 1-form Euler identity, `lemma_2_1_tau_ratio_criterion`, `lemma_2_4_hBound_mono_superadd` |
| `LogarithmicRigidity.RealLogarithmicCalculus` | `prop_4_1_local_first_integral_const` |
| `LogarithmicRigidity.FormalPowerSeriesCalculus` | Bivariate formal power series calculus, `isNonDicriticalGerm_of_axis_normal_form` |
| `LogarithmicRigidity.FormalBlowupCore` | Order inequalities and blow-up divisibility in `ℂ[[x, y]]` |
| `LogarithmicRigidity.FormalBlowupShift` | Shifted blow-up substitutions and power-series coefficient identities |
| `LogarithmicRigidity.WeierstrassPrep` | `weierstrass_preparation`, prime transfer, `invariant_of_prime_dvd` |
| `LogarithmicRigidity.FormalSeparatrix` | Formal diagonalization, `exists_rectifying_equiv`, `lemma_2_1_nondicritical_germ` |
| `LogarithmicRigidity.SyzygyKoszul` | `theorem_1_3_part1_koszul_rigidity`, `lemma_5_2_Linf_smooth`, `lemma_5_3_Linf_disjoint`, `prop_5_4_param_factorization` |
| `LogarithmicRigidity.JacobianSyzygies` | `prop_5_1_euler_homogeneous`, `lemma_5_2_curve_Cm_geometry`, `lemma_5_3_foliation_Fm_cofactor_origin`, `prop_5_4_and_theorem_1_3_part2` |
| `LogarithmicRigidity.ProjectiveBezoutCore` | Sylvester resultant homogeneity, `exists_common_projective_root` |
| `LogarithmicRigidity.ProjectiveBezout` | Homogenization identities, `isSmoothProjectiveCurve_isRegularSeq3` |
| `LogarithmicRigidity.Section3ValuationCore` | `isLogarithmic_of_constant_residues`, integrality-to-constant lemma |
| `LogarithmicRigidity.Section3ResidueValuation` | Polynomial shifted blow-ups, maximal-ideal calculus, `residue_mem_valuationSubring` |
| `LogarithmicRigidity.Section3Discriminant` | Coordinate-swap invariance and discriminant calculus for Weierstrass polynomials |
| `LogarithmicRigidity.Section3AlgebraicCoreA` | Jacobian divisibility and bivariate polynomial reduction |
| `LogarithmicRigidity.Section3AlgebraicCore` | `homog_const_of_jacobian_dvd`, `isLogarithmic_of_isClosedDiv` |
| `LogarithmicRigidity.Section3BlowupRigidity` | Blow-down irreducibility, `isNonDicriticalGerm_blowXC` |
| `LogarithmicRigidity.Section3LocalCarnicer` | Curve evaluation along formal branches, `tangentCone_ne_zero_of_isNonDicriticalGerm` |
| `LogarithmicRigidity.Section3CarnicerTangency` | Strict-transform squarefreeness and `yOrder_blowXC_eq_rootMultiplicity` |
| `LogarithmicRigidity.Section3CarnicerBridge` | Complex residue fields on curve function fields, `exists_nonDicritical_chart_at` |
| `LogarithmicRigidity.Section3CarnicerMain` | `carnicer_tangency`, `local_carnicer_order_le` |
| `LogarithmicRigidity.Section3CarnicerFull` | `constant_residue_of_nonDicritical`, `theorem_1_1_logarithmic_rigidity_full` |
| `LogarithmicRigidity.Section3CarnicerDegreeBound` | `carnicer_degree_bound` |
| `LogarithmicRigidity.Section3Part2Full` | `theorem_1_1_part2_ge_three` |
| `LogarithmicRigidity.Section4RealDescent` | Conjugation descent and `real_logarithmic_affine_identity` |
| `LogarithmicRigidity.Section4PeriodAnnulus` | Nearby ODE solutions, `not_isLimitCycle_of_local_first_integral` |
| `LogarithmicRigidity.Section4Prop41Full` | `prop_4_1_no_purely_real_logarithmic_limit_cycle`, `prop_4_1_real_affine_degree_bound` |
| `LogarithmicRigidity.Section4SharpnessLinear` | Linear focus witness, `theorem_1_2_sharpness_m1` |
| `LogarithmicRigidity.Section4HarnackBoundCore` | Real Sylvester resultant degree bounds |
| `LogarithmicRigidity.Section4HarnackBound` | `bezout_weighted_count_le`, `harnack_periodicOrbits_on_irred` |
| `LogarithmicRigidity.Section4UpperBoundCore` | Complex homogenization helpers and degree-0 nonexistence |
| `LogarithmicRigidity.Section4UpperBound` | `theorem_1_2_standard_upper_bound` |
| `LogarithmicRigidity.Section4ChristopherDynamics` | Hamiltonian reparametrization, `christopherVF_oval_isAlgebraicLimitCycle` |
| `LogarithmicRigidity.Section4ChristopherForm` | `christopherForm_isNonDicritical_global` |
| `LogarithmicRigidity.Section4HarnackExistenceCore` | Implicit zero uniqueness and uniform perturbation bounds |
| `LogarithmicRigidity.Section4HarnackExistence` | `smoothOval_persist`, `smoothOval_of_starShaped_annulus` |
| `LogarithmicRigidity.Section4HarnackCurveCore` | Möbius coordinate maps for real algebraic oval construction |
| `LogarithmicRigidity.Section4HarnackCurveHex` | Hexagonal log-map geometry, `smoothOval_of_hexStar` |
| `LogarithmicRigidity.Section4HarnackCurveOdd` | `harnack_curve_exists_odd` |
| `LogarithmicRigidity.Section4HarnackCurveEvenCore` | Parity signs and hexagonal-star oval extraction for even degree |
| `LogarithmicRigidity.Section4HarnackCurveCollarBase` | Convexity and bijectivity of the outer collar map |
| `LogarithmicRigidity.Section4HarnackCurveCollarGaps` | `outer_collar_gaps` |
| `LogarithmicRigidity.Section4HarnackCurveCollar` | `evenViroPoly_outer_oval` |
| `LogarithmicRigidity.Section4HarnackCurveLens` | `smoothOval_of_mobius_annulus`, `smoothOval_of_mobius_annulus_pos_y` |
| `LogarithmicRigidity.Section4HarnackCurveEven` | `evenViroPoly_interior_oval`, `harnack_curve_exists_even` |
| `LogarithmicRigidity.Section4HarnackCurve` | `harnack_curve_exists`, `theorem_1_2_sharpness_ge2`, `theorem_1_2_full` |
| `LogarithmicRigidity.Section4ChristopherGenericCore` | Generic perturbation and Hamiltonian reparametrization of smooth ovals |
| `LogarithmicRigidity.Section4ChristopherGeneric` | `christopherForm_isSaturated_of_detJ_ne_zero`, `theorem_1_2_sharpness_of_harnack_curve` |
| `LogarithmicRigidity.Section5SmoothNonDicritical` | `foliationFm_smooth_sing_nondicritical` (non-dicriticality at smooth singularities) |
| `LogarithmicRigidity.Section5Completeness` | `lemma_5_2_Fm_no_common_root_Linf`, `lemma_5_3_Pm_Qm_coprime`, `lemma_5_3_blowup_origin`, `prop_5_4_div_and_asymp` |
| `LogarithmicRigidity.Section5Part1Full` | `theorem_1_3_part1_full` |
| `LogarithmicRigidity.Section5ExistenceFull` | Saturation, invariance, and smooth-singularity non-dicriticality for `foliationFm` |
| `LogarithmicRigidity.Section5OriginNonDicritical` | `foliationFm_origin_nondicritical`, `theorem_1_3_part2_existence_full` |
| `LogarithmicRigidity.CaseRNonZero` | `hBound_le_rNonZeroBound`, `lemma_6_1_quartic_geometry` |
| `LogarithmicRigidity.CounterexampleCert` | `prop_6_2_counterexample_nondicritical`, `prop_6_3_and_theorem_1_4_part2` |
| `LogarithmicRigidity.Section6RealSingFree` | `prop_6_2_no_real_singularity_on_quartic` |
| `LogarithmicRigidity.Section6Q4Cert` | `prop_6_2_q4_stratum_nondicritical` |
| `LogarithmicRigidity.Section6Q6Cert` | `prop_6_2_q6_stratum_nondicritical`, `prop_6_2_all_affine_singularities_nondicritical` |
| `LogarithmicRigidity.Section6ElimCert` | `sing_PQ_elim`, `floquet_integral_pos_oval1`, `floquet_integral_pos_oval2` |
| `LogarithmicRigidity.Section6GeometryCert` | `quartic_real_compact`, `quartic_real_smooth_and_sign`, `counterexample_saturation_cert` |
| `LogarithmicRigidity.Section6ProjectiveFull` | `quarticFMv_homog_irreducible` |
| `LogarithmicRigidity.Section6LimitCyclesFull` | Global periodic orbits, topological isolation, `theorem_1_4_part2_counterexample_full` |
| `LogarithmicRigidity.Section6SingularSyzygy` | Nodal branch series, `nodal_tangent_line_dicritical` |
| `LogarithmicRigidity.Section6Part1Base` | Weighted Bézout count with cusps |
| `LogarithmicRigidity.Section6Part1Core` | `singular_curve_orbit_bound_ge_five` |
| `LogarithmicRigidity.Section6Part1NodalCore` | `koszul_quartic_dicritical_at_smooth`, nodal quartic irreducibility |
| `LogarithmicRigidity.Section6Part1Nodal` | `one_nodal_quartic_normalized_not_nondicritical` |
| `LogarithmicRigidity.Section6Part1QuarticCore` | `singular_quartic_two_sing_contradiction` |
| `LogarithmicRigidity.Section6Part1Quartic` | `singular_quartic_orbit_bound` |
| `LogarithmicRigidity.Section6Part1Full` | `theorem_1_4_part1_full` |
| `LogarithmicRigidity.HeadlineTheorems` | Exports of Theorems 1.1–1.4 and the 2 merged main challenge theorems matching `comparator/Challenge.lean` |
| `LogarithmicRigidity.SanityChecks` | Small-case evaluations and witness checks |
| `LogarithmicRigidity.AuditAxioms` | `#print axioms` audit across 45 declarations |
