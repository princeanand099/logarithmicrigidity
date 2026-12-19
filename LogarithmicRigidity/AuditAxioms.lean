/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import LogarithmicRigidity

/-!
# Axiom Audit for All Main and Supporting Theorems

Every output must be strictly a subset of `[propext, Classical.choice, Quot.sound]`.
-/

-- 2 Locked Main Theorems (comparator/Challenge.lean)
#print axioms LogarithmicRigidity.logarithmic_rigidity_and_invariant_curves
#print axioms LogarithmicRigidity.algebraic_limit_cycles_nondicritical_foliations

-- 4 Individual Headline Theorems & Lemma 2.1
#print axioms LogarithmicRigidity.lemma_2_1_nondicritical_germ
#print axioms LogarithmicRigidity.theorem_1_1_logarithmic_rigidity
#print axioms LogarithmicRigidity.theorem_1_2_standard_bound_and_sharpness
#print axioms LogarithmicRigidity.theorem_1_3_degree_m_plus_one
#print axioms LogarithmicRigidity.theorem_1_4_r_nonzero_bounds_and_counterexample

-- Key Intermediate Theorems
#print axioms LogarithmicRigidity.carnicer_degree_bound
#print axioms LogarithmicRigidity.induced_one_form_euler
#print axioms LogarithmicRigidity.lemma_2_1_tau_ratio_criterion
#print axioms LogarithmicRigidity.lemma_2_4_hBound_mono_superadd
#print axioms LogarithmicRigidity.prop_4_1_local_first_integral_const
#print axioms LogarithmicRigidity.prop_5_1_euler_homogeneous
#print axioms LogarithmicRigidity.prop_5_1_euler_kernel_surj
#print axioms LogarithmicRigidity.prop_5_1_syzygy_correspondence
#print axioms LogarithmicRigidity.prop_5_1_koszul_pencil_forms
#print axioms LogarithmicRigidity.theorem_1_3_part1_koszul_rigidity
#print axioms LogarithmicRigidity.lemma_5_2_curve_Cm_geometry
#print axioms LogarithmicRigidity.lemma_5_2_Linf_smooth
#print axioms LogarithmicRigidity.lemma_5_2_param_surjective
#print axioms LogarithmicRigidity.lemma_5_2_Fm_no_common_root_Linf
#print axioms LogarithmicRigidity.lemma_5_3_foliation_Fm_cofactor_origin
#print axioms LogarithmicRigidity.lemma_5_3_Linf_disjoint
#print axioms LogarithmicRigidity.lemma_5_3_Pm_Qm_coprime
#print axioms LogarithmicRigidity.lemma_5_3_blowup_origin
#print axioms LogarithmicRigidity.prop_5_4_param_factorization
#print axioms LogarithmicRigidity.prop_5_4_div_and_asymp
#print axioms LogarithmicRigidity.prop_5_4_and_theorem_1_3_part2
#print axioms LogarithmicRigidity.lemma_6_1_quartic_geometry
#print axioms LogarithmicRigidity.quartic_Linf_smooth
#print axioms LogarithmicRigidity.quartic_real_compact
#print axioms LogarithmicRigidity.quartic_real_smooth_and_sign
#print axioms LogarithmicRigidity.quartic_hessian_nodes
#print axioms LogarithmicRigidity.sing_Linf_empty
#print axioms LogarithmicRigidity.counterexample_saturation_cert
#print axioms LogarithmicRigidity.sing_PQ_elim
#print axioms LogarithmicRigidity.sing_PQ_x_zero
#print axioms LogarithmicRigidity.prop_6_2_counterexample_nondicritical
#print axioms LogarithmicRigidity.prop_6_2_no_real_singularity_on_quartic
#print axioms LogarithmicRigidity.prop_6_2_q4_stratum_nondicritical
#print axioms LogarithmicRigidity.prop_6_2_q6_stratum_nondicritical
#print axioms LogarithmicRigidity.prop_6_2_all_affine_singularities_nondicritical
#print axioms LogarithmicRigidity.prop_6_3_and_theorem_1_4_part2
#print axioms LogarithmicRigidity.floquet_integral_pos_oval1
#print axioms LogarithmicRigidity.floquet_integral_pos_oval2
