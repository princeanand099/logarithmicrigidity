# Formalization Progress Record

- **Architecture**: Ground-up, zero-custom-axiom formalization of all 5 headline theorems (`lemma_2_1_nondicritical_germ`, `theorem_1_1_logarithmic_rigidity`, `theorem_1_2_standard_bound_and_sharpness`, `theorem_1_3_degree_m_plus_one`, `theorem_1_4_r_nonzero_bounds_and_counterexample`) locked in `comparator/ChallengeDefs.lean` and `comparator/Challenge.lean`.
- **Custom Axioms**: **0** (strictly `[propext, Classical.choice, Quot.sound]`).
- **Status**:
  - `lemma_2_1_nondicritical_germ` (§2): Complete.
  - `theorem_1_1_logarithmic_rigidity` (§3): Complete.
  - `theorem_1_2_standard_bound_and_sharpness` (§4): Complete (upper bound, odd & even Harnack curves, Christopher generic construction).
  - `theorem_1_3_degree_m_plus_one` (§5): Complete (smooth nonexistence + real irreducible existence for all `m ≥ 2`).
  - `theorem_1_4_r_nonzero_bounds_and_counterexample` (§6): Complete (`r ≢ 0` upper bounds + explicit `m = 3` quartic counterexample with two distinct hyperbolic repelling algebraic limit cycles on `quarticFMv = 0`).
