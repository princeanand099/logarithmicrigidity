# Logarithmic Rigidity and Algebraic Limit Cycles of Non-Dicritical Foliations

Prince Anand · November 2026

Let $\mathcal{F}$ be a saturated holomorphic singular foliation of degree $m \ge 1$ on $\mathbb{CP}^2$. If $S = \{F = 0\} \subset \mathbb{CP}^2$ is a reduced non-dicritical $\mathcal{F}$-invariant algebraic curve of degree $m + 2$ with irreducible factorization $F = F_1 \cdots F_k$, then $\mathcal{F}$ is logarithmic ($\omega / F = \sum_{i=1}^k \lambda_i \, dF_i / F_i$ with $\lambda_i \in \mathbb{C}^*$ and $\sum \lambda_i \deg F_i = 0$) and necessarily $k \ge 3$. For real planar polynomial vector fields of affine degree $m \ge 1$ whose projective foliation has only non-dicritical invariant algebraic curves, this logarithmic rigidity rules out purely real algebraic limit cycles on degree-$(m+2)$ invariant curves and yields the sharp bound $H_{\mathrm{nodal}}(m)$ in the standard case ($r \equiv 0$) for every $m \ge 1$. At degree $m + 1$, no smooth irreducible non-dicritical invariant curve exists (nor any irreducible conic for $m = 1$), whereas real singular irreducible non-dicritical curves exist for every $m \ge 2$. When $r \not\equiv 0$ in the projective form (1.3), the number of algebraic limit cycles is bounded by $\mathrm{rNonZeroBound}(m)$, and for $m = 3$ an explicit integer-coefficient system induces a saturated foliation with no dicritical singularities in $\mathbb{CP}^2$ and two hyperbolic repelling algebraic limit cycles on an irreducible 2-nodal quartic, exceeding $H_{\mathrm{nodal}}(3) = 1$.

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Lemma 2.1, Theorems 1.1–1.4, and their supporting results across Sections 2–6.

| Manuscript Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| **Main Theorem 1** (Theorems 1.1 & 1.3 — Locked in `Challenge.lean`) | `LogarithmicRigidity.logarithmic_rigidity_and_invariant_curves` | `LogarithmicRigidity/HeadlineTheorems.lean` |
| **Main Theorem 2** (Theorems 1.2 & 1.4 — Locked in `Challenge.lean`) | `LogarithmicRigidity.algebraic_limit_cycles_nondicritical_foliations` | `LogarithmicRigidity/HeadlineTheorems.lean` |
| Lemma 2.1 (Non-dicritical germ criterion) | `LogarithmicRigidity.lemma_2_1_nondicritical_germ` | `LogarithmicRigidity/FormalSeparatrix.lean` |
| Theorem 1.1 (Logarithmic rigidity and $k \ge 3$) | `LogarithmicRigidity.theorem_1_1_logarithmic_rigidity` | `LogarithmicRigidity/HeadlineTheorems.lean`, `LogarithmicRigidity/Section3CarnicerFull.lean` |
| Theorem 1.2 (Standard bound $\le H_{\mathrm{nodal}}(m)$ and sharpness) | `LogarithmicRigidity.theorem_1_2_standard_bound_and_sharpness` | `LogarithmicRigidity/HeadlineTheorems.lean`, `LogarithmicRigidity/Section4HarnackCurve.lean` |
| Theorem 1.3 (Degree $m+1$ nonexistence and real existence) | `LogarithmicRigidity.theorem_1_3_degree_m_plus_one` | `LogarithmicRigidity/HeadlineTheorems.lean`, `LogarithmicRigidity/Section5Part1Full.lean`, `LogarithmicRigidity/Section5OriginNonDicritical.lean` |
| Theorem 1.4 ($r \not\equiv 0$ bounds and $m = 3$ quartic counterexample) | `LogarithmicRigidity.theorem_1_4_r_nonzero_bounds_and_counterexample` | `LogarithmicRigidity/HeadlineTheorems.lean`, `LogarithmicRigidity/Section6Part1Full.lean`, `LogarithmicRigidity/Section6LimitCyclesFull.lean` |
| Section 3 (Carnicer degree bound) | `LogarithmicRigidity.carnicer_degree_bound` | `LogarithmicRigidity/Section3CarnicerDegreeBound.lean` |
| Section 4 (Local real first-integral obstruction) | `LogarithmicRigidity.prop_4_1_local_first_integral_const`, `LogarithmicRigidity.prop_4_1_no_purely_real_logarithmic_limit_cycle` | `LogarithmicRigidity/RealLogarithmicCalculus.lean`, `LogarithmicRigidity/Section4Prop41Full.lean` |
| Section 5 (Euler–Koszul syzygies and degree-$(m+1)$ family) | `LogarithmicRigidity.prop_5_1_syzygy_correspondence`, `LogarithmicRigidity.lemma_5_2_curve_Cm_geometry`, `LogarithmicRigidity.lemma_5_3_foliation_Fm_cofactor_origin`, `LogarithmicRigidity.prop_5_4_and_theorem_1_3_part2` | `LogarithmicRigidity/JacobianSyzygies.lean`, `LogarithmicRigidity/SyzygyKoszul.lean`, `LogarithmicRigidity/Section5Completeness.lean` |
| Section 6 (Quartic geometry, non-dicriticality, and Floquet integrals) | `LogarithmicRigidity.lemma_6_1_quartic_geometry`, `LogarithmicRigidity.prop_6_2_counterexample_nondicritical`, `LogarithmicRigidity.prop_6_3_and_theorem_1_4_part2`, `LogarithmicRigidity.floquet_integral_pos_oval1`, `LogarithmicRigidity.floquet_integral_pos_oval2` | `LogarithmicRigidity/CaseRNonZero.lean`, `LogarithmicRigidity/CounterexampleCert.lean`, `LogarithmicRigidity/Section6ElimCert.lean` |

## Setup

Install `elan` if `lake` is not already available, then clone and build:

```bash
git clone https://github.com/princeanand099/logarithmicrigidity.git
cd logarithmicrigidity
lake exe cache get
lake build LogarithmicRigidity Solution
```

## Verification

```bash
lake env lean LogarithmicRigidity/AuditAxioms.lean
lake comparator
```

`LogarithmicRigidity/AuditAxioms.lean` checks axiom dependencies across 45 declarations (`propext`, `Classical.choice`, `Quot.sound`); `lake comparator` checks the 2 merged main challenge theorems (`logarithmic_rigidity_and_invariant_curves` and `algebraic_limit_cycles_nondicritical_foliations`) in `comparator/Challenge.lean` against `comparator/Solution.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (73 library modules).
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): References and citation metadata.

## Citation

```bibtex
@misc{Anand2026LogarithmicRigidity,
  author       = {Prince Anand},
  title        = {{Logarithmic Rigidity and Algebraic Limit Cycles of Non-Dicritical Foliations}},
  howpublished = {\url{https://github.com/princeanand099/logarithmicrigidity}},
  month        = {November},
  year         = {2026}
}
```
