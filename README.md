# A Complete Banach-Space Characterization of the Graphon Representation Property (arXiv:2607.26687)

Unconditional, universe-polymorphic Lean 4 resolution of the general Banach-space characterization
problem and Remark 4.6 of Motoki Otsuka (*"Banach-valued graph limits: Graphon representability and
Banach-space structure"*, [arXiv:2607.26687](https://arxiv.org/abs/2607.26687), July 29, 2026),
together with a standalone AMS LaTeX paper.

## Main Results

For a real Banach space `X : Type u`, a sequence of nonempty finite symmetric `X`-decorated target
graphs (`Arxiv260726687.Target X`) has the unbounded graphon representation property
(`Arxiv260726687.Represents X`, Otsuka Definition 2.2) if uniform boundedness of all finite `p`-th
moments (`moment p`, `1 ≤ p`) and convergence of all homomorphism densities (`density`) against
finite simple undirected `X^*`-decorated test graphs (`Test X`) imply existence of an almost
everywhere symmetric Bochner-measurable graphon `W : unitInterval × unitInterval → X` in every
`L^p` (`1 ≤ p < ∞`, `IsGraphon W`) reproducing all limiting densities (`graphonDensity`).

1. **`Arxiv260726687.represents_iff`**: For every real Banach space `X : Type u`,
   `Represents X ↔ WeaklySeqComplete X ∧ HasRNP X`.
2. **`Arxiv260726687.arxiv_2607_26687`**: Negative resolution of Otsuka's Remark 4.6 existence
   question in every universe `u` — no real Banach space satisfies
   `WeaklySeqComplete X ∧ HasRNP X ∧ ¬ Represents X`.
3. **`Arxiv260726687.represents_of_wsc_of_hasRNP`**: General sufficiency theorem, proved via
   separable-subspace reduction, simultaneous finite Frieze–Kannan cut-norm refinement and `L^2`
   step-martingale extraction of envelope-dominated scalar limit kernels, a self-contained real
   Hilbert–Schmidt odd-path (`2k + 1 ≥ 3`) spectral approximation theorem, odd-cycle and two-path
   theta-graph orthogonal projection, sublevel-set Radon–Nikodým patching, and a single-edge
   weak-sequential-completeness induction.
4. **`Arxiv260726687.wsc_of_represents`** and **`Arxiv260726687.hasRNP_of_represents`**:
   Self-contained proofs of both necessity directions (following Otsuka, Section 3) via
   single-vertex graphs and dyadic half-sum graphs with an explicit `F_{σδ}` norm-ball covering in
   `[-M, M]^ℕ`.

All exported theorems depend strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero `decide` tactic
or `native_decide`, zero `maxHeartbeats` overrides) over twelve Mathlib imports.

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (110 lines).
- `Solution.lean` — re-exports `Arxiv260726687` for mechanical verification by `lake comparator`.
- `Arxiv260726687.lean` — complete self-contained Lean 4 formalization (8,294 lines).
- `paper/arxiv_2607_26687.tex`, `paper/arxiv_2607_26687.pdf` — standalone 24-page AMS LaTeX paper
  and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (5 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
