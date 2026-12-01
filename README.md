# Stationary harmonic functions on lattices are constant

[![Build and verify](https://github.com/nitromannitol/stationary-harmonic-lean/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/stationary-harmonic-lean/actions/workflows/build.yml)
[![Comparator](https://github.com/nitromannitol/stationary-harmonic-lean/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/stationary-harmonic-lean/actions/workflows/comparator.yml)

This repository contains the paper [*Stationary harmonic functions on lattices are constant*](https://arxiv.org/abs/2611.39828) by Ahmed Bou-Rabee, and a complete formalization of it in the Lean 4 proof assistant. Lean checks every theorem, corollary and lemma of the paper.

## What the paper proves

A function on the lattice $\mathbb Z^d$ is *harmonic* if its value at every site is the average of its values at the $2d$ neighboring sites. A random harmonic function is *stationary* if its law does not change when the lattice is shifted. In their work on the divisible sandpile, Levine, Murugan, Peres and Ugurcan asked in 2016 whether every stationary random harmonic function is constant. Earlier work answered this on $\mathbb Z^2$, but the question was open in higher dimensions.

- **Theorem 1.1.** Every stationary random harmonic function on $\mathbb Z^d$ is almost surely constant, in every dimension. No moment assumption is needed.
- **Theorem 1.2.** Suppose a harmonic function changes sign across a positive fraction of the edges of a box, with absolute value at least $1$ at both ends of these edges. Then it is exponentially large on a positive fraction of a larger box.
- **Theorem 1.3 and Corollary 1.4.** Both results hold on periodic networks, for example the triangular and hexagonal lattices.
- **Theorems 1.5 and 1.6.** For harmonic functions with respect to random conductances bounded between $\lambda^{-1}$ and $\lambda$, the answer depends on the dimension. On $\mathbb Z^2$ every stationary solution is constant, but not if either bound is dropped. In dimensions three and higher there are nonconstant stationary solutions.

## The idea of the proof

A polynomial of low degree cannot change sign across many edges of a line. Large-scale analyticity, introduced by Armstrong, Kuusi and Smart, says that a harmonic function that is not too large is close to such a polynomial. So a harmonic function that changes sign often must be large somewhere. The new step is to show that it is large on a positive fraction of the box. If it were large at only a few sites, a polynomial of small degree would vanish at all of them, and the product of the two would be close to a polynomial and change sign too often. The paper gives the details in Sections 2 to 4. Section 5 treats random conductances, using planarity in two dimensions and explicit constructions for the counterexamples.

## What is formalized

Lean checks every theorem, corollary and lemma of the paper, along the paper's proofs. The results that the paper cites, such as the Remez inequality of Buhovsky, Logunov, Malinnikova and Sodin and the boundary estimate of Chelkak, are also proved in Lean, in the cases the paper uses. The library uses only Mathlib, the standard mathematical library of Lean.

The main results are these Lean theorems, in the namespace `StationaryHarmonic`:

| Paper | Lean theorem |
|---|---|
| Theorem 1.1 | `Lattice.theorem_1_1` |
| Theorem 1.2 | `Lattice.theorem_1_2` |
| Theorem 1.3 | `Lattice.theorem_1_3` |
| Corollary 1.4 | `Lattice.corollary_1_4` |
| Theorem 1.5(a) | `Elliptic.theorem_1_5_a` |
| Theorem 1.5(b) | `Elliptic.theorem_1_5_b_le_one` and `Elliptic.theorem_1_5_b_one_le` |
| Theorem 1.6 | `Elliptic.theorem_1_6` |

[CORRESPONDENCE.md](CORRESPONDENCE.md) gives the Lean theorem for every lemma, proof step and displayed equation of the paper. It also lists the few places where the Lean proof argues differently from the paper, mostly because Mathlib lacks a tool. For example, Mathlib has no random walks on graphs.

Lean also proves four further results, which the paper lists in its Section 1.6, and two more; [the last section](#the-further-results-in-detail) states them in detail:

- Theorem 1.5(a) holds on every planar graph that is invariant under a lattice of translations isomorphic to $\mathbb Z^2$, with finitely many orbits of vertices. The graph may have loops and multiple edges.
- Conversely, Theorem 1.5(a) fails on every nonplanar Cayley graph of $\mathbb Z^2$ with a finite generating set.
- The stationary solutions of a difference equation with constant coefficients on $\mathbb Z^d$ are all constant if and only if the symbol of the equation has no zero on the unit torus other than $(1,\dots,1)$. Theorems 1.1 and 1.2 also hold for powers of the Laplacian.
- Theorem 1.5(a) holds in every dimension when the conductances are random and independent of the function, or deterministic but not necessarily periodic. In these cases the conductances need only be positive.

## Checking the proofs

- **No `sorry`.** The library contains no `sorry`, `admit` or `axiom`, and the CI build fails on any warning. The comparator challenge has one intentional `sorry` in place of each proof, and the matching solution gives the proof.
- **Standard axioms only.** [`StationaryHarmonic/Meta/AxiomsAudit.lean`](StationaryHarmonic/Meta/AxiomsAudit.lean) prints the axioms of every statement listed in [CORRESPONDENCE.md](CORRESPONDENCE.md), and [`scripts/check_axioms.py`](scripts/check_axioms.py) fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound`, and on a missing report.
- **Independent check of the statements.** [`Challenge.lean`](StationaryHarmonicAudit/Paper/Challenge.lean), about 560 lines, imports only Mathlib and restates the main results and the four further results with every definition they use. [`Solution.lean`](StationaryHarmonicAudit/Paper/Solution.lean) proves them from the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two sets of statements agree, that only the standard axioms are used, and replays the proofs through the Lean kernel and the independent kernels NanoDa and con-ron.
- **Continuous integration.** The **CI** workflow builds the library, fails on any warning and checks the axiom reports. The **Comparator audit** workflow runs the comparator. Both run on every push to `main` that changes the Lean code.

## Building

Install [elan](https://github.com/leanprover/elan), then run, from the repository root:

```sh
lake exe cache get   # download the compiled Mathlib
lake build           # build the library
```

The build takes about ten minutes and should print no warnings. The Lean version is fixed in [lean-toolchain](lean-toolchain) and the Mathlib version in [lake-manifest.json](lake-manifest.json); do not run `lake update`. [CONTRIBUTING.md](CONTRIBUTING.md) explains how to run the axiom check and the comparator.

## What is where

| Path | Contents |
|---|---|
| [paper](paper) | The paper: PDF, LaTeX source and bibliography |
| [StationaryHarmonic](StationaryHarmonic) | The Lean library. The folder `Lattice` follows Sections 1 to 4 and the appendix of the paper, `Elliptic` follows Section 5, and the other folders hold the results that the paper cites |
| [StationaryHarmonicAudit/Paper](StationaryHarmonicAudit/Paper) | The restatement of the main results with Mathlib alone |
| [CORRESPONDENCE.md](CORRESPONDENCE.md) | The paper, statement by statement, with its Lean theorems |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI (GPT), under the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel. The models, tooling and review status are disclosed in [`formalization.yaml`](formalization.yaml), following the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml) standard.

## Authors and citation

The paper and the Lean development are by **Ahmed Bou-Rabee**. To cite the formalization, use [`CITATION.cff`](CITATION.cff). It is built on [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

## License

The Lean development is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE). The paper in [`paper/`](paper/) is licensed under the Creative Commons Attribution 4.0 International license; see [`paper/LICENSE`](paper/LICENSE).

## The further results in detail

Names are relative to the namespace `StationaryHarmonic`. The first five results are also restated with Mathlib alone in [`Challenge.lean`](StationaryHarmonicAudit/Paper/Challenge.lean) and checked by the comparator.

**1. Planar periodic graphs.** Let $G$ be a connected, locally finite graph, possibly with loops and multiple edges, drawn in the plane: the vertices are distinct points, every edge that is not a loop is a simple arc through no other vertex, and two such arcs meet only at common endpoints. Suppose that the translations by a lattice $\mathbb Z a+\mathbb Z b$, with $a$ and $b$ linearly independent, map the drawing to itself, and that there are finitely many orbits of vertices. Let $\lambda\ge1$, and let $h$ be a random function on the vertices whose law is invariant under these translations and which is almost surely harmonic for random conductances that depend measurably on the randomness, with $\lambda^{-1}\le\mathbf a(v,w)\le\lambda$ for the total conductance $\mathbf a(v,w)$ of the edges between any two joined vertices. Then $h$ is almost surely constant. The conductances need not be stationary, and the bound may be put on each edge instead.
Lean: `Lattice.theorem_1_5_planar_multigraph_total`, `Lattice.theorem_1_5_planar_multigraph` (a bound on each edge), and `Lattice.theorem_1_5_planar_embedded` (simple graphs).

**2. Nonplanar Cayley graphs.** Let $S$ be a finite generating set of $\mathbb Z^2$ whose Cayley graph is not planar. Then there are $\lambda\gt1$, random conductances with values in $[\lambda^{-1},\lambda]$ on the edges of the Cayley graph, and a random function $h$, with a joint law invariant under translations, such that $h$ is almost surely harmonic and almost surely not constant. So Theorem 1.5(a) fails on every such graph.
Lean: `Lattice.theorem_1_5_fails_nonplanar`.

**3. The symbol criterion.** Let $Sf(x)=\sum_y s_yf(x+y)$ be a difference operator on $\mathbb Z^d$ with finitely many nonzero real coefficients. Every random function $h$ on $\mathbb Z^d$ whose law is invariant under translations and which almost surely satisfies $Sh=0$ is almost surely constant if and only if the symbol $\sum_y s_ye^{iy\cdot\theta}$ vanishes only for $\theta\in2\pi\mathbb Z^d$.
Lean: `Homogenization.symbol_criterion`.

**4. Powers of the Laplacian.** For every $s\ge1$, a random function on $\mathbb Z^d$ whose law is invariant under translations and which almost surely satisfies $\Delta^sh=0$ is almost surely constant. Theorem 1.2 also holds for the solutions of $\Delta^su=0$, with $\rho$, $b$ and $\kappa$ independent of $s$.
Lean: `Homogenization.theorem_1_1_laplacian_powers`, `Homogenization.theorem_1_2_laplacian_powers`.

**5. Deterministic or independent conductances.** Let $d\ge1$, and let the conductances on the edges of $\mathbb Z^d$ be positive and either deterministic, but not necessarily periodic, or random and independent of $h$. Then every random function $h$ on $\mathbb Z^d$ whose law is invariant under translations and which is almost surely harmonic for these conductances is almost surely constant. No upper or lower bound on the conductances is needed.
Lean: `Homogenization.theorem_1_5_deterministic`, `Homogenization.theorem_1_5_independent`.

**6. Other operators.** Let $S$ be as in 3, with symmetric coefficients, $s_y=s_{-y}$, and suppose that for some $c\gt0$ its symbol satisfies $\sum_ys_y\cos(y\cdot\theta)\ge c\,|1-e^{i\theta_j}|^2$ for every $\theta\in[-\pi,\pi]^d$ and every $j$. Then the growth estimate of Theorem 1.2 holds for the solutions of $S^su=0$, for every $s\ge1$ and with $\rho$, $b$ and $\kappa$ independent of $s$, when the sign changes are counted along the edges of one coordinate direction.
Lean: `Homogenization.theorem_1_2_operator`.

**7. Markov chains.** Corollary 1.4 holds for every irreducible Markov chain on $\mathbb Z^d\times\lbrace1,\dots,\ell\rbrace$ whose transition probabilities have finite range and do not change under translations of $\mathbb Z^d$, reversible or not: a random function whose law is invariant under translations and which is almost surely harmonic for the chain is almost surely constant.
Lean: `Homogenization.corollary_1_4_markov`.

The library also contains three other complete proofs of Theorem 1.5(a), whose lemmas the results above reuse: through the corrector of stochastic homogenization (`Homogenization.theorem_1_5_a_corrector`), through polygons and an affine relation between harmonic coordinates (`Lattice.theorem_1_5_a_polygons`), and through connected level sets and the rectangles of Brooks, Smith, Stone and Tutte (`Planarity.theorem_1_5_a_rectangles`).
