# Erdős 343 · Subcompleteness at every positive linear density

Peilin Liu · 26 December 2026

[Paper (PDF)](https://github.com/peilinliu66-dev/number-theory-notes/blob/d05220fb207ce52c68b4c1e196f8db9699ceee5d/JSP-000285.pdf) · [LaTeX](paper/positive-density.tex) · [Lean statements](Erdos343.lean) · [Unfolded checks](Check.lean)

Let $A$ be a sequence of positive integers. Suppose that some real $c>0$ satisfies

$$
\#\{i:A(i)\le N\}\ge cN
$$

for every sufficiently large integer $N$. There are fixed integers $b\ge0$ and $d>0$ such that every $b+kd$ for $k\ge0$ is the sum of a finite set of distinct occurrences. The coefficient can depend on the sequence. We allow repeated values, infinite multiplicities and an arbitrary initial segment.

## Scope

* [Erdos343.erdos_343](Erdos343.lean#L45) gives the [Formal Conjectures main statement](https://github.com/google-deepmind/formal-conjectures/blob/acc092e7005ff06b1955a75e265a202147dbda03/FormalConjectures/ErdosProblems/343.lean#L37-L65) with membership in the set of subsequence sums expanded into a finite set of indices.
* [Erdos343.erdos_343_eventually](Erdos343.lean#L25) proves Theorem 1 of the paper. The counting bound may start at any finite threshold.
* [Erdos343.folkman_linear](Erdos343.lean#L53) gives the linear-growth formulation in [Folkman, §4, p. 655](https://doi.org/10.4153/CJM-1966-065-2) and [Erdős and Graham, p. 54](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=50). With zero-based indices the hypothesis is $A(i)\le M(i+1)$ eventually, for any real $M>0$.
* [Erdos343.indexed_density](Corollaries.lean#L50) works for an arbitrary type of occurrence labels and gives a strictly positive initial sum.

## Proof

| Paper | Lean argument |
| --- | --- |
| Lemma 2 | [Pair unequal terms](Pair.lean), [order the differences](OrderCut.lean), [extend a segment](Boost.lean) and [induct on the value bound](Seed.lean#L44). Among $32N$ terms in $[1,N]$ there is a segment of length $N$ in the subset sums. Its step is bounded by the largest term. |
| Lemma 3 | [A second application of differencing](Seed.lean) gives a length of at least $N/(512K^2)$ from $N/K$ terms. |
| Lemma 4 | [EGZ](EGZ.lean) and [Split](Split.lean) eliminate bounded differences between distinct sums in a putative counterexample while retaining a uniform density bound. |
| Lemma 5 | [Block](Block.lean) finds a sum near a multiple of the step. [Extension](Extension.lean) turns this into equality by separation. |
| Theorem 1 | [DenseScale](DenseScale.lean) minimizes the counting surplus and extends a fixed progression. [Main](Main.lean) combines the lemmas. [Erdos343](Erdos343.lean) handles real coefficients. |

## Reproduction

Lean 4.34.1 on Linux or WSL. The only direct package dependency is [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612), pinned by the [manifest](lake-manifest.json). From the repository root with Git and elan installed, run

```bash
export LEAN_NUM_THREADS=5
lake exe cache get $(cat mathlib-imports.txt)
lake build
lake env lean Check.lean
```

The check file expands the three formulations into finite sums over distinct indices. It also reports the axioms for these theorems and all three results in [Corollaries.lean](Corollaries.lean). Each uses only `propext`, `Classical.choice` and `Quot.sound`.

## Prior work and credits

[Szemerédi and Vu, Theorem 6.3](https://arxiv.org/pdf/math/0507539v2#page=28) give a sufficient absolute threshold. [lluiseriksson](https://github.com/lluiseriksson/Folkman343/blob/5e6bdab11b0a4f1985cb92ed120b8ffbfbade4d4/Folkman.lean) proves the threshold 512. An earlier draft of this project imported that proof's finite block lemma and large-threshold theorem. This version replaces both inputs with the induction on differences and the minimizing choice of scale in the paper.

[Corollaries.lean](Corollaries.lean) derives the two earlier conclusions for arbitrary label types. The finite result follows by taking $N=8n$ in Lemma 2. The threshold 512 follows by specializing Theorem 1. The main proof does not import these corollaries.

The mathematical proof and formalization were developed by [Peilin Liu](https://github.com/peilinliu66-dev) with OpenAI Codex. Mathlib supplies the Erdős–Ginzburg–Ziv theorem and standard results.
