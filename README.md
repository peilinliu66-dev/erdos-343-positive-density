# Erdős 343 · Subcompleteness at every positive linear density

[Proof (PDF)](paper/positive-density.pdf) · [LaTeX](paper/positive-density.tex) · [Lean statements](Erdos343.lean) · [Unfolded checks](Check.lean)

Let $A$ be a sequence of positive integers. Count occurrences by index, so repeated values are allowed. Assume that for some real $c>0$ and every sufficiently large integer $N$,

$$
\#\{i:A(i)\le N\}\ \ge\ cN .
$$

There are fixed integers $b\ge 0$ and $d>0$ such that every $b+kd$ for $k\ge0$ is the sum of a finite set of distinct occurrences. The coefficient $c$ may depend on $A$. No monotonicity or bound on multiplicities is assumed.

## Scope and attribution

[Folkman, p. 655](https://doi.org/10.4153/CJM-1966-065-2) asked about a linear upper bound on the indexed terms with a constant depending on the sequence. See also [Erdős and Graham, p. 54](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf). The [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/acc092e7005ff06b1955a75e265a202147dbda03/FormalConjectures/ErdosProblems/343.lean#L46-L77) states the sequence-dependent question and the uniform threshold variant separately.

[Szemerédi and Vu, Theorem 6.3](https://arxiv.org/pdf/math/0507539v2#page=28) prove that one absolute threshold suffices. [lluiseriksson's Lean proof](https://github.com/lluiseriksson/Folkman343/blob/5e6bdab11b0a4f1985cb92ed120b8ffbfbade4d4/Folkman.lean) gives the explicit threshold 512. This project imports that pinned proof as a dependency. Its finite block theorem and uniform threshold are the two inputs from that project.

The extension here allows an arbitrarily small positive coefficient. Pairing unequal values in short intervals gives a long finite progression unless one value already has high multiplicity. If no infinite progression exists, we can keep positive density while eliminating a prescribed finite list of differences between subset sums. This forces a block whose sum is close to a multiple of the step to give an exact multiple. We can then extend one segment indefinitely without changing its start or step.

The extension and formalization were developed by peilinliu66-dev with OpenAI Codex.

## Lean 4

The toolchain is Lean 4.34.1. Lake pins Folkman343 and Mathlib in [the manifest](lake-manifest.json). From the project root with elan and Git installed, run

```sh
lake exe cache get Mathlib.Combinatorics.Additive.ETransform Mathlib.Combinatorics.Additive.ErdosGinzburgZiv Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Abel Mathlib.Algebra.Order.Archimedean.Real.Basic
lake build
lake env lean Check.lean
```

* `Erdos343.erdos_343` gives the all-positive-$N$ statement with a sequence-dependent coefficient.
* `Erdos343.erdos_343_eventually` permits the inequality to start at any finite threshold.
* `Erdos343.folkman_linear` gives the historical formulation directly. With indices starting at zero, any real $M>0$ and an eventual bound $A(i)\le M(i+1)$ suffice. The sequence need not be sorted.

The check file tests all three formulations with explicit sums over finite sets of indices. Each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Step | Source |
| --- | --- |
| A finite progression at arbitrary density | [Pair](Pair.lean), [Seed](Seed.lean) |
| Fixed-step extension and elimination of small differences | [EGZ](EGZ.lean), [Split](Split.lean) |
| Near multiples and their exactness | [Block](Block.lean), [Extension](Extension.lean) |
| Infinite progression and real coefficients | [Main](Main.lean), [Erdos343](Erdos343.lean) |
