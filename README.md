# Sharp support thresholds for bounded prime-power difference readings

**When can two sparse integer vectors agree on every reading?** Suppose there are $N$ entries, numbered from 1, with absolute values at most $B$. For each prime $p$ dividing an index $n$, observe

$$
(x_n-x_{n/p})\bmod p^{v_p(n)}.
$$

Here $p^{v_p(n)}$ is the largest power of $p$ dividing $n$. The observer receives all these residues. The support budget $t$ bounds how many entries of each candidate can be nonzero.

For integers $B\ge1$ and $N\ge L(B)=\operatorname{lcm}(1,\ldots,4B)$ let $q=\lfloor N/(2B)\rfloor$. Every vector is distinguishable from every other admissible vector through budget $q-1$. At budget $q$ there is an indistinguishable pair. The theorem covers every such $N$, including a final partial period.

| Bound $B$ | Length $N$ | Last guaranteed budget | First ambiguous budget |
|---|---:|---:|---:|
| 1 | 12 | 5 | 6 |
| 2 | 843 | 209 | 210 |
| 2 | 844 | 210 | 211 |

For $B=2$, the period bound is 840. The last two rows show what changes when a single entry is added beyond that length.

## A pair at the boundary

Take two vectors supported on the multiples of $2B$. Put $B$ in every selected entry of one and $-B$ in the other. Their difference is $2B$ on those multiples and zero elsewhere. An edge from $n$ to $n/p$ can cross this support boundary only when $n$ has exactly the same exponent of $p$ as $2B$. The observed modulus then divides $2B$. Thus the two vectors have identical readings.

## Why smaller supports suffice

A nonzero difference with zero readings has magnitude at most $2B$. Count one unit of cost for each nonzero entry, plus a second for every entry of magnitude greater than $B$. Those large entries need both input supports. The minimum cost is exactly $2q$.

[Residue.lean](Residue.lean) relates the finite readings to congruences, the mixed cost and a periodic divisor expansion. To bound that cost, the proof splits by the mean absolute value over a period. Below $9/8$, [Harmonic.lean](Harmonic.lean) uses character sums to constrain the support to a coset and bound the cost on a prefix. At or above $9/8$, [Discrepancy.lean](Discrepancy.lean) controls the discrepancy left by an incomplete period. [Solution.lean](Solution.lean) combines these estimates and the matching upper bound.

The bounded Dold observation problem asks how few terms of an infinite sequence one must read. This problem supplies all the finite difference readings and asks how much sparsity guarantees uniqueness.

## What Lean checks

- `ElasticMathematics.Exact035.exact_cost` determines the exact minimum mixed cost of a nonzero difference with zero readings.
- `ElasticMathematics.Exact035.exact_radius` evaluates the radius defined by the minimum mixed cost.
- `ElasticMathematics.Exact035.first_collision` proves that an indistinguishable pair exists if and only if the budget reaches the threshold.

The input is a finite integer vector, with an absolute bound B and a common upper bound t on the number of nonzero entries of each candidate. All edge readings are given. The length threshold is sufficient. No optimal stabilization length, decoding algorithm, runtime bound or claim about selecting observations is included.

[Read the independent statements](Challenge.lean) · [Inspect the proofs](Solution.lean) · [Review the comparison](comparator.json)

## Reproduce

The project pins Lean and Mathlib v4.37.1. From a fresh checkout with elan installed, run the following commands. The cache step is optional.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

Comparator uses Linux and bubblewrap. The deliberate `sorry` placeholders in the independent Challenge mark the statements to compare. The Solution and its proof dependencies have no holes. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Origin

This result appears in *Elastic Mathematics · Checkpoint 035 · Bounded ghosts and the exact error threshold* by Cassandra Gustafson (Elastic_Mathematics_035_Lean_006, README.md, Statement, 18 December 2026). The private source is cited for provenance. This repository contains the full definitions and proofs needed to read and check the claims.

Cassandra Gustafson directed the work in natural language. AI systems developed the mathematical arguments and generated the Lean statements, proofs, examples and exposition. The work has had no independent human peer review. Historical priority remains open. See [sources and methods](formalization.yaml).

[Apache License 2.0](LICENSE)
