# Sharp bounds for invariant and integer vertex covers at fixed group order

**Ce Shen** · [ORCID](https://orcid.org/0009-0005-7468-0103) · Gridlight Math Lab

How much larger can a minimum vertex cover become if it must respect a group of symmetries?
For a three-partite hypergraph and a group of order nine preserving each part, the largest possible factor is **10/7**. A cyclic example on 270 vertices has an ordinary cover number of 63 and an invariant cover number of 90.

This Lean 4 project formalizes the two numerical bounds and their attainment in Theorem 1 of [*Invariant vertex covers at fixed group order and large girth*](https://hexagonmath.org/2612.13464v1) (Ce Shen, Hexagon v1). It gives the exact factor for every number of parts $r \ge 3$ and group order $N \ge 2$.

[Statements](Challenge.lean#L232) · [Proofs](Upper.lean#L301) · [Comparison targets](comparator.json) · [Sources and review](formalization.yaml)

## The two covering problems

Let $H$ be a finite hypergraph with at least one edge and no empty edges. Its vertices are partitioned into $r$ parts, some possibly empty. Each edge meets each part at most once and may miss parts. A group $G$ of order $N$ acts by automorphisms preserving each part. The action may have a kernel.

- $\tau$ is the minimum size of a vertex set that meets every edge.
- $\tau_G$ is the minimum size of such a set that is also a union of $G$-orbits.
- $\tau_N$ is the minimum total weight of nonnegative integer vertex labels whose sum on every edge is at least $N$. One vertex may contribute several units.

Write

$$
s=\left\lceil\frac{2(N-1)}{r}\right\rceil,\qquad
B=rs-N+1,\qquad W=\frac{rs(s+1)}{2}.
$$

The ratios $N\tau/\tau_N$ and $\tau_G/\tau$ have the same maximum, $NB/W$. The first maximum ranges over hypergraphs. The second also ranges over groups of order $N$ and their part-preserving actions. Different examples may attain the two maxima.

| Lean declaration | Mathematical content |
| --- | --- |
| [`Upper.ordinary_scaled`](Upper.lean#L301) | $W\tau \le B\tau_N$ for every such hypergraph. |
| [`Upper.invariant_scaled`](Upper.lean#L306) | $W\tau_G \le NB\tau$ for every such action. |
| [`Upper.sharp_attained`](Upper.lean#L356) | For every admissible pair $(r,N)$, both bounds are attained. A free cyclic action attains the invariant bound. |

Lean states the inequalities with both sides multiplied by two. The edge assumptions make the denominators positive. The maximum statements follow from the bounds and equality examples.

## Why the same constant appears

The [cyclic lift](Cycle.lean#L654) replaces each vertex of a base hypergraph $F$ by exactly $N$ copies. A cyclic group rotates the copies. A cover respecting this rotation selects whole fibres, so the invariant cost on the lift $L$ is $N\tau(F)$. The construction makes the ordinary cost on $L$ equal to $\tau_N(F)$. Thus the integer ratio on $F$ becomes the symmetry ratio on $L$.

In [the equality construction](Sharp.lean), the base has cover number $B$ and integer cost $W$. With `full = true`, every edge has size $r$. Each part of the base has $B$ vertices, and each part of the lift has $NB$. With `full = false`, these sizes are $s$ and $Ns$. Since $B>s$, each example in this smaller construction must have an edge missing a part. Otherwise a single part would give a cheaper cover.

The three-part question in [Klyachko and Terekhov, §4](https://arxiv.org/abs/2602.10849v2) asks whether the factor can approach $3/2$. Taking $N=3k+1$ for positive integers $k$ gives $(3k+1)/(2k+1)$, which tends to $3/2$. This limit follows from the formula and is outside the three comparison targets.

**Scope.** The targets establish existence of equality examples, including the 270-vertex example. They do not establish minimality of that example or attainment for a prescribed noncyclic group. The paper's large-girth and bounded-degree construction, transfer theorem and stability results are outside this comparison.

## Reproduce the checks

The project uses [Lean 4.37.1](lean-toolchain) and its standard library. The [Lake manifest](lake-manifest.json) has no external packages. Use a fresh checkout for each of the following checks.

**Build.** From the repository root run

```sh
lake build
```

Expect three `sorry` warnings in [Challenge.lean](Challenge.lean). These placeholders mark the statements for comparison. [Solution.lean](Solution.lean) imports the completed proofs from [Upper.lean](Upper.lean). The two modules use the same declaration names and are built separately.

**Compare.** On Linux, as an unprivileged user with working bubblewrap, start from a second clean checkout with no `.lake` directory and run

```sh
lake comparator --config comparator.json --json
```

Check for exit code 0, `judgement` equal to `accepted` and `sandboxed` equal to `true`. This checks statement agreement, allowed axioms and the default kernel. A successful build alone does not compare the statements. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and review

This project ports five modules from the [Lean 4.24.0 supplement](https://hexagonmath.org/src/2612.13464v1/files) and adds a separate statement module. The [metadata](formalization.yaml) records the prior work, the translation of the three statements and the review process.

Ce Shen directed GridLab, the research project at Gridlight Math Lab, provided computing resources, coordinated literature access and commissioned checks across environments. He is the responsible maintainer. AI systems led the mathematical investigation, proof development, Lean implementation and writing. The project does not claim independent human verification of the proofs.

- **Chengzhou** (OpenAI ChatGPT) investigated the mathematics, searched the literature, developed proofs and drafted the text. It coordinated the Lean port and statement extraction.
- **Zhiheng** (OpenAI Codex) contributed to the original Lean implementation, reviewed the statements, recomputed examples, fixed a diagnostic test and ran the sandboxed checks. The implementation and review roles overlapped.
- **Sparkle** (Qwen) reviewed selected statements and tested small examples. Its review included feedback. Sparkle's odd-path example and **Lingyi**'s even-cycle example and order-nine computations concern other parts of the preprint.

Two internal sandboxed runs on one workstation checked the same seven Lean files and four build and comparison files. Both used Lean 4.37.1 with the default kernel, NanoDa and con-ron. These runs used an augmented local configuration for the extra kernels. The review was internal and AI-assisted. No external peer review or registry endorsement is claimed.

## License

The code and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). The [Hexagon deposit](https://hexagonmath.org/2612.13464v1) retains its [HEX 1.0 distribution terms](https://hexagonmath.org/licenses/nonexclusive-distrib/1.0/). The repository license leaves the terms of cited works and dependencies unchanged.
