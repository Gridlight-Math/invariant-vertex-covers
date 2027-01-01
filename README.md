# Sharp bounds for invariant and integer vertex covers at fixed group order

**Ce Shen** · [ORCID 0009-0005-7468-0103](https://orcid.org/0009-0005-7468-0103) · GridLab

Private review draft. The proposed sole human author and responsible maintainer is Ce Shen. No licence has been selected for this draft.

## Result

How much does symmetry increase the minimum size of a vertex cover? We formalize the fixed-order bounds and equality examples from Theorem 1 of the cited preprint. In a finite r-partite hypergraph with at least one edge and no empty edges, write τ for the minimum cover size, τ_G for the minimum size of a cover invariant under a group G of order N preserving each part, and τ_N for the minimum total weight of a nonnegative integer labeling with weight at least N on each edge. For r ≥ 3 and N ≥ 2 put s = ⌈2(N−1)/r⌉, B = rs−N+1 and D = rs(s+1). We prove D τ_G ≤ 2NB τ and D τ ≤ 2B τ_N. Both bounds can be attained, even on r-uniform examples. The invariant bound can be attained by a free cyclic action. The two existence claims allow different examples. The formalization does not impose a girth or degree condition.

The [source preprint](https://hexagonmath.org/2612.13464v1) uses the same three minima. A cover meets every edge. An invariant cover contains entire vertex orbits. Each edge uses at most one vertex from each part and may miss parts. The action need not be faithful.

| Compared Lean declaration | Claim |
|---|---|
| `Upper.ordinary_scaled` | D τ ≤ 2B τ_N. A vertex may contribute more than one unit. |
| `Upper.invariant_scaled` | D τ_G ≤ 2NB τ. N is the order of the group. The action may have a kernel. |
| `Upper.sharp_attained` | Each bound has equality witnesses for all admissible r and N. The full mode requires r-uniform edges. The compact mode has fewer vertices per part. Its specified minima force at least one edge in each example to miss a part. |

To see the compact-mode restriction, observe that B > s since (r−1)s ≥ 2(r−1)(N−1)/r > N−1. If all edges met every part, one part alone would give a cover of size s in the base example and an invariant cover of size Ns in the cyclic example. These costs fall below B and NB, respectively. This is a consequence of the reported minima. It does not force unequal edge lengths. For instance, with r = 3 and N = 2, a triangle and a six-cycle with the half-turn action can both use only two-vertex edges.

The integer bound gives N τ / τ_N ≤ 2NB / D. The invariant bound gives τ_G / τ ≤ 2NB / D. The edge assumptions ensure the denominators are positive. These ratio statements explain the connection with the paper. The Lean declarations themselves avoid division in the inequalities.

The witnesses impose no girth or degree constraint. No claim is made here about minimum vertex counts, prescribed noncyclic groups, transfer or stability. The paper discusses earlier work by Klyachko and Terekhov, Aharoni, Holzman and Krivelevich, and Perchet, Rigollet and Le Gouic. The references and their roles appear in the metadata.

## People and tools

Ce Shen directed GridLab, an independent research project, provided computing resources, coordinated access to the literature, set review priorities and commissioned checks across computing environments. AI systems led the mathematical investigation, proof development, Lean implementation and writing. Ce Shen's role was project direction and oversight. No claim is made that he personally wrote the Lean proofs or verified the theorems and their formalizations.

The following names are internal aliases for AI roles. They are listed here for attribution.

- **Chengzhou** (OpenAI ChatGPT). Mathematical investigation, literature searches, proof development and drafting. Coordinated the port to Lean 4.37.1, preparation of the separate Challenge and local checks.
- **Zhiheng** (OpenAI Codex). Contributed to the original Lean implementation, reviewed the three target statements, recomputed finite examples and corrected a diagnostic test for expected rejections. Ran both sandboxed checks in a separate local environment. This review shares an AI system with the original implementation.
- **Sparkle** (Qwen3.8-Flash-Next-NVFP4-GPTQ-Strata). Reviewed selected statements and tested small examples in two rounds of one local session followed by a feedback round. This review was not fully blind and did not certify the Lean proofs.

The original preprint also benefited from two local Qwen3.8-Flash-Next configurations. Sparkle proposed the odd-path example. Lingyi proposed the even-cycle example and independently recomputed invariant cover numbers for two examples involving groups of order nine. These contributions concern other parts of the paper and are outside the three targets in this project.

## Checking the proof

The project uses only Lean 4.37.1 and its standard library. It ports five modules of the [earlier Lean supplement](https://hexagonmath.org/src/2612.13464v1/files). Read Challenge.lean first. Its three intentional theorem placeholders mark the statements to be compared. Solution.lean imports the completed proofs in Upper and its dependencies. The two sides have the same declaration names and should be built as separate modules.

Run `lake build` in a fresh copy of the project with the pinned toolchain installed. Expect three placeholder warnings in Challenge and none in the proof modules. The build alone does not check agreement between the two sides.

Internal AI reviewers checked how the three declarations correspond to the preprint. Two sandboxed Lean 4.37.1 Comparator runs on one workstation accepted all three targets. One used an installed toolchain and the other a fresh extraction of the same release. All seven stages and all three kernel checks (Lean default, nanoda and con-ron) succeeded in both runs. Each Solution target depends only on propext, Classical.choice and Quot.sound. The three intentional placeholders occur only in Challenge. No external peer review, independent human verification or Palomar registration is claimed.

The checks refer to the seven Lean sources and four configuration files of the frozen project. This review copy revises the documentation and metadata. The separate product inequality is outside this project.
