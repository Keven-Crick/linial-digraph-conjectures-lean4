# Linial’s digraph conjectures and orthogonal colourings

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25390952.svg)](https://doi.org/10.5281/zenodo.25390952) · **Zenodo (PDF + archive):** [10.5281/zenodo.25390952](https://zenodo.org/records/25390952) (Concept DOI: [10.5281/zenodo.25390951](https://doi.org/10.5281/zenodo.25390951)) · **Writeup:** [kevencrick.com/p/linial-digraph-conjectures-lean4/](https://kevencrick.com/p/linial-digraph-conjectures-lean4/)

A Lean 4 formalization of the main results of Hui Lei, Yongtang Shi and Zhenyu Yang, *Proof of Linial's conjectures on path partitions and colourings of digraphs* (arXiv:2612.28170v1). It uses only the Lean core library (`Init`) and has no other dependencies. The paper proves both of Linial's conjectures (Linial, J. Combin. Theory Ser. A 30 (1981) 331–334). The formalization also proves two families of examples that show two size bounds are sharp (not stated in arXiv:2612.28170; priority unassessed).

**Author of the formalization:** Keven Crick (ORCID 0009-0005-1705-5205).
**Mathematics credit:** every result taken from arXiv:2612.28170v1 is due to Lei, Shi and Yang. The conjectures are due to Linial, Berge, and Aharoni, Hartman and Hoffman.
**Acknowledged prior work:** Linial's primal inequality (Conjecture 1.1) was formalized earlier in Lean (`mlelarge/linial-berge-lean`) and in Rocq (`graph-conjectures-rocq`). This development is independent of both.
**Search scope:** No prior Lean 4 formalization of arXiv:2612.28170 / Dual Conjecture 1.2 was found in dated searches of GitHub and Palomar (December 18, 2026); absence of a hit does not establish global priority.

## What is proved

**Setting.** A digraph is a duplicate-free list `U` of vertices with an arc relation `D`. Loops are excluded. Pairs of opposite arcs are allowed.
- A path is a list with an arc from each entry to the next. A family of paths or sets is disjoint when its concatenation has no repetitions.
- The s-norm of a family is the sum of min(s, |A|) over its members A.
- π_s and χ_k are the minimum s-norm of a path partition and the minimum k-norm of a proper colouring.
- α_s and λ_k are the maximum number of vertices covered by s disjoint stable sets and by k disjoint paths.
- The extremal values are defined through a maximum "saving". The theorems `minimum_norm` and `maximum_cover` prove that these definitions are attained and that they really are the minima and maxima above.

All names below are in the namespace `Linial`, in `LinialDigraph/Solution.lean`.

| Declaration | Result |
| --- | --- |
| `linial_primal` | Conjecture 1.1 (Linial): π_s(D) ≤ α_s(D) for every s ≥ 1 |
| `linial_dual` | Conjecture 1.2 (Linial's dual conjecture): χ_k(D) ≤ λ_k(D) for every k ≥ 1 |
| `linial_unified` | Theorem 1.3(i)–(iii), see below |
| `orthogonal_equivalence` | Theorem 1.7, see below |
| `ahh_implies_berge_three` | The consequence of Theorem 1.7: the Aharoni–Hartman–Hoffman conjecture implies Berge's conjecture for s = 3 |
| `forest_through` | Lemma 2.2: every path lies in some search forest, as tree arcs that are kept in H |
| `dag_concavity`, `dag_conjugacy`, `dag_stable_cuts` | Lemma 2.6(a)–(c) for acyclic digraphs |
| `prefix_formula` | Lemma 3.1 under the bound n < (k+1)(s+1): π_s(D̃) + λ_k(D) = n + ks |
| `gap_duality` | Proposition 3.7: both identities between the integer gaps α_s − π_s and λ_k − χ_k |
| `orthogonal_threshold_sharp`, `floor_threshold_sharp` | Sharpness families (additional results, see below) |
| `minimum_norm`, `maximum_cover` | The extremal values are attained and are the true extrema |

### Theorem 1.3
Search forests are characterized by their depth-first-search properties:
- finishing times injective on U;
- the subtree-interval property;
- every ancestor pair is linked through arcs of D;
- every arc goes either to a vertex that finishes earlier or to an ancestor.

H = `keep F` deletes exactly the arcs that go to a proper ancestor. `linial_unified` proves two things: a search forest exists, and every search forest F satisfies all of the following.
- H is acyclic.
- For every s ≥ 1:
  - π_s(D) ≤ π_s(H) ≤ α_s(D);
  - there are s pairwise disjoint stable sets of D that are antichains of F and cover at least π_s(H) vertices.
- For every k ≥ 1:
  - χ_k(D) ≤ λ_k(H) ≤ λ_k(D);
  - there is a proper colouring of D whose classes are antichains of F, with k-norm at most λ_k(H).
- If D is oriented, then in both of these families the union of any two members induces an acyclic subdigraph.

### Theorem 1.7
`AHH` is the Aharoni–Hartman–Hoffman conjecture: every family of exactly k vertex-disjoint nonempty paths covering λ_k(D) vertices has an orthogonal proper colouring, i.e. every colour class C meets min(k, |C|) of the paths. `Berge R` is Berge's strong path partition conjecture, restricted to s-optimal path partitions whose paths of order less than s satisfy R. `orthogonal_equivalence` proves:
- `AHH` is equivalent to `Berge` with "short paths have one vertex";
- `AHH` is equivalent to `Berge` with "short paths are cliques";
- the unrestricted `Berge` implies `AHH`.

Neither conjecture is assumed as an axiom or asserted unconditionally.

### Additional results: sharpness families
These two theorems are not stated in arXiv:2612.28170; priority unassessed. They concern k + 1 disjoint transitive tournaments of order s + 1, for every k, s ≥ 1, and the canonical optimal family of the first k tournament paths.
- `orthogonal_threshold_sharp` proves:
  - The order is exactly (k+1)(s+1).
  - The hypothesis of Lemma 3.1 fails at j = k + 1.
  - The prefix identity of Lemma 3.1 fails: π_s(D̃) + λ_k(D) < n + ks.
  - An orthogonal colouring of the canonical family exists.
  - Every orthogonal colouring of any optimal family of k paths has at least s + 1 classes of size at least k + 1.
- `floor_threshold_sharp` is the case s = 2. There k = n/3 − 1, and every orthogonal colouring has at least three classes with more than one vertex.
  - So the bound "at most two colour classes of size greater than 1" in Corollary 1.8 can fail one step below its threshold ⌊n/3⌋ ≤ k.
  - Orthogonal colourings still exist in this family.
  - Corollary 1.8 itself is not formalized, because it relies on the theorem of Berger and Hartman for s = 2.

## Scope
- The polynomial-time statement, Theorem 1.3(iv), is not formalized, and no executable depth-first search is provided. The proofs use classical existence arguments.
- Lemma 3.1 is formalized under its numerical bound n < (k+1)(s+1), not under the general hypothesis on λ_j.
- Corollaries 1.8 and 3.4 and Remarks 3.3 and 3.5 are not formalized.
- The proof of the main inequalities goes through an integral assignment duality on H, not the minimum-cost flow argument of the paper. The paper's statements are formalized; its proofs are not followed line by line.

## Build and check

Requirements: Lean 4.37.0. There are no external packages.

```bash
sha256sum -c SHA256SUMS
lake build
lake env leanchecker --fresh LinialDigraph.Solution
```

**Size and hygiene.**
- The 20 modules in `LinialDigraph/` contain 2,663 lines, 206 theorems, 75 definitions and 7 structures or inductive types.
- Every module starts with `module` and opens `@[expose] public section`. Every module imports only `Init` or other modules of the library.
- The modules contain no `sorry`, no `axiom` and no `native_decide`.
- `#print axioms` for the 15 declarations listed above reports only `propext`, `Classical.choice` and `Quot.sound`.

**Independent checks.** These used the unmodified sources, with Lean 4.37.0 at commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d.
- **x86-64 and aarch64:** a clean `lake build` with 0 warnings, the 15 axiom reports (identical on both architectures; only `propext`, `Classical.choice` and `Quot.sound`) and a fresh kernel replay by `leanchecker`.
- **Altered statements rejected:** 16 deliberately altered versions of the theorem statements (15 of them false) and 14 altered definitions were all rejected.
- **Automated sweep:** 36 further statement mutations (inequality flips and hypothesis removals) were tried, and 34 were rejected. The two accepted ones remove the hypotheses 0 < k and 0 < s of `orthogonal_threshold_sharp`, which its proof does not use.

## Licence

Apache-2.0 (see `LICENSE`).

## How to cite

Keven Crick, *Linial’s digraph conjectures and orthogonal colourings* (Lean 4 formalization), 2026. Please also cite H. Lei, Y. Shi and Z. Yang, arXiv:2612.28170.

---

## Manuscript & Fail-Closed Verification

- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`, Version `v1.0.0`, Apache-2.0)
- **Fail-Closed Verification:** `python3 -IB repro/verify_all.py` (add `--lake /path/to/lake` for live build and `leanchecker --fresh`)
