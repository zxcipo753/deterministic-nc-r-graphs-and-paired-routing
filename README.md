# Deterministic NC Perfect Matching in Fixed-Degree *r*-Graphs and Maximal Paired Routing

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py)

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 23, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Results

This manuscript proves two unconditional results in logspace-uniform deterministic $\mathsf{NC}$, neither requiring expansion, bounded treewidth, bounded path lengths, or topological restrictions:

1. **Fixed-degree *r*-graphs and fixed-denominator rounding (Theorem 1 & Corollary 2).** For every fixed integer $r \ge 3$, a logspace-uniform deterministic $\mathsf{NC}$ algorithm tests whether a loopless $r$-regular multigraph is an $r$-graph (every odd vertex subset has cut capacity at least $r$) and, if so, constructs a perfect matching using original edge labels. The matching simultaneously meets every tight odd cut of capacity $r$ in exactly one edge and may include or avoid any prescribed edge. Equivalently, any supplied feasible fractional perfect matching with fixed common denominator $r$ is rounded in deterministic $\mathsf{NC}$ to a perfect matching in its support preserving every tight odd cut. The algorithm uses no bipartite-matching or network-flow oracle.
2. **Maximal paired routing, linear matroid parity over $\mathbb{Q}$, and $4a$-blockers (Theorem 3, Corollary 4 & Corollary 5).** A self-contained logspace-uniform deterministic $\mathsf{NC}$ algorithm constructs a maximal collection of edge-disjoint (or vertex-disjoint) simple two-branch routes from distinct roots to paired terminal sinks in any finite unit-capacity directed graph (allowing directed cycles). The output achieves at least half the maximum number of routable pairs and remains maximal even under arbitrary rerouting of chosen pairs, with the first round alone finding at least $k / (4096\lceil\log_2(M+2)\rceil)$ pairs. From a reroutably maximal packing of $a$ pairs, deterministic $\mathsf{NC}$ constructs a blocker of at most $4a$ arcs (or vertices) meeting every feasible two-path bundle. The same framework yields a deterministic $\mathsf{NC}$ factor-2 approximation and maximal independent pair set for linear matroid parity explicitly represented over $\mathbb{Q}$ (and over any fixed effective subfield of $\mathbb{R}$ equipped with logspace-uniform $\mathsf{NC}$ exact linear-algebra primitives with polynomial output lengths). Conditional on the simultaneous unit-cost common contraction theorem of Peng and Wu (2026, Theorem 4), combining it with Theorem 3 constructs maximal vertex-disjoint shortest simple augmenting paths of unrestricted length achieving at least half the maximum packing.

## Structure of the paper

- **Section 2** collects the shared deterministic $\mathsf{NC}$ primitives: local Edmonds alternating-forest matching on polylogarithmic graphs, pairwise-independent residue-cell bit fixing and implicit disjoint packing from exact prefix counts (with balanced common-denominator product score comparisons), explicit-graph MIS, and exact rational linear algebra via trace-exponential determinants.
- **Sections 3–5 (Part I)** prove Theorem 1 and Corollary 2: factor-criticality and port deletions, bounded-interface interior replacement, cycle-interval rotations with explicit copy pointers and recursive $(r-2)$-failure safety certificates on residual subgraphs $J=(G'-D)[K]$, local repair via strict interval descent (restricting tight-set stops strictly to $1 \le q < s$ and outputting Trial 1 directly at $q = s$), scale-maximizing cycle counting on nested cut witnesses, exact nested walk-DP prefix counting, and laminar tight-cut lifting.
- **Sections 6–8 (Part II)** prove Theorem 3, Corollary 4, and Corollary 5: inline characteristic-zero Wronskian polynomial rank tests, deterministic $\mathsf{NC}$ bipartite $0/1$ minimum-weight search and unit-capacity simple-path flow via parallel cycle-erasure shortcutting, simultaneous linkage slot quotients, inline Brascamp–Lieb subspace-deficiency integer dimension testing, existential Forster–Barthe real positive-definite scaling, pairwise-independent trace-rank sampling, reroutable $1/2$-approximation, linear matroid parity over $\mathbb{Q}$, and the $4a$-blocker.

## Reproduction

With Tectonic and Python 3.8+ installed, run:

```sh
tectonic -X compile main.tex
python3 -I -B -W error verify.py
```

The verifier uses only the Python standard library, prints counts for each of its 9 finite-check suites, and ends with `PASS all 9 suites`.

| Suite | Finite checks |
| --- | --- |
| `selection and MIS` | Residue arrangement cells and implicit maximal disjoint packing across 9 batches; deterministic MIS across all 1,098 labelled simple graphs of order 2–5; exact common-denominator product score and cross-product comparisons on the $d=2048$ prime-denominator instance (1,455-bit reduced denominator). |
| `walk recurrence` | Weighted bounded-length walk prefix counts vs. direct Cartesian enumeration of 6,248 padded descriptions across 1,435 prefixes (6,144 repeated-step descriptions). |
| `fixed-degree r-graphs` | 325 small $r$-graphs ($r \in \{3,4,5,6,8,10,12,16\}$), 3,077 rotation steps, 2,299 lifts, 130 laminar tight-cut prescribed-edge queries (1,362 quotient states), and disjoint/containing strict descents on two 24-vertex simple 4-graphs. |
| `r-graph edge-case regressions` | 12-vertex $r=4, s=1$ regression graph exhibiting 8 disconnected tight 5-sets at $q=s$ (4 disconnected in $\mathrm{supp}(G)$) while Trial 1 lifts cleanly (all 112 labelled matchings); $s=2$ intermediate tight-set connectedness checks (including doubled Petersen); parallel port-pointer lift verification; and all 322 connected 6-vertex 4-graph ring instances confirming the residual-subgraph test rejects all 31 unsafe rotations. |
| `bipartite 0/1 costs` | Exhaustive check of all 19,683 weighted $3\times 3$ masks (15,632 feasible), Bellman–Ford dual potentials, 247 tight Taylor matrices (width $D=3$), and dual valuation bounds ($D=469$). |
| `Taylor columns and slots` | 4,164 exhaustive subset rank restrictions ($n \le 3$, $D \in \{2,3\}$), 16 exact floor decodings ($D=17$), 384 linkage quotients mod $1000003$ (192 acyclic, 192 with directed 2-cycles), and 4 parallel cycle-erasure shortcutting regressions (including $s\to u\to v\to u\to t$). |
| `subspace dimension tests` | Exact rational floor decoding of $\Delta$ on 6 line configurations, 74 random modular instances (325 derivative-dimension checks by enumeration), and 44 transformed 5D coordinate-plane tests. |
| `pairwise sampling` | 41 coordinate-subspace packing rounds via exact residue cells, 100 scalar pairwise score bounds, and 3 large star+matching peeling checks with theorem constants. |
| `paired routing and 4a-blocker` | 8-vertex $H_0$-insufficiency example, 320 random layered directed networks (12,070 rank subsets, 320 reroutable maximal packings, 321 verified $4a$-blockers, 85 $H_0$-insufficient cases total), cyclic path-union blocker check, and factor-2 tightness check. |

These tests are finite consistency checks on small instances and selected identities; asymptotic circuit depth, logspace uniformity, large-order progress bounds, and scaling existence are proved analytically in the manuscript.

## Citation and license

[Citation metadata](CITATION.cff) and [deposit metadata](.zenodo.json) accompany the manuscript. All files are released under the [MIT License](LICENSE).
