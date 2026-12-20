# Lean proofs for Maximum Join Cardinality under Primary-Key Repairs: Complexity and Determinacy

The proofs follow a repair from the facts a witness needs to the rows and projections used in the paper's reductions. The statements quantify over families of arbitrary size. The worked instance in Figure 4 also has an exact, machine-checked optimum.

## Replay

Use the official Lean 4.36.0 distribution and Python 3. With Elan installed, run the following from the directory containing this file.

```sh
elan toolchain install leanprover/lean4:v4.36.0
python3 verify.py
```

The project uses the standard library bundled with Lean. After installing the toolchain, the replay runs offline. For a quick source build use `lake build`. To inspect one statement, open its module or run `lake env lean -DwarningAsError=true Audit.lean` after building.

## Results and assumptions

Numbers below refer to the revised article. The Lean namespace `FigureTwo` retains its original name and refers to Figure 4. Each name in the table occurs in the indicated source file.

| Article result | Machine-checked statement | Source and entry point |
| --- | --- | --- |
| Lemma 2.2, simultaneous witnesses | A family of input witnesses extends to one repair exactly when witnesses using the same relation and key demand identical rows. At each threshold the repair problem is equivalent to finding an FD-consistent subtable of the full witness relation of that size or larger. Agreement at a source value propagates along every key-graph path. | [Repair.lean](JoinBounds/Repair.lean), `simultaneousWitnesses`, `thresholdIffFDSubset`, `witnessDeterminedAtSource` |
| Proposition 3.1, the lift to a single repair | One extension per viable descendant key serves every path reaching that key. On the outward-tree layout, a repair admits at least $k$ distinct witnesses exactly when $k$ supported source tuples are disjoint in every root role. | [ForestLift.lean](JoinBounds/ForestLift.lean), `liftSupportedPaths`. [SourceViews.lean](JoinBounds/SourceViews.lean), `threshold_iff_sourcePacking` |
| §4, nonlocal root group and Figure 4 | The local facts decode to graph triangles, and disjoint triangles lift to a common repair. Both directions hold along an arbitrary shared-child chain with the stated role geometry. The ten-atom Figure 4 discharges the geometry. Its two fact constructions agree on witnesses for every input graph, and the printed instance has optimum 2. | [Nonlocal.lean](JoinBounds/Nonlocal.lean), `reduction`, `FigureTwo.edgeReduction`, `FigureTwo.printedOptimum` |
| Theorem 6.1, source projections | Joining all root-group projections reconstructs the full root relation. If the released column sets cover those scopes, identical views give identical repair thresholds. In the omitted-scope construction, every proper projection agrees while the smaller table packs at most $d$ rows and the larger table packs $n$, for arbitrary $n$ and $d>0$. | [SourceViews.lean](JoinBounds/SourceViews.lean), `rootJoinDependency`, `thresholdDeterminedByViews`. [MissingScope.lean](JoinBounds/MissingScope.lean), `arbitraryGap` |
| Theorem 6.1, equal-size inputs | With at least two roles in a missing scope, exchanging the two added lists gives an involution. All proper projections agree. For every positive $n$, the first table admits a packing of $n$ and the second is nonempty with every packing bounded by $d+1$ for $d$ roles. Companion Section 1 lifts this separation to equal base-relation and full-join cardinalities. | [EqualSize.lean](JoinBounds/EqualSize.lean), `JoinBounds.EqualSize.separation` |
| Theorem 7.1, path centered at the hidden label | A nonempty outer graph is realizable on $k$ active labels exactly when its biclique cover number is at most $k$. On a feasible release the integer spectrum runs from `min(k, 1 + minᵥ β(G−v))` to `min(k, μ(G))`. The construction restores the published label count at every intermediate value and preserves every outer edge. | [StarCover.lean](JoinBounds/StarCover.lean), `realizable_iff_cover_number`, `hidden_center_interval`. [Relabel.lean](JoinBounds/Relabel.lean), `restore_published_labels` |
| Lemma 4.2 and Theorem 7.5, recovery from pair supports | For every loop-free graph of degree at most three the encoded rows of its double subdivision have binary pair histograms. Joining the three positive pair supports recovers precisely those rows. Every compatible table is identical, each role value occurs at most twice, and a packing of size $k$ corresponds exactly to a set of $k$ independent vertices in the subdivision. | [PairRecovery.lean](JoinBounds/PairRecovery.lean), `Subdivision.subcubicReduction` |

For the finite double subdivision $H$ of $G$, the maximum independent-set size satisfies $α(H)=|E(G)|+α(G)$. The lower bound extends any original independent set by one inner vertex per edge. For the upper bound, decoding a selection can discard an original vertex only on an edge where neither inner vertex was selected. On a loop-free graph of degree at most three, a completion of the three labeled pair supports admits a packing of size $|E(G)|+k$ exactly when $G$ has an independent set of size at least $k$. [SubdivisionScore.lean](JoinBounds/SubdivisionScore.lean), `alphaShift`, `subcubicSourceReduction`.

**Proof interfaces.** The tree proofs take the source/descendant layout, the group assignment, and the relevant key-reachability witnesses as input. The nonlocal reduction takes its role partition and connecting paths. Figure 4 constructs all these paths explicitly. The omitted-scope proof concerns tables on the selected scope. The article supplies their extension to the full schema and the separate obstructions for queries outside the tree class.

The hidden-center proof uses integral packing/cut duality for the layered networks. The hypotheses `publishedDuality` and `prefixDuality` in `hidden_center_interval` give an equally large packing and cut in a single network. The interval, its attainability with exactly the published labels, and the formula for the minimum across all realizations are proved from these hypotheses. The separate pair-view project checks the ternary-scope interval, the selection ring and switch, and the Leipzig endpoint constructions. The article proves the query classification, the reductions to the complexity classes, nonnegative SUM and the marginal-loss exponent. See [the pair-view guide](../lean4-pair-views/README.md) for the exact declarations.

## What the replay checks

1. Lake recompiles the proof sources with warnings treated as errors.
2. `Audit.lean` finds theorems by their originating module, audits their transitive axiom dependencies, and rejects any project axiom. Its allowlist contains Lean's propositional extensionality, classical choice and quotient soundness. The log counts Lean declarations, including generated helper theorems.
3. Lean's kernel replays the aggregate module and its imports into a fresh environment. The driver then exports the named results listed in `Audit.lean` with their dependencies. Both the official kernel and the separate Rust type checker Nanoda recheck this export. Nanoda permits the same three axioms.

The build and independent kernel checks are recorded in verification.txt. SHA256SUMS.txt lists the proof sources and replay record.
