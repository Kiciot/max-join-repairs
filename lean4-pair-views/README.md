# Formal verification supplement

*Maximum Join Cardinality under Primary-Key Repairs: Complexity and Determinacy*. Theorem 7.1 gives the outer-pair interval, Theorem 7.2 gives the three-support width boundary, Theorem 8.3 gives the footprint bounds, and Table 3 reports Leipzig.

The supplement proves the joint-schema guarantee and its full attainable spectrum in Lean. It also proves the split-schema feasibility and cut characterizations, and checks how the split guarantee follows from concrete path/cut duality. A separate Lean program rebuilds the Leipzig release tables and certifies every integer in their reported ranges.

## Run the checks

Use Python 3 and the official Lean **4.36.0** distribution. The project uses Lean's standard library. From this directory run

```sh
python3 verify.py
```

With a standalone toolchain, use `python3 verify.py --bin /path/to/lean/bin`. An elan installation resolves the version in `lean-toolchain`. On the author's Apple Silicon installation the driver also recognizes the project-specific toolchain cache. The check runs offline once this toolchain is available. The release tag, commit, tested distribution and its upstream SHA-256 are recorded in `toolchain.json`. [Official Lean release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)

The driver builds the sources with warnings treated as errors, inspects the axioms of nineteen named theorems, exports their proof terms and checks the export with both the Lean kernel and Nanoda. The configured axiom policy admits exactly `propext`, `Classical.choice` and `Quot.sound`. Replacing the proof of the joint guarantee with the numeral zero is an explicit rejection test for both checkers. [Lean declaration exporter](https://github.com/leanprover/lean4export) · [Nanoda type checker](https://github.com/ammkrn/nanoda_lib)

The recorded export is also independently checkable with the pinned distribution's `bin` directory on the search path.

```sh
gzip -dc evidence/theorems.ndjson.gz | nanoda_bin nanoda.json
```

## Map from the paper to the theorems

`Edge G` is the subtype of released outer pairs. A table records which active labels occur on each edge. Compatibility requires every released edge and every label to occur. A packing chooses actual rows and requires distinct left values, middle labels and right values. For finite tables, a packing of size *n* together with the impossibility of size *n* + 1 certifies an exact maximum.

| Paper statement | Lean declaration | What the checker establishes |
|---|---|---|
| Joint lower endpoint | `joint_sharp_guarantee` | The sharp minimum is one exactly when an outer edge meets every edge, or distinct active labels can be assigned representatives in distinct components of the disjoint-edge graph. Otherwise the sharp minimum is two. Both cases include an attaining table. |
| Complete joint interval | `exact_joint_spectrum` | Each size above that lower endpoint is attainable exactly while an outer matching and distinct labels of that size exist. In finite notation the upper endpoint is min(*k*, μ(*G*)). |
| Split feasibility | `split_feasible_iff_cover` | A nonempty outer graph has a split realization on *k* labels exactly when at most *k* bicliques cover it. |
| Split cut characterization | `split_small_cut_iff` | On a feasible release with at least one active label, some realization has a cut of size at most *n* + 1 exactly when *k* ≤ *n* + 1 or deleting an incident star center leaves an *n*-biclique cover. |
| Split packing threshold | `split_threshold_from_duality` | Using Proposition 3.1's concrete path/cut duality, failure to guarantee *n* + 2 is equivalent to *k* ≤ *n* + 1 or the existence of a vertex *v* with β(*G* − *v*) ≤ *n*. The dependency is explicit in the theorem type as `ConcreteDualityAt`. |
| Split endpoints on certified data | `incompatible_lifts`, `packing_le_cut`, `split_endpoints_from_certificates` | Mutually incompatible outer edges force a packing in every split realization. A cut certifies an upper bound. Low and high realizing tables certify the sharp endpoints. |
| Joint specialization used on Leipzig | `joint_two_of_three_edges` | Three disjoint outer edges and two distinct active labels already force a sharp joint minimum of two. |
| Uniform cycle choice in Theorem 7.2 | `RingChoice.ring_uniform_from_injective` | On a finite cyclic list, an injective assignment of each slot to itself or its successor makes the same choice at every slot. |
| Ten-row switch | `ProjectionSwitch.naturalJoin_eq_listed`, `compatible_exactly_three`, `max_pair_width_two` | The pair join recovers the ten rows, exactly three subrelations realize the release, and the maximum fiber size is two. All three declarations are in the ProjectionSwitch namespace. |
| Interface to the other rows | `ProjectionSwitch.switch_join_external`, `ProjectionSwitch.sameSupports_glue_iff` | With disjoint X and Y alphabets and shared Z values, the join and the equality-of-supports condition factor over the two blocks. |
| General upper bound in Theorem 8.3 | `DirectPacking.rank_upper` | From the membership semantics, footprint rank at most *r*, and an optimal disjoint family of size *P*, constructs a compatible table all of whose packings have size at most *rP*. A three-role fiber of width *W* has rank at most *W* + 2. |
| Incidence footprints | `PlaneRelease.footprint_semantics` | For each of the three types of pair, membership in the footprint is equivalent to occurrence in a candidate row extending that pair. |
| Direct packing on the plane | `PlaneRelease.direct_two` | Two distinct labels and a nonincident line and point give two disjoint footprints. Line intersection and point joining bound every disjoint family by two. |
| Guaranteed matching on the plane | `PlaneRelease.full_matching` | With *q(q+1)+1* lines, at most *q+1* lines through each point and a witness for every line–label pair, every compatible table packs all *q+1* labels. No packing can use more. |

The cover guarantee in Theorem 8.3 uses the published tripartite packing–cover theorem of Aharoni and the elementary parity construction in the article. The four Lean declarations for Section 8 verify the width bound and the incidence construction.

The plane arguments take the stated finite-incidence properties as hypotheses. The paper cites finite projective planes of prime-power order to instantiate the construction and passes from these widths to an arbitrary width cap. The executable check in experiments.zip generates concrete finite planes directly from coordinates.

All declarations are under `JoinAudit`. `Audit.lean` gives the precise entry points. The article proves the flow characterization and the reductions establishing the complexity classes. The companion proof project in ../lean4 formalizes the full split interval under path/cut duality. The program below checks split no-gaps directly on each released Leipzig instance.

## Leipzig replay

| Matching rule | Outer pairs | Active DBLP IDs | Observed maximum | Sharp split range | Attained sizes checked | Joint minimum |
|---|---:|---:|---:|---:|---:|---:|
| Original mappings | 4,965 | 2,161 | 2,153 | 2,142–2,153 | 12 | 2 |
| Three title words | 5,672 | 2,200 | 2,168 | 2,109–2,169 | 61 | 2 |
| Two title words | 11,014 | 2,248 | 2,188 | 1,979–2,191 | 213 | 2 |

The four compressed inputs in `data/` are byte copies from v12-r2's reproducibility archive. They contain the two original compact binary relations for each rule and the endpoint witnesses distributed with the paper. Their SHA-256 digests are listed in `data/sources.json`. Each rule releases its own outer graph and active DBLP identifiers. The recorded summary fields in the endpoint file are unused by the checker.

`replay/Leipzig.lean` builds the released graph from the two relations, checks every incompatible-edge pair, and verifies path packings against equally sized cuts. At each of the **286 rule–size combinations**, it constructs a complete pair of binary relations on exactly the released labels, checks equality of the resulting outer graph, and checks an attaining packing and cut. For the interior values, `replay/propose.py` proposes which connected components use their low or high rectangles. Lean validates each proposed table against the original release. Six deliberately corrupted numerical witnesses test the rejection paths.

The symbolic results above are checked proof terms. The Leipzig numbers are obtained by executing the Lean verifier on the archived inputs. `evidence/verification.log` records the run. The supplement manifest identifies the distributed experiment archive and proof files.
