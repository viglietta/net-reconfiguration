# Checking the proof

**Giovanni Viglietta** · [Research announcement](README.md) · [Geometric model](MODEL.md)

## Main results

Start with [Results.lean](Results.lean). Its namespace is `NetSpace.Results`. The three theorems use the same type of input, `NetSpace.Instance`, defined in [FlatReach.lean](FlatReach.lean). The field `valid` expresses the [geometric conditions](FlatSurface.lean) that the input checker verifies. The number of faces is `x.n + 1`.

| Statement | Lean declaration |
| --- | --- |
| Theorem 1. PSPACE-completeness for each of the six variants, with one reduction to strict endpoint nets differing by two cuts each way | [`theorem_one`](Results.lean#L11) |
| Theorem 2. Minimum distance $(24n+18)2^n+28$ in all six variants | [`theorem_two`](Results.lean#L44) |
| Theorem 3. All legal orientations on one polyhedron, with distances multiplied by ten | [`theorem_three`](Results.lean#L52) |
| One missing cut each way suffices for one unrestricted exchange | [`one_missing_cut_each_way`](Results.lean#L92) |
| Two missing cuts each way can make a transformation impossible | [`disconnected`](Results.lean#L109) |
| No polynomial bound on the minimum length in terms of the number of faces | [`no_polynomial_bound`](Results.lean#L84) |
| Arbitrarily many common cuts must sometimes be undone simultaneously | [`many_common_cuts`](Results.lean#L130) |
| Minimum distance $20d+28$ for reversing a marked edge | [`marked_edge`](Results.lean#L74) |

The [move and contact rules](FlatRules.lean) determine the reconfiguration graph. Theorem 1 specifies [`netLanguage`](TotalLanguage.lean) for every binary word. An accepted word must describe a valid convex polyhedron and two valid nets joined by a path in that graph. The theorem lists the six PSPACE-completeness statements explicitly. A single reduction for each source language works for all six variants. The outputs have [integer vertex coordinates and triangular faces of integer area](UniformInteger.lean).

In Theorems 2 and 3, [`sameMinimum`](DistanceTransfer.lean) asserts the same shortest distance for both contact conventions and all three kinds of moves. The [constraint graph](Bridge/NCLGraph.lean) in Theorem 3 includes a legal orientation and a distinguished edge. In particular the graph has at least one edge. [Marked.lean](SingleCut/Marked.lean) defines the inflow condition.

## Contributions and sources

| Part | Description |
| --- | --- |
| [Original contributions](Results.lean) | We prove PSPACE-completeness for reconfiguring nets and give exact bounds on the number of exchanges. Our construction multiplies the minimum number of legal edge reversals by exactly ten when passing to exchanges between nets. |
| Shared work | The [constraint-logic reduction](Bridge/SourceHardness.lean) is also used in the blooming proofs. The [arithmetic and sign tests](EndAccess.lean) share code with [sequential blooming](https://github.com/viglietta/sequential-blooming). |
| Adapted proofs | We adapt Robert D. Barish’s geometric construction to control which cuts can be exchanged. The [adapted modules](licenses/README.md#adapted-proofs) include his geometric and stack-machine proofs. |
| Bundled libraries | The [Vendor](Vendor/) directory contains the required parts of Robert D. Barish’s formalization, Mathlib and its supporting libraries. See [sources and licenses](licenses/README.md). |

## Offline verification

Use a copy of the repository or extract [net-reconfiguration.zip](https://github.com/viglietta/net-reconfiguration/releases/download/proof/net-reconfiguration.zip) from the [release](https://github.com/viglietta/net-reconfiguration/releases/tag/proof). Both contain the project, all imported library sources and their licenses. The [checksum](https://github.com/viglietta/net-reconfiguration/releases/download/proof/SHA256SUMS) applies to the attached ZIP.

With the [specified Lean toolchain](lean-toolchain) (Lean 4.37.1, including Lake) already installed, run the following command in the directory containing [lakefile.lean](lakefile.lean).

```sh
lake build
```

The build uses local sources throughout. It requires no downloads, Python, JavaScript runtime or external solver. Five JavaScript files are included as resources read by the ProofWidgets library during compilation. A first build may take several hours. To limit parallel compilation, set the environment variable `LEAN_NUM_THREADS` to `1` before starting Lake.

The default build includes [Audit.lean](Audit.lean). It follows the dependencies of every project theorem and rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. It also reports the axioms of the principal statements individually. To display these reports again, run

```sh
lake env lean Audit.lean
```

For an optional second check, run

```sh
lake env lean --run Replay.lean
```

[Replay.lean](Replay.lean) asks Lake for the imports of `Results` and replays the declarations of all 935 project modules through Lean’s kernel in dependency order. It uses the compiled libraries as dependencies.

## Reading the proof

The [input record](MeshData.lean) lists vertices, supporting planes and edge incidences. [Record.lean](Record.lean) adds the two edge masks. [RecordDecode.lean](RecordDecode.lean) and [SyntaxCheck.lean](SyntaxCheck.lean) prove that parsing and re-encoding recognize precisely the binary records. The [geometric model](MODEL.md) describes the tests in [GeoChecks.lean](GeoChecks.lean).

[SampleSigns.lean](SampleSigns.lean) proves that the rational samples realize every sign pattern. [SampleCost.lean](SampleCost.lean) and [Validation.lean](Validation.lean) prove that the tests can be carried out in polynomial space. [GeoValid.lean](GeoValid.lean) identifies their geometric meaning once a proposed mask supplies a spanning tree of face adjacencies. [TotalLanguage.lean](TotalLanguage.lean) checks the existence of this tree and proves `total_membership`. Its declarations `malformed_rejected`, `invalid_surface_rejected` and `invalid_endpoints_rejected` state the rejection guarantees separately.

[FlatNet.lean](FlatNet.lean) treats a single drawing. [FlatReach.lean](FlatReach.lean) proves the space bound for reachability on valid polyhedra. [NetCompleteness.lean](NetCompleteness.lean) supplies the common reduction and proves hardness for any decider that agrees on the restricted instances produced by the reduction. [Bridge.lean](Bridge.lean) defines `Complete` using polynomial-time many-one reductions.

[Machine.lean](Vendor/Complexity/Machine.lean) defines deterministic one-tape Turing machines with binary inputs. [Space.lean](Bridge/Space.lean) requires halting on every input word and a polynomial bound on the tape size at every step. The hardness proof starts with an arbitrary such computation. The theorem `Bridge.TwoRows.signed_hard` in [SourceHardness.lean](Bridge/SourceHardness.lean) converts it into Boolean constraints. No complexity theorem about constraint logic is assumed.

[TriangleResults.lean](TriangleResults.lean) collects the geometric results for triangular meshes. [HullSurface.lean](HullSurface.lean) and [HullTree.lean](HullTree.lean) verify the incidences and connectivity of the faces. [WireTime.lean](WireTime.lean) and [WireBack.lean](WireBack.lean) bound the time for the conversions. The theorem `polynomial_isomorphism` in [UniformInput.lean](UniformInput.lean) proves that the two conversions are inverse on the image of the triangle format and that they preserve the entire reconfiguration graph.

The lower bound in [Metric.lean](Bridge/Metric.lean) applies to unrestricted exchanges through weak nets. The matching upper bound uses leaf pivots through strict nets. [LeafDistance.lean](Bridge/LeafDistance.lean) combines the two bounds. The endpoint modification is proved in [MetricAdjustUp.lean](Bridge/MetricAdjustUp.lean) and [MetricAdjustDown.lean](Bridge/MetricAdjustDown.lean).

[Research announcement](README.md) · [Geometric model](MODEL.md) · [Sources and licenses](licenses/README.md)
