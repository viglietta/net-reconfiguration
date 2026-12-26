# Reconfiguring nets of convex polyhedra is PSPACE-complete

**Giovanni Viglietta** · Research announcement and Lean 4 formalization

If we cut the surface of a convex polyhedron along some of its edges and lay it out in the plane in one piece, without overlaps, we obtain a *net* of the polyhedron.

An **exchange** consists of rejoining the two sides of a cut edge and cutting a previously uncut edge. The result must again be a net.

In the **net reconfiguration problem**, we are given two nets of the same convex polyhedron and ask whether we can transform one into the other by a sequence of exchanges.

## Main results

We consider convex polyhedra with rational vertex coordinates. Their faces may have any number of sides and their areas may be irrational.

**Theorem 1.** The net reconfiguration problem is **PSPACE-complete**. It remains PSPACE-complete for polyhedra with triangular faces, integer vertex coordinates and integer face areas, even when each net has exactly two cuts absent from the other.

With one missing cut on each side, one exchange always suffices. With two, a transformation may be impossible. For every $k$, there are also pairs that can be transformed into one another, but only by temporarily undoing more than $k$ of their common cuts at the same time.

The cut edges form a spanning tree, called the *cut tree*. A *leaf* is a vertex incident to just one cut. A **leaf pivot** replaces this cut by another edge incident to the same vertex, which remains a leaf. Theorem 1 still holds if we allow only leaf pivots, even if the vertex at which we pivot must have degree at most five in the polyhedron.

**Theorem 2.** For every positive integer $n$, there is a convex polyhedron with $O(n^2)$ faces and two nets, each with exactly two cuts absent from the other, for which the minimum number of exchanges is exactly

$$(24n+18)2^n+28.$$

A shortest transformation can be carried out entirely by leaf pivots. Thus, even with unrestricted exchanges, no polynomial in the number of faces bounds the length of a shortest transformation.

The polyhedra in Theorem 2 also have triangular faces, integer vertex coordinates and integer face areas. The minimum is the same for all three choices of moves.

We obtain both results under either convention for boundary contacts. In a *weak net*, the interiors of the faces must be disjoint. In a *strict net*, faces may meet only where they remain joined after cutting. In our constructions both given nets are strict.

The input specifies the vertices, the supporting planes of the faces, the edges and their incidences, and the two sets of cuts. The algorithm checks the description of the polyhedron as well as both proposed nets. It rejects invalid inputs.

[Geometric model](MODEL.md) · [Complete Lean sources](https://github.com/viglietta/net-reconfiguration/releases/download/proof/net-reconfiguration.zip) · [Verification instructions](VERIFY.md) · [Citation](CITATION.cff)

## Proof strategy

### From edge reversals to exchanges

Consider the following problem from Hearn and Demaine’s [Nondeterministic Constraint Logic (NCL)](https://erikdemaine.org/papers/NCL_TCS/). At each vertex of a graph the three incident edges have weights either $2,2,2$ or $2,1,1$. An orientation is *legal* if the total weight directed into each vertex is at least 2. Can we transform one legal orientation into another by reversing one edge at a time, always maintaining a legal orientation?

We can represent all legal orientations of the graph by nets of a single convex polyhedron. The correspondence gives an exact relation between the two distances.

**Theorem 3.** For every such graph with $m \ge 1$ edges and at least one legal orientation, there is a convex polyhedron with $O(m)$ triangular faces and a distinct net for each legal orientation. If two orientations are $d$ reversals apart, the corresponding nets are exactly $10d$ exchanges apart. If the orientations cannot be joined, neither can the nets.

The designated nets are strict. The distance formula holds for all six combinations of moves and boundary contacts. The minimum is taken over **all** intermediate nets of the polyhedron. In particular, taking a route through nets that represent no orientation cannot give a shortcut.

### How the cuts record an orientation

We modify a construction of [Robert D. Barish](https://github.com/RBarish-UTokyo/Convex-Polyhedron-Edge-Unfolding-Vendor/Complexity/tree/677dfa5392cb638bca0f3b88beebcb65cc6cf3a5). In place of one triangular face we put a patch of small triangles. Inside the patch, the cuts connect each new vertex to one of two corners of the original triangle. We refer to these corners as the left and right corners.

We assign a weight to each new vertex. The shapes of the triangles are chosen so that if too much weight is connected to either corner, two faces overlap when unfolded. Thus the total weight on the left must lie in a certain interval.

Whenever the total reaches the upper end of the interval, we can read off a legal orientation. For each edge of the graph, one of two vertices, each weighing as much as the width of the interval, is connected to the left corner. Which one it is tells us the direction of the edge.

Restoring one cut can disconnect vertices from only one of the two corners. Hence in one exchange all vertices that change sides do so in the same direction. Moving a vertex of weight equal to the width of the interval from left to right takes the total from the upper end of the interval to the lower end. Before we can move another such vertex from left to right, the total must return to the upper end. Consequently, two consecutive readings differ in at most one edge.

The proof counts the cuts that must disappear during such a change. We choose the weights so that at least ten exchanges are necessary, and give a sequence of ten leaf pivots that suffices. The [geometric model](MODEL.md) explains where the number ten comes from.

### How to make the two nets nearly identical

Start with a legal orientation and mark one edge. Can we ever reverse it? We introduce two auxiliary bits, initially 00 and finally 11. We forbid 10, and allow 01 only when the marked edge points the other way. The original orientation must be restored at the end.

We must therefore reverse the marked edge, change the two bits, and return to the original orientation. We can always make the return trip by retracing our reversals. We choose the two endpoint nets so that the only difference between them is how two vertices are attached to the corners of the patch. Exchanging their attachments accounts for the two missing cuts on each side.

If the shortest sequence that reverses the marked edge has length $d$, the two nets are exactly $20d+28$ exchanges apart. Theorem 2 uses a related construction in which a sequence of pairs of bits forces a long return trip.

### From computations to edge reversals

For the hardness proof we use a generalization of constraint logic. We represent the direction of each edge by a bit and allow the same bit to occur in more than two constraints. We use two rows of bits to record consecutive configurations of a polynomial-space machine. While one row is fixed, we can write the next configuration in the other row. We may switch rows only after checking the transition. A designated bit can change precisely when the machine accepts.

### Checking the input and testing a net in polynomial space

The vertices and supporting planes are given separately. How can we check that the list of vertices is complete? Consider a point of the polyhedron and the faces containing it. Among the vertices common to these faces, some vertex must be at least as high as the point and some vertex at least as low. We check this in each of the three coordinate directions. If a vertex is missing, the test fails at that vertex, since it is the only point common to all its incident faces.

The test appears to involve infinitely many points. We add the planes through the listed vertices parallel to the coordinate planes. The answer now depends only on which planes contain the point and on which side of each remaining plane it lies. We construct a finite list of rational points realizing every such possibility, including points on the planes themselves.

Even a triangle with integer coordinates can have irrational area. For instance, the triangle with vertices $(1,0,0)$, $(0,1,0)$ and $(0,0,1)$ has area $\sqrt{3}/2$. We describe each face by a supporting plane with rational coefficients. The square roots introduced when we flatten the faces enter into sign tests that we can perform exactly in polynomial space.

For a strict net, we must also distinguish a contact created by unfolding from a connection that was never cut. Regard each uncut edge as a hinge. If two points coincide in the plane but are separate on the cut surface, closing a single well-chosen hinge separates them. Points that are still joined remain together whichever hinge we close. We use this test only to compare positions. We do not require a collision-free motion to the plane.

If the polyhedron has $m$ edges, a shortest transformation visits at most $2^m$ cut trees. We try each possible middle tree in turn and check the two halves recursively. The recursion has depth at most $m$. We can reuse the space needed to check individual nets and exchanges, so the whole search takes polynomial space.

## Guide to the formal proof

[Results.lean](Results.lean) states Theorems 1–3 in order, using the same description of the polyhedron throughout.

| Subject | Lean source |
| --- | --- |
| Input and geometric definitions | [MeshData.lean](MeshData.lean), [FlatSurface.lean](FlatSurface.lean), [FlatReach.lean](FlatReach.lean) |
| Nets, exchanges and leaf pivots | [FlatNet.lean](FlatNet.lean), [FlatRules.lean](FlatRules.lean) |
| Checking the input | [SyntaxCheck.lean](SyntaxCheck.lean), [Validation.lean](Validation.lean), [GeoValid.lean](GeoValid.lean) |
| PSPACE membership on all binary inputs | [TotalLanguage.lean](TotalLanguage.lean) |
| The common reduction for all six variants | [NetCompleteness.lean](NetCompleteness.lean) |
| Equivalence of the two descriptions used in the proof | [UniformInput.lean](UniformInput.lean), [DistanceTransfer.lean](DistanceTransfer.lean) |
| Integer coordinates and integer areas | [UniformInteger.lean](UniformInteger.lean) |
| Shortest transformations under the different rules | [LeafDistance.lean](Bridge/LeafDistance.lean) |
| The family in Theorem 2 | [Quantitative.lean](Bridge/Quantitative.lean) |
| The simultaneous representation in Theorem 3 | [GraphPairs.lean](GraphPairs.lean) |
| Reversing a marked edge | [SizeGraph.lean](Bridge/SizeGraph.lean) |

## Verification and acknowledgments

The repository and the [offline archive](https://github.com/viglietta/net-reconfiguration/releases/download/proof/net-reconfiguration.zip) include the proofs and all library sources. With Lean 4.37.1 installed, run `lake build` in the project directory. The [verification guide](VERIFY.md) describes the axiom checks and the optional kernel replay.

The proof uses the model of computation and the formalization of convex polyhedra and edge unfoldings developed by [Robert D. Barish](https://github.com/RBarish-UTokyo/Convex-Polyhedron-Edge-Unfolding-Complexity). Our reduction adapts his geometric construction to control the possible exchanges between nets.

[Contributions and sources](VERIFY.md#contributions-and-sources) · [Licenses](licenses/README.md)

The author used OpenAI Codex to formalize and check the proof.
