# Nets, cut trees and exchange distances

**Giovanni Viglietta** · [Research announcement](README.md) · [Verification instructions](VERIFY.md)

## Which nets are considered?

The input describes a bounded, three-dimensional convex polyhedron. Its vertices have rational coordinates. We give one supporting plane for each face, using rational coefficients and an outward normal of arbitrary positive length. Faces are maximal planar facets. There is no restriction on the number of sides or on the area of a face.

For each edge we list its two incident faces and the indices of its two endpoints. The record repeats the coordinates of the first endpoint, which gives a point on the line about which we flatten the neighboring faces. Two bit vectors specify the uncut edges in the proposed nets. On the tape a 1 means *uncut*. In the mathematical representation of a set of cuts, a true bit means *cut*.

The decision procedure is defined on all binary words. It rejects a word unless it encodes a convex polyhedron and two nets under the chosen convention. On such an input it accepts precisely when a sequence of permitted moves joins the two nets.

The [syntax check](SyntaxCheck.lean) reads the record, writes it back in the prescribed binary format and compares the result with the original word. This checks the field lengths, the rational encodings and the lengths of the two masks. The [geometric checks](GeoChecks.lean) require a bounded solid with nonempty interior, a genuine facet for each plane, and exact lists of vertices, edges and incidences without duplicates. The uncut edges of the first proposed net must span the faces in a tree. This supplies the adjacency tree used in the [geometric representation](Blooming/Solid.lean). No separate tree or certificate of validity is supplied.

### Checking the vertices

Consider the intersection of the given half-spaces. For a point $p$ in the intersection, let $F(p)$ consist of the supporting planes through $p$. A listed point $v$ must belong to the intersection and be the only point in it lying on every plane in $F(v)$. This checks that $v$ is a vertex.

For every $p$ in the intersection, we require a listed vertex on all the planes in $F(p)$ whose first coordinate is at least that of $p$. We also require one whose first coordinate is at most that of $p$. We repeat the two tests for the other coordinates. These conditions bound the intersection by the coordinate ranges of the listed points. They also detect any missing vertex, since taking $p$ to be that vertex would force $p$ itself to be listed.

To see why a valid polyhedron passes, suppose $p$ is not a vertex. We can move a short distance in either direction along a line through $p$ while remaining on all the planes in $F(p)$ and in the polyhedron. Choose a direction in which the specified coordinate does not decrease and continue until we meet a new supporting plane. Repeating this step [leads to a vertex](GeoRay.lean). The same argument works with the inequality reversed.

These tests depend only on the signs of finitely many affine forms. Besides the supporting planes, we use the three coordinate planes translated through each listed vertex. To [sample every sign pattern](SampleSigns.lean), we eliminate one coordinate at a time. For fixed values of the other coordinates, each plane either gives a single threshold on the remaining line or imposes a condition independent of that coordinate. We retain the latter conditions and all pairwise comparisons of thresholds. Once we have sampled the lower-dimensional problem, we test each threshold, the intervals between consecutive distinct thresholds and the two outer intervals. This includes all equality cases. The [proof of the space bound](ValidationSamples.lean) allows the samples to be examined in succession.

### Laying out the faces

The edges are labeled. Each cut set is a spanning tree of the vertices of the polyhedron. Its complement, regarded as a set of adjacencies between faces, is a tree on the faces. Starting with any one face in the plane, we can therefore place the other faces successively, each across its uncut edge from a face already placed. This determines the drawing up to a plane isometry.

We consider two conventions for contact.

- In a **weak net**, the interiors of distinct faces are disjoint. Their boundaries may touch.
- In a **strict net**, two points coincide in the plane only if they are still joined on the cut surface. For example, several copies of a vertex belong to the same point if they are joined through a sequence of uncut edges at that vertex.

The [geometric definition](FlatSurface.lean) uses the positions of all points of the faces in the plane. The [contact test](FlatNet.lean) is proved equivalent to this definition. In the strict case it uses the [criterion for points joined across uncut edges](Blooming/Seams.lean).

## Why do two input formats occur in the proof?

The reduction first constructs a polyhedron with triangular faces. Its intermediate description lists the vertices and triangles. The triangles have rational areas, which can be recovered from their coordinates. The final construction has integer coordinates and integer areas. The general algorithm uses only the description by supporting planes and incidences given above.

The [conversion](UniformInput.lean) from the intermediate description takes polynomial time. On its image the original description can also be recovered in polynomial time. For each set of cuts, the two descriptions give the [same answer](FlatEquivalent.lean) to the question of whether it is a net, under either contact convention. They also give the same vertex incidences. Consequently the entire graph of nets and permitted moves is unchanged, including nets that do not represent legal orientations. This preserves [all path lengths and minimum distances](DistanceTransfer.lean).

## Which moves are allowed?

A move changes the set of cuts. We test the resulting drawing for validity. We do not require a continuous motion between the two drawings.

| Move | Edges that can be exchanged |
| --- | --- |
| Exchange | Any cut edge and any uncut edge, provided the result is a net. |
| Leaf pivot | The sole cut at a leaf and another edge incident to the same vertex. The result must again be a net. |
| Leaf pivot at a vertex of degree at most five | As above, with at most five edges of the polyhedron incident to that vertex. |

The last restriction concerns only the vertex at which the pivot is performed. Other vertices of the polyhedron may have arbitrarily high degree.

Combining the three choices of move with the two conventions for contact gives six decision problems. The [same reduction](NetCompleteness.lean) works for all six. Both given nets are strict. Whenever a transformation is possible in the reduction, it can be performed through strict nets by leaf pivots at vertices of degree at most five. Otherwise even unrestricted exchanges through weak nets cannot connect the two nets.

The *distance* between two nets is the minimum number of moves required to transform one into the other, or infinity if this is impossible. For each of the pairs in the distance theorems, the [proof of equality](Bridge/LeafDistance.lean) compares the two extreme rules for every possible bound on the number of moves. This also gives equality for the four intermediate rules. We make no such assertion for arbitrary pairs of nets.

## How the geometry restricts the cuts

The starting point is a convex polyhedron with a triangular face that we replace by a triangulated patch. Denote the corners of the triangle by $L$, $R$ and $C$. A chain of new vertices runs between the sides of the triangle. Each vertex of the chain is adjacent to both $L$ and $R$. Some consecutive pairs $P,Q$ have an additional vertex $Y$ joined to $L$, $P$ and $Q$.

Consider only the cuts inside this patch. The proof shows that in every weak net they connect each new vertex to exactly one of $L$ and $R$. The third corner $C$ cannot acquire any of the new vertices. Thus the cuts partition the new vertices into two classes.

Each vertex has a positive weight. Write $s$ for the sum of the weights of the vertices connected to $L$. The exterior of the patch imposes an upper bound on the weight connected to each corner. Since the total weight is fixed, this gives an interval

$$U-B ≤ s ≤ U.$$

Here $U$ includes a fixed contribution from vertices whose weights exceed $B$. The weights enter the coordinates of the construction. If either of the bounds fails, the development forces an overlap. Conversely, for the specific cut patterns used to carry out the simulation, we prove that all face pairs satisfy the strict contact rule.

A useful consequence is that in one exchange all vertices changing sides must go in the same direction. Indeed, restoring a cut inside the patch can break connections to only one of the two corners. Cutting an edge elsewhere cannot destroy any connection that survived. In particular, a vertex weighing $B$ can leave the left side only at $s=U$. Immediately afterwards $s=U-B$.

## How to read a Boolean assignment

For each Boolean variable there are two possible values. For **each value** we make one group $P,Q,Y$. The vertex $P$ weighs $B$, and $Q$ weighs slightly less. The difference between their weights depends on the value being represented.

Whenever $s=U$ along a transformation starting at a designated net, exactly one of $P,Q$ in each group belongs to the left side. The following two observations explain this part of the construction.

1. The vertices $Y$ have weight one. After subtracting the fixed contribution, the required sum and all other weights are multiples of an integer larger than the number of these vertices. Hence no $Y$ is on the left. Since $Y$ can reach $R$ only through $P$ or $Q$, these two cannot both be on the left.
2. The weights of $P$ and $Q$ are so large compared with the other variable contributions that omitting both would leave the sum short of $U$.

We choose the differences in weight by writing them in base 16. One digit for each variable requires exactly one of its two groups to have $P$ on the left. That group specifies the value of the variable. Other digits express the conditions on the variables.

For example, suppose at least one of three assertions has to be true. Give each true assertion a contribution of one in the corresponding digit, and require a total of three. Two additional vertices can contribute one unit each to this digit. With one, two or three true assertions we can reach the required total. With none we cannot. The entries in each digit are small enough that addition produces no carry to the next condition.

## Why ten exchanges?

A legal change of one variable interchanges the roles of $P$ and $Q$ in each of its two groups. In a designated net this takes three leaf pivots per group. We move the left member to the right, reattach $Y$ to it, and move the other member to the left. The two groups account for six pivots.

Some of the additional vertices used to meet the digit requirements must also change sides. In a constraint graph, an **OR vertex** has three incident edges of weight two. At least one must point inwards. An **AND vertex** has one incident edge of weight two and two of weight one. Either the heavier edge or both lighter edges must point inwards. We express this as two requirements, one for each lighter edge. Each requirement can also be met by the heavier edge.

An edge occurs in at most two requirements at each end. Reversing it therefore costs at most four additional pivots. We can increase this number by one without changing the legal orientations. For a Boolean variable $x$, add the requirement that at least one of $x,x,¬x$ be true. It is always satisfied, but changing $x$ changes the number of true entries by one, and one additional vertex must change sides. Repeating this operation as needed brings the number of additional pivots to four for every edge.

This gives a transformation of length ten for each reversal. The converse requires a count along an arbitrary transformation. Between consecutive readings of different orientations, the proof identifies six distinct cuts that must disappear in the two groups, and at least four further cuts for the digit requirements. Each exchange removes only one cut. This gives the matching lower bound, even when the intermediate nets use other cuts in the exterior.

The [simultaneous representation](GraphPairs.lean) uses one polyhedron with at most $62188+414m$ faces for all legal orientations of a nonempty graph with $m$ edges. Distinct orientations give distinct nets.

## Why two missing cuts?

A different choice of endpoints encodes the question of reversing a marked edge. We start and finish with the same orientation. Two auxiliary bits must go from 00 to 11, one bit at a time. The only allowable intermediate pair is 01, and it is available only while the marked edge is reversed.

This extra condition adds one exchange to the cost of reversing the marked edge. In Theorem 3 we put the condition on a separate bit, independent of the graph, and keep that bit fixed in all the designated nets. This is why every edge reversal in Theorem 3 costs exactly ten exchanges.

Let $d$ be the minimum number of reversals up to and including the first reversal of the marked edge. Reaching such an orientation and coming back costs at least $2d$ reversals, and retracing a shortest route attains this bound.

| Contribution | Exchanges |
| --- | ---: |
| The outward and return paths at ten exchanges per reversal | $20d$ |
| The extra condition on the marked edge, once in each direction | 2 |
| The two auxiliary bits, eight exchanges each | 16 |
| Changing the endpoint representations, five exchanges at each end | 10 |

In the two modified endpoints, the only difference is which of the two vertices $P$ for the second auxiliary bit is joined to $L$ and which is joined to $R$. Thus each net has just two cuts absent from the other. At each end, five cuts must disappear before the corresponding full assignment can be read. Five leaf pivots suffice. The [exact distance](Bridge/SizeGraph.lean) is therefore $20d+28$. If the marked edge can never be reversed, there is no transformation. The polyhedron in this construction has at most $\max(5038,1948+144m)$ triangular faces for a graph with $m$ edges.

## The long transformations in Theorem 2

Here the constraints are imposed on $n$ pairs of bits, initially all 00. A pair can change from 00 to 11 only through 01. While a pair is 01, its immediate predecessor, if any, must be 11 and all earlier pairs must be 00.

To see the effect, consider three pairs. Before we can change the last pair, we must reach 00, 11, 00. To get there, we first change the first pair to 11, then the second to 11, and then the first back to 00. Each change takes two single-bit moves. Two more moves on the last pair bring the total to eight.

In general it takes exactly $2^n$ single-bit moves to make the first bit of the last pair equal to one. The construction makes the cost of each such move $12n+9$ exchanges before the extra conditions on the marked bit. Counting the return trip and the same 28 additional exchanges gives the [exact minimum](Bridge/Quantitative.lean)

$$(24n+18)2^n+28.$$

The number of triangular faces is at most $62110+156n+72n(26n+7)$. Thus the distance is exponential in the number of pairs and grows faster than any polynomial in the number of faces.

[Research announcement](README.md) · [Verification instructions](VERIFY.md)
