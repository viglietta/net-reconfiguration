import HullTreeDual
import RouteExist

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

theorem layout_exists (x : Input) : ∃ b : x.Cut, ∃ p, Mesh.Layout x.form b p :=
  Mesh.layout_exists x.form x.dual_connected

end
end NetSpace.Triangle.Input
