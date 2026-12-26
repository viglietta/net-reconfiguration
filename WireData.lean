import HardTriangle
import MeshData

namespace NetSpace.Triangle.Input
open ConvexUnfolding BinaryTarget RationalArea

def point (v : Q3) : Bloom.Target.PointQ := (v.x,v.y,v.z)

def tuple (v : Q3) : Bloom.Search.Binary.Tuple := ![v.x,v.y,v.z]

def out (vs : List Q3) (f : FacetLabel) : Q3 :=
  if (signs vs f).all (fun s => decide (s ≤ 0)) then normal vs f
  else ⟨-(normal vs f).x, -(normal vs f).y, -(normal vs f).z⟩

def support (vs : List Q3) (f : FacetLabel) :=
  (tuple (out vs f), dot3 (out vs f) (pointAt vs f.a))

abbrev n (x : Input) := x.mesh.faces.length - 1

theorem face_count (x : Input) : x.n + 1 = x.mesh.faces.length :=
  Nat.sub_add_cancel (meshFromData_valid _ _ x.good).1

theorem facets_length (x : Input) : (faceLabels x.data).length = x.n + 1 := by
  rw [x.face_count, (meshFromData_bounds _ _ x.good).1, faceLabels, List.length_map]

def facet (x : Input) (f : Fin (x.n + 1)) :=
  (faceLabels x.data).getD f.val ⟨0,0,0⟩

theorem facet_at (x : Input) (f : Fin (x.n + 1)) :
    (faceLabels x.data)[f.val]? = some (x.facet f) := by
  have h : f.val < (faceLabels x.data).length := x.facets_length.symm ▸ f.isLt
  simp [facet,List.getD,h]

theorem edge_ok (x : Input) (i : Fin x.mesh.edges.length) :
    MaskAdapter.EdgeValid x.mesh x.mesh.edges[i.val] := by
  have h := (meshFromData_valid _ _ x.good).2.2 _ i.isLt
  rw [MaskAdapter.edgeAt, ← List.getElem_eq_getD (h := i.isLt)] at h
  exact h

def form (x : Input) : Mesh.Data x.n x.mesh.edges.length where
  vertices := (points x.data).map point
  planes := fun f => support (points x.data) (x.facet f)
  left := fun i => ⟨x.mesh.edges[i.val].face0, by rw [x.face_count]; exact (x.edge_ok i).1⟩
  right := fun i => ⟨x.mesh.edges[i.val].face1, by rw [x.face_count]; exact (x.edge_ok i).2.1⟩
  pin := fun i => tuple (pointAt (points x.data) (x.label i).1)
  u := fun i => (x.label i).1
  v := fun i => (x.label i).2

end NetSpace.Triangle.Input
