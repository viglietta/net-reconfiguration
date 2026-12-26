module

public import ConvexUnfolding.Nets.Labels.Layout
public import ConvexUnfolding.Nets.Fibers.Retain
public import ConvexUnfolding.Nets.PropW.BodyView
public import ConvexUnfolding.Input.MeshValidationComplete

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Inverse vertex labels and exact labels of stored edge endpoints

For every successful `meshFromData`, the point table is duplicate-free and its
index lookup recovers each in-range vertex label. The two stored corners of an
edge recover exactly its sorted edge label. These are consequences of the
unchanged parser and mesh constructor, with no new geometric premise.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

/-- Inverse of the literal vertex table, on points in that table. -/
def labelOfData (d : Data) (p : RationalArea.Q3) : Nat := (points d).idxOf p

theorem points_nodup (d : Data) (m : Mesh) (hm : meshFromData d = some m) :
    (points d).Nodup := by
  obtain ⟨hhull, _, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
  exact (HullVertices.hullFacets_input_checks _ _ hhull).1.2

theorem label_of_point (d : Data) (m : Mesh) (hm : meshFromData d = some m)
    (v : Nat) (hv : v < (points d).length) :
    labelOfData d (pointAt (points d) v) = v := by
  change (points d).idxOf ((points d).getD v ⟨0,0,0⟩) = v
  rw [getD_lt _ hv]
  exact List.Nodup.idxOf_getElem (points_nodup d m hm) v hv

theorem face_triangle (d : Data) (m : Mesh) (hm : meshFromData d = some m)
    (f : Nat) (hf : f < m.faces.length) :
    (faceAt m f).triangle =
      HullEdgeIncidence.labelTriangle (points d) ((faceLabels d).getD f ⟨0,0,0⟩) := by
  obtain ⟨_, hfaces, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
  have hf' : f < d.faces.length := by
    rw [hfaces, List.length_map] at hf
    exact hf
  have he : m = (⟨d.faces.map (spatialFace (points d)), m.edges⟩ : Mesh) :=
    congrArg (fun fs => (⟨fs, m.edges⟩ : Mesh)) hfaces
  rw [he]
  exact MeshValidationComplete.mapped_face_triangle d _ f hf'

/-- The inverse point labels of an edge's stored corners are its literal sorted label. -/
theorem edge_ends_label (d : Data) (m : Mesh) (hm : meshFromData d = some m)
    (p : Nat) (hp : p < m.edges.length) :
    Fib.RT.edgeEnds (labelOfData d) m p = (edgeLabels (faceLabels d)).getD p (0,0) := by
  obtain ⟨hhull, _, hmap, hval⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
  have hlen := mapPartial_length _ _ _ hmap
  have hp' : p < (edgeLabels (faceLabels d)).length := by omega
  let e := (edgeLabels (faceLabels d)).getD p (0,0)
  have he : e ∈ edgeLabels (faceLabels d) := by
    exact CanB.getD_mem_of_lt _ _ _ hp'
  have hbounds := HullEdgeIncidence.edgeLabels_bounds _ _ hhull e he
  have hmake : makeEdge (faceLabels d) e = some (edgeAt m p) :=
    HullEdgeIncidence.mapPartial_index _ _ _ (0,0) defaultEdge hmap p hp'
  obtain ⟨_, _, _, ha, hb, _, _⟩ :=
    HullEdgeIncidence.makeEdge_endpoint_geometry (points d) _ _ _ hmake
  have hf0 : (edgeAt m p).face0 < m.faces.length := (hval.2.2 p hp).1
  unfold Fib.RT.edgeEnds
  rw [face_triangle d m hm _ hf0, ha, hb,
    label_of_point d m hm e.1 (by omega), label_of_point d m hm e.2 hbounds.2]

end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.points_nodup
#print axioms ConvexUnfolding.SectionJ.Labels.label_of_point
#print axioms ConvexUnfolding.SectionJ.Labels.face_triangle
#print axioms ConvexUnfolding.SectionJ.Labels.edge_ends_label
