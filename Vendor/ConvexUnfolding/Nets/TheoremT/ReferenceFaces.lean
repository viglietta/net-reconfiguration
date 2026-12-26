module

public import ConvexUnfolding.Nets.TheoremT.ActualFullReference
public import ConvexUnfolding.Nets.Labels.LabelId

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact full-body and exterior face indices in the checker records
The map composes the unchanged full-face index, sorted actual-face index,
and checked traversal inverse. Its corner order composes the actual sorting
and traversal permutations. Reference positions and heights follow literally
from those shared labels, without a field or row-correctness premise.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface

noncomputable section

theorem full_face_tree_lt (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (f : Nat) (hf : f<Ext.nFaces (srcN x)) :
    Labels.faceInTree x mask f < (Labels.recordInput x mask).length := by
  have hb := PropW.BodyView.body_faces Ext.coeffHeight x src hx (Labels.mesh x)
    (Labels.mesh_from_data x src hx)
  have ha : Ext.actIdx (srcN x) f<(Labels.mesh x).faces.length := by
    rw [hb.1]
    exact PropW.BodyView.actIdx_lt _ _ hf
  have h := (hr.2.2.2.2.2.2.2.1 _ ha).1
  simpa only [Labels.faceInTree,Labels.recordInput,records_length] using h

theorem full_face_tree_injective (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (f g : Nat) (hf : f<Ext.nFaces (srcN x)) (hg : g<Ext.nFaces (srcN x))
    (he : Labels.faceInTree x mask f=Labels.faceInTree x mask g) : f=g := by
  have hb := PropW.BodyView.body_faces Ext.coeffHeight x src hx (Labels.mesh x)
    (Labels.mesh_from_data x src hx)
  apply hb.2.1 f g hf hg
  exact route_inverse_injective _ _ _ hr _ _
    (by rw [hb.1]; exact PropW.BodyView.actIdx_lt _ _ hf)
    (by rw [hb.1]; exact PropW.BodyView.actIdx_lt _ _ hg) he

/-- Every full reference face has one literal corner permutation in its checker record. -/
theorem full_face_record_order (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (f : Nat) (hf : f<Ext.nFaces (srcN x)) :
    ∃ p : Order, ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) k=Labels.labelAt (CanB.FF (srcN x) f) (p.index k) := by
  have hb := PropW.BodyView.body_faces Ext.coeffHeight x src hx (Labels.mesh x)
    (Labels.mesh_from_data x src hx)
  have ha : Ext.actIdx (srcN x) f<(Labels.mesh x).faces.length := by
    rw [hb.1]
    exact PropW.BodyView.actIdx_lt _ _ hf
  let v := visitAt (traversal (Labels.mesh x) mask) (Labels.faceInTree x mask f)
  have hv : v.source=Ext.actIdx (srcN x) f := (hr.2.2.2.2.2.2.2.1 _ ha).2
  obtain ⟨p,hp⟩ := Labels.sort_order (CanB.FF (srcN x) f)
  refine ⟨Labels.composeOrder p v.order,?_⟩
  intro k
  change Strong.BodyFacets.labAt ((faceLabels (Labels.data x)).getD v.source ⟨0,0,0⟩) (v.order.index k)=_
  rw [hv,hb.2.2.2 f hf,← Ext.sortLabel_eq,Labels.composeOrder_index]
  exact hp (v.order.index k)

/-- Exterior-local face `q` follows the `2N+1` source faces in the full list. -/
theorem full_face_exterior (N q : Nat) :
    CanB.FF N (q+(2*N+1))=(extFaces N).getD q (0,0,0) := by
  unfold CanB.FF fullFaces
  rw [CanB.getD_append_right' _ _ _ _ (by rw [srcFaces_length]; omega),srcFaces_length]
  congr 1
  omega

def exteriorTreeFace (x mask : W) (q : Nat) : Nat :=
  Labels.faceInTree x mask (q+(2*srcN x+1))

theorem exterior_tree_lt (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (q : Nat) (hq : q<1797) : exteriorTreeFace x mask q<(Labels.recordInput x mask).length :=
  full_face_tree_lt x src hx mask hr _ (by unfold Ext.nFaces; omega)

theorem exterior_tree_injective (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (f g : Nat) (hf : f<1797) (hg : g<1797)
    (he : exteriorTreeFace x mask f=exteriorTreeFace x mask g) : f=g := by
  have hh := full_face_tree_injective x src hx mask hr (f+(2*srcN x+1)) (g+(2*srcN x+1))
    (by unfold Ext.nFaces; omega) (by unfold Ext.nFaces; omega) he
  omega

/-- Actual exterior record labels, reference positions, and heights have the same order. -/
theorem exterior_record_reference (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (q : Nat) (hq : q<1797) :
    ∃ p : Order, ∀ k : Fin 3,
      Labels.recordLabel x mask (exteriorTreeFace x mask q) k=
        Labels.labelAt ((extFaces (srcN x)).getD q (0,0,0)) (p.index k) ∧
      Labels.recordPoint x o mask (exteriorTreeFace x mask q) k=
        Ext.refP o (Labels.labelAt ((extFaces (srcN x)).getD q (0,0,0)) (p.index k)) ∧
      Labels.recordHeight x o mask (exteriorTreeFace x mask q) k=
        Ext.refH o (Labels.labelAt ((extFaces (srcN x)).getD q (0,0,0)) (p.index k)) := by
  obtain ⟨p,hp⟩ := full_face_record_order x src hx mask hr (q+(2*srcN x+1))
    (by unfold Ext.nFaces; omega)
  rw [full_face_exterior] at hp
  refine ⟨p,fun k => ⟨hp k,?_,?_⟩⟩
  · change Ext.refP o (Labels.recordLabel x mask (exteriorTreeFace x mask q) k)=_
    exact congrArg (Ext.refP o) (hp k)
  · change Ext.refH o (Labels.recordLabel x mask (exteriorTreeFace x mask q) k)=_
    exact congrArg (Ext.refH o) (hp k)

#print axioms full_face_record_order
#print axioms exterior_record_reference
end
end ConvexUnfolding.SectionJ.TheoremT
