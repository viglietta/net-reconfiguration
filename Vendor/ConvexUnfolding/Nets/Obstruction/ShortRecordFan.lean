module

public import ConvexUnfolding.Nets.Obstruction.ShortMeshFan
public import ConvexUnfolding.Nets.Obstruction.AssemblyView
public import ConvexUnfolding.Nets.Obstruction.WeakCandidate

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Two-hinge fan pairs before acceptance and in arbitrary strong layouts
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.ShortRecordFan

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.BinaryTarget

/-- Two actual retained hinges at the common spatial corner. -/
def TwoHinge (m : Mesh) (mask : List Bool) (f h : Nat) : Prop :=
  ∃g, g<m.faces.length ∧ f≠g ∧ g≠h ∧ PairClasses.Hinge m mask f g ∧ PairClasses.Hinge m mask g h ∧
    ∃i j k : Fin 3, MeshFanCorners.pt m f i=MeshFanCorners.pt m g j ∧
      MeshFanCorners.pt m g j=MeshFanCorners.pt m h k

theorem edge_disjoint (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (q : Nat → Triangle Rat) (hu : MaskUnfolding m mask q) (f g : Nat) (hed : PairClasses.Hinge m mask f g) :
    InteriorsDisjoint (q f) (q g) := by
  obtain ⟨ei,he,hb,hfg⟩ := hed
  let e := edgeAt m ei
  have valid := hm.2.2 ei he
  have gl := hu.1 ei he hb
  have dis : InteriorsDisjoint (q e.face0) (q e.face1) := by
    intro p ⟨hs,ht⟩
    have hs' := (hingeView_interior (q e.face0) e.left0 e.right0 valid.2.2.2.1 p).mpr hs
    have ht' := (hingeView_interior (q e.face1) e.left1 e.right1 valid.2.2.2.2.1 p).mpr ht
    change Interior (⟨corner (q e.face1) e.left1,corner (q e.face1) e.right1,
      corner (q e.face1) (remaining e.left1 e.right1)⟩ : Triangle Rat) p at ht'
    rw [←gl.1,←gl.2] at ht'
    exact CandidateGeometry.separated_shared_edge _ _ _ _ (hu.2.2 ei he hb) p ⟨hs',ht'⟩
  rcases hfg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact dis
  · exact fun p ⟨hg,hf⟩ => dis p ⟨hf,hg⟩

/-- This proof uses opposite sides only along retained edges. -/
theorem unfolding_contacts (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (mask : List Bool) (q : Nat → Triangle Rat) (hu : MaskUnfolding m mask q)
    (f h : Nat) (hf : f<m.faces.length) (hh : h<m.faces.length) (hfh : f≠h) (hshort : TwoHinge m mask f h) :
    InteriorsDisjoint (q f) (q h) ∧
      ClosedContact.ContactGlued (q f) (q h) (fun z => MeshGlue.meshGlueB m mask f h z.val) := by
  obtain ⟨g,hg,hfg,hgh,h1,h2,i,j,k,e1,e2⟩ := hshort
  have hv := (HullEdgeIncidence.meshFromData_decomposition data m hm).2.2.2
  exact ShortMeshFan.two_hinge_mesh_contact data m hm mask q hu.1 hu.2.1 f g h hf hg hh
    hfg hfh hgh h1 h2 i j k e1 e2 (edge_disjoint m mask hv q hu _ _ h1) (edge_disjoint m mask hv q hu _ _ h2)

/-- The strong universal quantifier's physical layout may be used directly. -/
theorem physical_contacts (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (mask : List Bool) (q : Nat → Triangle Rat) (hgl : MaskGlued m mask q)
    (hdev : ∀f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hw : PairwiseDisjoint m.faces.length q)
    (f h : Nat) (hf : f<m.faces.length) (hh : h<m.faces.length) (hfh : f≠h) (hshort : TwoHinge m mask f h) :
    ClosedContact.ContactGlued (q f) (q h) (fun z => MeshGlue.meshGlueB m mask f h z.val) := by
  obtain ⟨g,hg,hfg,hgh,h1,h2,i,j,k,e1,e2⟩ := hshort
  exact (ShortMeshFan.two_hinge_mesh_contact data m hm mask q hgl hdev f g h hf hg hh hfg hfh hgh
    h1 h2 i j k e1 e2 (hw f g hf hg hfg) (hw g h hg hh hgh)).2

theorem record_disjoint (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (mask : List Bool) (hr : RouteValid m mask (traversal m mask)) (X : Nat → Triangle Rat)
    (hu : Unfolding (CT.trIn m mask) X) (i j : Nat) (hi : i<CT.trF m mask) (hj : j<CT.trF m mask)
    (hij : i≠j) (hshort : TwoHinge m mask (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j)) :
    InteriorsDisjoint (X i) (X j) := by
  let r := traversal m mask
  let q := originalLayout r X
  have hir : i<r.length := by simpa [r,CT.trF,CT.trIn] using hi
  have hjr : j<r.length := by simpa [r,CT.trF,CT.trIn] using hj
  have hv := (HullEdgeIncidence.meshFromData_decomposition data m hm).2.2.2
  have hU := AssemblyView.original_mask_unfolding m mask hv hr X hu
  have hf := (hr.2.2.2.2.2.2.1 i hir).1
  have hg := (hr.2.2.2.2.2.2.1 j hjr).1
  have sep : FwdB2.mfOf m mask i≠FwdB2.mfOf m mask j := fun he => hij (route_source_injective m mask r hr i j hir hjr he)
  have hd := (unfolding_contacts data m hm mask q hU _ _ hf hg sep hshort).1
  have ordered : InteriorsDisjoint (orderedLayout r q i) (orderedLayout r q j) := (disjoint_permute _ _ _ _).mpr hd
  simpa only [q,ordered_original m mask r hr X i hir,ordered_original m mask r hr X j hjr] using ordered

end ConvexUnfolding.SectionJ.ShortRecordFan

#print axioms ConvexUnfolding.SectionJ.ShortRecordFan.record_disjoint
#print axioms ConvexUnfolding.SectionJ.ShortRecordFan.physical_contacts
