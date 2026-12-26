import Bridge.DrawingMarked
import Bridge.GuardReady
import ConvexUnfolding.Nets.Obstruction.OriginalFanInputs
import ConvexUnfolding.Nets.Obstruction.VertexPairs

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Drawing
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate
open SectionI SectionI.Strong SectionI.TheoremT SectionI.Fib SectionI.Fib.CT
open SectionJ
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 15000

variable {D : BinaryTarget.Data} {M : Mesh} {mask fs : List Bool}
  {X q : Nat → Triangle Rat} (reg : RegisteredPatch.Body D M fs id)

include reg in
theorem links (v : Nat) (hv : v < (BinaryTarget.points D).length) :
    ∃ cyc, Val.LinkCycle (BinaryTarget.faceLabels D) v cyc := by
  obtain ⟨cyc,len,nd,off,around⟩ := HullLinks.cycles fs v (GuardReady.length_bound reg v hv)
  exact ⟨cyc,len,nd,off,fun i hi => reg.labels.symm.subset (around i hi)⟩

private theorem proper {f : Nat} (valid : MeshValid M) (hu : MaskUnfolding M mask q)
    (hf : f < M.faces.length) : Nondegenerate (q f) :=
  HingeContact.develop_nondegenerate M valid _ _ hf (hu.2.1 f hf)

include reg in
theorem hinge (hu : MaskUnfolding M mask q) (f g : Nat)
    (h : PairClasses.Hinge M mask f g) :
    Opening.PairTest (q f) (q g) (fun k => MeshGlue.meshGlueB M mask f g k.val) := by
  have valid := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  have tw := BodyFacets.noTwin_of_mesh D M reg.mesh
  have dis := ShortRecordFan.edge_disjoint M mask valid q hu f g h
  obtain ⟨i,hi,hb,faces⟩ := h
  obtain ⟨hf,hg,_,ab,cd,_,_⟩ := valid.2.2 i hi
  obtain ⟨ac,bd⟩ := hu.1 i hi hb
  rcases faces with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have mark := GluedPart.glue_hinge0 M mask valid tw i hi hb
    exact double ab cd ((mark _).mpr (.inl rfl)) ((mark _).mpr (.inr rfl)) ac bd
      (proper valid hu hf) (proper valid hu hg) dis
  · have mark := GluedPart.glue_hinge1 M mask valid tw i hi hb
    exact double cd ab ((mark _).mpr (.inl rfl)) ((mark _).mpr (.inr rfl)) ac.symm bd.symm
      (proper valid hu hg) (proper valid hu hf) dis

include reg in
theorem fan (route : RouteValid M mask (traversal M mask))
    (hu : MaskUnfolding M mask q) (f g : Nat)
    (hf : f < M.faces.length) (hg : g < M.faces.length) (ne : f ≠ g)
    (h : PairClasses.VertexGlued M mask f g) :
    Opening.PairTest (q f) (q g) (fun k => MeshGlue.meshGlueB M mask f g k.val) := by
  have valid := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  obtain ⟨k,mark,unique⟩ := h.2
  obtain ⟨r,hr,idn⟩ := (GluedPart.meshGlueB_iff M mask valid f g k.val hf hg k.isLt).mp mark
  let l : Fin 3 := ⟨r,hr⟩
  have eq : corner (q f) k = corner (q g) l := by
    have eq := VertexRays.identified_developed M mask q hu.1 idn
    change corner (q f) (MeshGlue.fin3 k.val) = corner (q g) (MeshGlue.fin3 l.val) at eq
    simpa only [MeshGlue.fin3_val] using eq
  apply single (proper valid hu hf) (proper valid hu hg) mark unique eq
  let i := sourceToOrder (traversal M mask) f
  let j := sourceToOrder (traversal M mask) g
  have ei : FwdB2.mfOf M mask i = f := (route.2.2.2.2.2.2.2.1 f hf).2
  have ej : FwdB2.mfOf M mask j = g := (route.2.2.2.2.2.2.2.1 g hg).2
  have ij : i ≠ j := fun e => ne (ei.symm.trans ((congrArg (FwdB2.mfOf M mask) e).trans ej))
  have nh : ¬ PairClasses.Hinge M mask (FwdB2.mfOf M mask i) (FwdB2.mfOf M mask j) := by
    rw [ei,ej]; exact h.1
  have chain := FanGlue.fan_of_marked_corner M mask valid route f g hf hg k mark
  have done := (ActualRecordFans.physical D M reg.mesh (links reg)
    mask route i j ij chain nh q hu.1 hu.2.1 (ShortRecordFan.edge_disjoint M mask valid q hu)).2
  simpa only [ei,ej] using done

include reg in
theorem draw (route : RouteValid M mask (traversal M mask)) (actual : Unfolding (trIn M mask) X)
    (axis : Axes M mask X) : Assembled.Drawing M mask := by
  have valid := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  have hu := AssemblyView.original_mask_unfolding M mask valid route X actual
  refine ⟨_,hu.1,hu.2.1,?_⟩
  intro f g hf hg ne
  rcases PairClasses.classify M mask _ valid route (BodyFacets.edgeTwo_of_mesh D M reg.mesh)
      (BodyCorners.cornersDistinct_of_valid M valid) f g hf hg ne with joined|corner|free
  · exact hinge reg hu f g joined
  · exact fan reg route hu f g hf hg ne corner
  · exact (axis f g hf hg ne free).pair _

end
end Bridge.Drawing
