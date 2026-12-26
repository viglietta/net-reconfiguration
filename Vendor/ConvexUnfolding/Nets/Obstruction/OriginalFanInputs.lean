module

public import ConvexUnfolding.Nets.Obstruction.ActualRecordFans
public import ConvexUnfolding.Nets.Obstruction.ShortRecordFan
public import ConvexUnfolding.Nets.Obstruction.MarkedFan

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Complete fan-contact geometry for any valid route of the unchanged body
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.OriginalFanInputs

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib

theorem weak (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (M : List Bool)
    (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M))
    (X : Nat → Triangle Rat) (hu : TheoremT.Unfolding (CT.trIn (Labels.mesh x) M) X)
    (i j : Nat) (hi : i<CT.trF (Labels.mesh x) M) (hj : j<CT.trF (Labels.mesh x) M) (hij : i≠j)
    (hfan : FwdB2.FanT (Labels.mesh x) M i j) : InteriorsDisjoint (X i) (X j) := by
  let m := Labels.mesh x
  let r := traversal m M
  let q := originalLayout r X
  have hv := Labels.mesh_valid x src hx
  have hir : i<r.length := by simpa [r,CT.trF,CT.trIn] using hi
  have hjr : j<r.length := by simpa [r,CT.trF,CT.trIn] using hj
  have hU := AssemblyView.original_mask_unfolding m M hv hr X hu
  have ed := ShortRecordFan.edge_disjoint m M hv q hU
  have ans : InteriorsDisjoint (q (FwdB2.mfOf m M i)) (q (FwdB2.mfOf m M j)) := by
    by_cases h : Strong.PairClasses.Hinge m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j)
    · exact ed _ _ h
    · exact (ActualRecordFans.physical (Labels.data x) m (Labels.mesh_from_data x src hx) (PhysicalLinks.all x src hx)
        M hr i j hij hfan h q hU.1 hU.2.1 ed).1
  have ordered : InteriorsDisjoint (orderedLayout r q i) (orderedLayout r q j) :=
    (disjoint_permute _ _ _ _).mpr ans
  simpa only [q,ordered_original m M r hr X i hir,ordered_original m M r hr X j hjr] using ordered

theorem strong (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (M : List Bool)
    (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M))
    (q : Nat → Triangle Rat) (hgl : MaskGlued (Labels.mesh x) M q)
    (hdev : ∀f, f<(Labels.mesh x).faces.length → Develops (q f) (faceAt (Labels.mesh x) f).triangle)
    (hdis : PairwiseDisjoint (Labels.mesh x).faces.length q)
    (f g : Nat) (hf : f<(Labels.mesh x).faces.length) (hg : g<(Labels.mesh x).faces.length) (hfg : f≠g)
    (hv : Strong.PairClasses.VertexGlued (Labels.mesh x) M f g) :
    Strong.ClosedContact.ContactGlued (q f) (q g) (fun z => Strong.MeshGlue.meshGlueB (Labels.mesh x) M f g z.val) := by
  let m := Labels.mesh x
  let r := traversal m M
  have valid := Labels.mesh_valid x src hx
  obtain ⟨k,hk,_⟩ := hv.2
  let i := sourceToOrder r f
  let j := sourceToOrder r g
  have fan := FanGlue.fan_of_marked_corner m M valid hr f g hf hg k hk
  have ei : FwdB2.mfOf m M i=f := (hr.2.2.2.2.2.2.2.1 f hf).2
  have ej : FwdB2.mfOf m M j=g := (hr.2.2.2.2.2.2.2.1 g hg).2
  have hij : i≠j := fun e => hfg (ei.symm.trans ((congrArg (FwdB2.mfOf m M) e).trans ej))
  have nh : ¬Strong.PairClasses.Hinge m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) := by rw [ei,ej]; exact hv.1
  have ed (f g : Nat) (h : Strong.PairClasses.Hinge m M f g) : InteriorsDisjoint (q f) (q g) := by
    obtain ⟨z,hz,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
    · have edge := valid.2.2 z hz
      exact hdis _ _ edge.1 edge.2.1 edge.2.2.1
    · have edge := valid.2.2 z hz
      exact hdis _ _ edge.2.1 edge.1 edge.2.2.1.symm
  have ans := (ActualRecordFans.physical (Labels.data x) m (Labels.mesh_from_data x src hx) (PhysicalLinks.all x src hx)
    M hr i j hij fan nh q hgl hdev ed).2
  simpa only [ei,ej] using ans

end ConvexUnfolding.SectionJ.OriginalFanInputs

#print axioms ConvexUnfolding.SectionJ.OriginalFanInputs.weak
#print axioms ConvexUnfolding.SectionJ.OriginalFanInputs.strong
