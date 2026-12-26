import Bridge.EmitHinges
import ConvexUnfolding.Nets.Canonical.Parts

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
open SectionI SectionI.Ext SectionI.TheoremT SectionI.Fib SectionI.Fib.FwdA
open SectionJ.Registered SectionJ.TheoremT SectionJ.TheoremT.SourcePhase SectionJ.Development
open SectionH.CountingExterior.ExteriorMesh SectionH.CountingExterior.ExteriorDecode
open SingleCut Chain.Cuts

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 750000
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
open SectionI.ExteriorTest.LabelStable SectionI.ExteriorTest.DecodePython
open SectionJ.Canonical

theorem same_side (h : Nat × Nat × (Nat × Nat)) (m : h ∈ joints) :
    CanB.bList.contains h.1 = CanB.bList.contains h.2.1 := by
  obtain ⟨hx,hy⟩ := selectedHinges_faces _ _ _ _ m
  have hmem : (h.1,h.2.1) ∈ selEdges 1 CanB.e0 allV :=
    (selectedHinges_perm _ _ atlas).mem_iff.mp (List.mem_map_of_mem m)
  have s := sel_in CanB.e0 allV allV_lt
  have hlabels := labels_stable 1797 (selEdges 1 CanB.e0 allV)
    (fun p hp => ⟨(s p hp).1,(s p hp).2.1⟩)
  rw [CanB.DecodeData.tp_all.1] at hlabels
  have lab := stable_adj hlabels h.1 h.2.1 (.inl hmem)
  rw [CanB.lab_lk _ CanB.shape_all.1 CanB.shape_all.2 _ hx,
      CanB.lab_lk _ CanB.shape_all.1 CanB.shape_all.2 _ hy] at lab
  rw [all_b_contains _ hx,all_b_contains _ hy,lab]

theorem bridge_side (c : Nat) (hc : c < 3) :
    CanB.bList.contains (bridgeFace c) = decide (c = 0) := by
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> decide +kernel

end
end Bridge.Forward
