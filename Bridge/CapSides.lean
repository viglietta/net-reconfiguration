import Bridge.MixedDistance

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

def ACap : Prop :=
  ∀ a, a < 2 → ∀ j, j < 1797 → CanB.bList.contains j = false →
    Split reg mask (cap (Sequence.flags I.problem) a) j → Paid z (cap (Sequence.flags I.problem) a) j

theorem a_side {a j : Nat} (ha : a < 2) (p : protectedPair a j) : CanB.bList.contains j = false := by
  have f : boundaryWitnesses.all (fun r => decide (r.1 < 2 → CanB.bList.contains r.2.1 = false)) =
      true := by decide +kernel
  have plan {b k : Nat} (m : b < 2) (h : hasBoundary b j k = true) : CanB.bList.contains j = false := by
    obtain ⟨v,_,inb⟩ := List.any_eq_true.mp h
    exact of_decide_eq_true (List.all_eq_true.mp f (b,j,k,v) (List.contains_iff_mem.mp inb)) m
  rcases p with d|⟨_,d,_⟩|⟨_,rfl⟩|⟨_,rfl|rfl|rfl⟩
  · exact plan ha d
  · exact plan ha d
  all_goals decide +kernel

theorem b_side {j : Nat} (p : protectedPair 4 j) :
    j = 1 ∨ j = 140 ∨ j = 145 ∨
    CanB.bList.contains j = false ∧ hasBoundary 4 j 0 = true := by
  have f : boundaryWitnesses.all (fun r => decide (r.1 = 4 →
      r.2.1 = 1 ∨ r.2.1 = 140 ∨ r.2.1 = 145 ∨ CanB.bList.contains r.2.1 = false)) =
      true := by decide +kernel
  have h : hasBoundary 4 j 0 = true := by unfold protectedPair at p; grind only
  obtain ⟨v,_,inb⟩ := List.any_eq_true.mp h
  have t := of_decide_eq_true (List.all_eq_true.mp f (4,j,0,v) (List.contains_iff_mem.mp inb)) rfl
  grind only

end
end Bridge.Forward.Mixed
