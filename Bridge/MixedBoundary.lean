import Bridge.EmitDrawing
import Bridge.EmitPorts
import ConvexUnfolding.Nets.TheoremT.MixedBoundaryCases

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

def cap (flags : List Bool) (a : Nat) : Bridge.Column.Triangle :=
  if a = 0 then (2,0,3) else if a = 1 then (1,2,3) else (0,1,(Bridge.Column.build flags).last)

def protectedPair (a j : Nat) : Prop :=
  hasBoundary a j 0 = true ∨
    (a < 2 ∧ hasBoundary a j (2-a) = true ∧ hasBoundary (1-a) j 0 = true) ∨
    (a = 0 ∧ j = 139) ∨ (a = 1 ∧ (j = 141 ∨ j = 285 ∨ j = 286))

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

def Protected : Prop :=
  ∀ a j, (a = 0 ∨ a = 1 ∨ a = 4) → j < 561 → protectedPair a j →
    let i := RegisteredPatch.num D id (cap (Sequence.flags I.problem) a)
    Strong.PairClasses.Unglued M mask i (reg.join.face j) →
    Drawing.Apart (z.actual i) (z.actual (reg.join.face j))

end
end Bridge.Forward.Mixed
