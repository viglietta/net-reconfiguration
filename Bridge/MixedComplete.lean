import Bridge.MixedUpper
import Bridge.MixedLower

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
open Fan Fan.Root Chain Chain.Cuts.FanPath
open CanonicalTreeUnfolding ConnectedDevelopment SectionI.Strong
open GuardErrors MeshGlue

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

theorem complete {L : Nat} (fine : Precision I.problem p q L) (ready : Canonical reg mask)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f)
    (routing : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    (protect : Protected z) (leaves : Leaves z) : z.Mixed :=
  all z fine ready qbig fbig protect (top_rows z fine ready qbig fbig routing)
    (bottom_rows z fine ready qbig fbig routing protect) leaves

end
end Bridge.Forward.Mixed
