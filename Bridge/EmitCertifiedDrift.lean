import Bridge.ClearancePlan
import Bridge.EmitDrift

namespace Bridge.Emit.Fixed.Tuning
open ConvexUnfolding MaskAdapter SectionI SectionI.PropW SectionI.ReliefSelection
open SingleCut Chain.Cuts Bridge.Forward
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 16000

theorem cross_drift (s : Tuning) (I : Input) : s.CrossDrift I := by
  intro M b a j _ z
  exact drift z (s.fine I) _

theorem cross_margins (s : Tuning) (I : Input)
    (space : 2*Padded.count I.2.problem + 1397 ≤ s.L I)
    {M : Mesh} (b : s.Registered I M) a j (fit : fits I.2 b a j)
    (z : s.View I b a j) :
    Margins z.localSpeed (SectionC.DyadicBounds.radius (protection (Padded.count I.2.problem))) :=
  drift_margins I.2 b a j fit (s.fine I).two space (top_window I)
    (cross_drift s I b a j fit z)

end
end Bridge.Emit.Fixed.Tuning
