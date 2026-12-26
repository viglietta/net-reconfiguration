import Bridge.FullClearance
import Bridge.WithinResult

namespace Bridge.Emit.Fixed
open SingleCut Bridge.Forward
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

theorem within_all (I : Input) : standard.SameExterior I ∧ standard.WithCaps I := by
  have big : 2*Padded.count I.2.problem + 2000 ≤ standard.L I := by
    rw [standard_L, N]
    exact Nat.le_refl _
  constructor
  · intro M b a j _ z
    exact (Within.both z (standard.fine I) big (standard_room I)).1
  · intro M b a j _ z
    exact (Within.both z (standard.fine I) big (standard_room I)).2

theorem drawing (I : Input) : standard.Forward I :=
  open_of_within I (within_all I).1 (within_all I).2

end
end Bridge.Emit.Fixed
