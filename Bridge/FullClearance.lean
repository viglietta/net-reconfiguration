import Bridge.PortSchedule
import Bridge.MixedComplete

namespace Bridge.Emit.Fixed
open SingleCut Bridge.Forward ConvexUnfolding MaskAdapter
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

theorem Tuning.mixed_clear (s : Tuning) (I : Input)
    (space : 2*Padded.count I.2.problem + 1397 ≤ s.L I)
    (qbig : 2000 ≤ s.q I) (caps : s.WithCaps I) : s.ForwardMixed I := by
  intro M b a j fit z
  obtain ⟨protect,leaves⟩ := s.mixed_conditions I space b a j fit z qbig caps
  exact Mixed.complete z (s.fine I) (canonical b a j) qbig (s.mixed_room I)
    (Fan.routed I.2 b a j) protect leaves

theorem standard_room (I : Input) :
    2*Padded.count I.2.problem + 3500 ≤ standard.f I := by
  have h := standard.windows I
  have hA := standard.apexA I
  unfold Tuning.width GuardBudget.bits GuardErrors.precision N at h
  unfold Tuning.p at hA
  omega

theorem open_of_within (I : Input) (same : standard.SameExterior I)
    (caps : standard.WithCaps I) : standard.Forward I :=
  standard.forward_of_exterior I
    (standard.mixed_clear I (standard_space I) (standard_q I) caps)
    (standard.clear I (standard_space I) same (standard.cross_drift I))

end
end Bridge.Emit.Fixed
