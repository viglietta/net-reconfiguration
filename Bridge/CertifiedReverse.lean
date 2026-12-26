import Bridge.ChainReverse
import Bridge.ForwardContacts

namespace Bridge.Emit.Fixed.Tuning
open ConvexUnfolding MaskAdapter SingleCut Chain.Cuts GuardErrors
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
variable (s : Tuning) (I : Input)

theorem reverse : s.Reverse I := by
  intro M b
  have pts := s.positions I (s.movingArea I) (s.fixedArea I)
  apply Chain.Cuts.windows I.2 b (s.fine I) ((s.metric I).close pts)
  unfold FanPath.capBits
  rw [frameBits,Concrete.face_count I.2 b]
  exact Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) (s.windows I)

theorem of_drawings (drawings : ∀ G : NCLGraph.Graph, s.Forward ⟨_,G.I⟩) :
    Assembled.PointConstruction :=
  s.of_developments (fun _ => s.reverse _) drawings

end
end Bridge.Emit.Fixed.Tuning
