import Bridge.EmitCertifiedDrift
import Bridge.LeafClear

namespace Bridge.Emit.Fixed.Tuning
open ConvexUnfolding MaskAdapter SingleCut Bridge.Forward Bridge.Forward.Mixed
open SectionI SectionI.PropW SectionC.DyadicBounds
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
variable (s : Tuning) (I : Input)

def WithCaps : Prop :=
  ∀ {M : Mesh} (b : s.Registered I M) a j, fits I.2 b a j →
    ∀ z : s.View I b a j, ACap z

variable (space : 2*Padded.count I.2.problem + 1397 ≤ s.L I)
    {M : Mesh} (b : s.Registered I M)
    (a : SingleCut.Column.Seats (Sum (Fin I.1) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.2.problem.cnf))
    (fit : fits I.2 b a j) (z : s.View I b a j)
include space fit

theorem port_clear : PortClear z := by
  intro i hi side
  exact Drawing.Apart.symm (z.cross (s.fine I) (canonical b a j) (s.exterior_room I)
    (s.cross_margins I space b a j fit z) (by omega) (by decide) side (by decide +kernel))

theorem mixed_conditions (qbig : 2000 ≤ s.q I) (caps : s.WithCaps I) :
    Protected z ∧ Leaves z := by
  have h := canonical b a j
  exact ⟨covered z (s.fine I) h qbig (s.mixed_room I)
      (s.port_clear I space b a j fit z) (caps b a j fit z),
    leaves z (s.fine I) h qbig (s.mixed_room I) (Fan.routed I.2 b a j)
      (s.exterior_room I) (s.cross_margins I space b a j fit z)⟩

end
end Bridge.Emit.Fixed.Tuning
