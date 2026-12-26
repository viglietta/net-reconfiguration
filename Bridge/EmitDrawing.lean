import Bridge.CertifiedSolid
import Bridge.EmitDrawCases
import Bridge.DrawingFull

namespace Bridge.Emit.Fixed.Tuning
open ConvexUnfolding MaskAdapter SingleCut Bridge.Forward
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 700000
variable (s : Tuning) (I : Input)

abbrev View {M : Mesh} (b : s.Registered I M)
    (a : SingleCut.Column.Seats (Sum (Fin I.1) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.2.problem.cnf)) :=
  Scene I.2 b (s.p I) (s.q I) (s.H I) (s.C I) (s.A I) (s.k I) (s.f I)
    (Forward.hinges I.2 b a j)

theorem view {M : Mesh} (b : s.Registered I M)
    (a : SingleCut.Column.Seats (Sum (Fin I.1) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.2.problem.cnf)) :
    Nonempty (s.View I b a j) := by
  have pts := s.positions I (s.movingArea I) (s.fixedArea I)
  have enough := (s.bounds I).root
  rw [← Concrete.face_count I.2 b] at enough
  exact scene I.2 b (s.fine I) (Concrete.base pts) ((s.metric I).close pts) enough a j

def ForwardPatch : Prop :=
  ∀ {M : Mesh} (b : s.Registered I M) a j, fits I.2 b a j →
    ∀ z : s.View I b a j, z.Patch

def ForwardMixed : Prop :=
  ∀ {M : Mesh} (b : s.Registered I M) a j, fits I.2 b a j →
    ∀ z : s.View I b a j, z.Mixed

def ForwardExterior : Prop :=
  ∀ {M : Mesh} (b : s.Registered I M) a j, fits I.2 b a j →
    ∀ z : s.View I b a j, z.Exterior

theorem of_axes (patch : s.ForwardPatch I) (mixed : s.ForwardMixed I)
    (ext : s.ForwardExterior I) : s.Forward I := by
  intro M b
  dsimp only
  intro a j fit
  obtain ⟨z⟩ := s.view I b a j
  exact Drawing.draw b z.route z.frame.actual
    (z.axes (patch b a j fit z) (mixed b a j fit z) (ext b a j fit z))

end
end Bridge.Emit.Fixed.Tuning
