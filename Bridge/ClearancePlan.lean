import Bridge.CertifiedPatch
import Bridge.EmitCross

namespace Bridge.Emit.Fixed
open ConvexUnfolding MaskAdapter SectionI SectionI.PropW SectionI.ReliefSelection
open SingleCut Chain.Cuts Bridge.Forward
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

def requested : Unary (fun i => 2*N i + 2000) :=
  (Unary.times 2 Unary.count).add (Unary.known 2000)

def standard : Tuning := tuning requested.poly (Unary.known 0).poly

theorem standard_L (I : Input) : standard.L I = 2*N I + 2000 := requested.spec I
theorem standard_H (I : Input) : standard.H I = 0 := (Unary.known 0).spec I

theorem standard_q (I : Input) : 2000 ≤ standard.q I := by
  rw [Tuning.q,standard_L]
  omega

theorem standard_space (I : Input) : 2*Padded.count I.2.problem + 1397 ≤ standard.L I := by
  rw [standard_L,N]
  omega

theorem top_window (I : Input) : WWindow (Padded.T I.2.problem) (3*nu) := by
  have den : 0 < (Padded.T I.2.problem : Rat) :=
    Rat.natCast_pos.mpr (LoadScale.positive _ _ _)
  have pos : 0 < nu := SectionC.DyadicBounds.radius_pos 600
  have nonneg : 0 ≤ eta (Padded.T I.2.problem) :=
    by
      unfold eta
      rw [Rat.div_def,← Rat.one_mul (64*(Padded.T I.2.problem:Rat))⁻¹,← Rat.div_def]
      exact Rat.le_of_lt (Rat.mul_pos pos (SectionC.CircuitBounds.inverse_positive _
        (Rat.mul_pos (by decide) den)))
  exact ⟨by grind only,Rat.le_refl⟩

namespace Tuning
variable (s : Tuning) (I : Input)

theorem exterior_room : protection (Padded.count I.2.problem) ≤
    fractionBits (Padded.count I.2.problem) (s.f I) + 150 := by
  have h := s.windows I
  unfold protection fractionBits N at *
  omega

theorem mixed_room : 1200 ≤ s.f I := by
  have h := s.windows I
  omega

def SameExterior : Prop :=
  ∀ {M : Mesh} (b : s.Registered I M) a j, fits I.2 b a j →
    ∀ z : s.View I b a j, z.Same

def CrossDrift : Prop :=
  ∀ {M : Mesh} (b : s.Registered I M) a j, fits I.2 b a j →
    ∀ z : s.View I b a j, Drift I.2 b a j z.localSpeed (s.L I) (3*nu)

theorem clear (space : 2*Padded.count I.2.problem + 1397 ≤ s.L I)
    (same : s.SameExterior I) (shift : s.CrossDrift I) : s.ForwardExterior I := by
  intro M b a j fit z
  exact Scene.exterior_of_drift z fit (s.fine I) (s.exterior_room I) space (top_window I)
    (shift b a j fit z) (same b a j fit z)

end Tuning
end
end Bridge.Emit.Fixed
