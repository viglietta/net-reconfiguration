import Bridge.PlaneDraw
import Bridge.EmitDrawing

namespace Bridge.Emit.Fixed.Tuning
open ConvexUnfolding MaskAdapter SingleCut Bridge.Forward
open SectionI.Strong
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 650000
variable (s : Tuning) (I : Input)

def ContactAt (P : Nat → Prop) : Prop :=
  ∀ {M : Mesh} (b : s.Registered I M) a j, fits I.2 b a j →
    ∀ z : s.View I b a j, ∀ i ∈ b.join.patch.faces, ∀ l ∈ b.join.patch.faces,
      i ≠ l → PairClasses.Unglued M (Forward.hinges I.2 b a j) i l →
      ∀ u v, GuardOrder.label (s.raw I (s.movingArea I) (s.fixedArea I)) i u =
        GuardOrder.label (s.raw I (s.movingArea I) (s.fixedArea I)) l v →
      P (GuardOrder.label (s.raw I (s.movingArea I) (s.fixedArea I)) i u) →
      Drawing.Apart (z.actual i) (z.actual l)

theorem patch_of_contacts (roots : s.ContactAt I (· < 3))
    (internal : s.ContactAt I (3 ≤ ·)) : s.ForwardPatch I := by
  intro M b a j fit z i hi l hl ne split
  by_cases separate : ∀ u v, GuardOrder.label (s.raw I (s.movingArea I) (s.fixedArea I)) i u ≠
      GuardOrder.label (s.raw I (s.movingArea I) (s.fixedArea I)) l v
  · exact z.away (s.fine I) rfl (solid_budget s I b) hi hl separate
  · obtain ⟨u,h⟩ := Classical.not_forall.mp separate
    obtain ⟨v,h⟩ := Classical.not_forall.mp h
    have same := Classical.byContradiction h
    by_cases small : GuardOrder.label (s.raw I (s.movingArea I) (s.fixedArea I)) i u < 3
    · exact roots b a j fit z i hi l hl ne split u v same small
    · exact internal b a j fit z i hi l hl ne split u v same (Nat.le_of_not_gt small)

theorem open_of_contacts (roots : s.ContactAt I (· < 3))
    (internal : s.ContactAt I (3 ≤ ·)) (mixed : s.ForwardMixed I) (ext : s.ForwardExterior I) :
    s.Forward I :=
  s.of_axes I (s.patch_of_contacts I roots internal) mixed ext
end
end Bridge.Emit.Fixed.Tuning
