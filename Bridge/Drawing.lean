import Bridge.Assembled
import ConvexUnfolding.Nets.Strong.PairClasses

namespace Bridge.Drawing
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate
open SectionI.PropW SectionI.Strong
noncomputable section

def Apart (s t : Triangle Rat) : Prop :=
  ∃ E o : Point Rat, (∀ k, side E o (corner s k) < 0) ∧ ∀ k, 0 < side E o (corner t k)

def Axes (M : Mesh) (mask : List Bool) (X : Nat → Triangle Rat) : Prop :=
  let q := originalLayout (traversal M mask) X
  ∀ i j, i < M.faces.length → j < M.faces.length → i ≠ j →
    PairClasses.Unglued M mask i j → Apart (q i) (q j)

variable {s t : Triangle Rat}

theorem Apart.symm (h : Apart s t) : Apart t s := by
  obtain ⟨E,o,left,right⟩ := h
  refine ⟨(-E.1,-E.2),o,fun k => ?_,fun k => ?_⟩
  · rw [side_neg]
    have := right k
    grind only
  · rw [side_neg]
    have := left k
    grind only

theorem Apart.pair (h : Apart s t) (g : Fin 3 → Bool) : Opening.PairTest s t g := by
  obtain ⟨E,o,left,right⟩ := h
  refine ⟨E,o,?_,fun k => .inr (.inl ?_),fun k => .inl (.inl (right k))⟩
  · intro z
    have eq : side E o (corner t 0) = 0 := by
      rw [z]; exact show (0:Rat)*_ - 0*_ = 0 by grind
    exact Rat.ne_of_gt (right 0) eq
  · have := left k
    grind only

end
end Bridge.Drawing
