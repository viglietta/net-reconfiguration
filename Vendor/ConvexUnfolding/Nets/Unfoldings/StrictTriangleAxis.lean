module
public import ConvexUnfolding.Development.MaskPermutation
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Strict separation by a directed side, with the two radial sides of a source fan.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourcePairs
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation

def StrictAxis (A B : Triangle Rat) : Prop :=
  ∃ i j : Fin 3, (∀ k : Fin 3, 0≤orient (corner A i) (corner A j) (corner A k)) ∧
    ∀ k : Fin 3, orient (corner A i) (corner A j) (corner B k)<0

theorem left_high {u v w z : Rat} (huv : v<u) (hvw : w<v) (hwz : z<w) (hv : 0<v) :
    StrictAxis ⟨(1/2,u),(0,0),(1/2,v)⟩ ⟨(1,0),(1/2,w),(1/2,z)⟩ := by
  refine ⟨1,2,?_,?_⟩ <;> intro k <;> rcases fin3_cases k with rfl|rfl|rfl <;>
    simp [corner,orient] <;> grind

theorem right_high {u v w z : Rat} (huv : v<u) (hvw : w<v) (hwz : z<w) (hv : 0<v) :
    StrictAxis ⟨(1,0),(1/2,u),(1/2,v)⟩ ⟨(1/2,w),(0,0),(1/2,z)⟩ := by
  refine ⟨2,0,?_,?_⟩ <;> intro k <;> rcases fin3_cases k with rfl|rfl|rfl <;>
    simp [corner,orient] <;> grind

end ConvexUnfolding.SectionK.SourcePairs
