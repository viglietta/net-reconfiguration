module

public import ConvexUnfolding.Nets.Canonical.WClosedSupport

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Both ordered strong-checker contacts from the W support marks
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.Strong.ClosedContact

private theorem w_side_reverse (E u v : Point Rat) : side ((-E.1,-E.2)) v u=side E u v := by
  unfold side det sub
  grind

/-- Matching a corner certifies both literal masks, regardless of which side of the edge is marked
    throughout the nine comparisons. -/
theorem w_two_sided_contact (E : Point Rat) (a b : Triangle Rat) (M N : Fin 3 → Bool)
    (paired : Fin 3 → Fin 3 → Prop)
    (hm : ∀ i j, paired i j → M i=true ∧ N j=true ∧ corner a i=corner b j)
    (hn : ∀ i j, 0≤side E (corner a i) (corner b j))
    (hz : (∀ i j, side E (corner a i) (corner b j)=0 → ∃ k, paired i k) ∨
          (∀ i j, side E (corner a i) (corner b j)=0 → ∃ k, paired k j)) :
    ContactGlued a b M ∧ ContactGlued b a N := by
  have hn' (j i : Fin 3) : 0≤side ((-E.1,-E.2)) (corner b j) (corner a i) := by
    rw [w_side_reverse]
    exact hn i j
  constructor
  · apply w_nine_closed E a b M hn
    rcases hz with h|h
    · exact Or.inl (fun i j e => let ⟨k,hk⟩ := h i j e; (hm i k hk).1)
    · exact Or.inr (fun i j e => let ⟨k,hk⟩ := h i j e; ⟨k,(hm k j hk).1,(hm k j hk).2.2⟩)
  · apply w_nine_closed ((-E.1,-E.2)) b a N hn'
    simp only [w_side_reverse]
    rcases hz with h|h
    · exact Or.inr (fun j i e => let ⟨k,hk⟩ := h i j e; ⟨k,(hm i k hk).2.1,(hm i k hk).2.2.symm⟩)
    · exact Or.inl (fun j i e => let ⟨k,hk⟩ := h i j e; (hm k j hk).2.1)

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_two_sided_contact
