module

public import ConvexUnfolding.Nets.Strong.StrictCert

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# From the nine W comparisons to a glued closed intersection

The comparison table may protect either side of a pair. If the remaining
zero comparisons protect the first triangle, its positive barycentric
weights use only marked corners. If they protect the second triangle,
the inherited closed-contact certificate applies directly.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.StrictCert

private theorem w_attains (z : Fin 3 → Rat) : ∃ i, ∀ k, z k≤z i := by
  by_cases h : z 0≤z 1
  · by_cases h1 : z 1≤z 2
    · exact ⟨2,fun k => by rcases MaskPermutation.fin3_cases k with rfl|rfl|rfl <;> grind⟩
    · exact ⟨1,fun k => by rcases MaskPermutation.fin3_cases k with rfl|rfl|rfl <;> grind⟩
  · by_cases h1 : z 0≤z 2
    · exact ⟨2,fun k => by rcases MaskPermutation.fin3_cases k with rfl|rfl|rfl <;> grind⟩
    · exact ⟨0,fun k => by rcases MaskPermutation.fin3_cases k with rfl|rfl|rfl <;> grind⟩

private theorem w_side_difference (E o u v : Point Rat) : side E u v=side E o v-side E o u := by
  unfold side det sub
  grind

private theorem w_left_support (E o : Point Rat) (s t : Triangle Rat) (marks : Fin 3 → Bool)
    (hs : ∀ k, side E o (corner s k)≤0) (ht : ∀ k, 0≤side E o (corner t k))
    (hm : ∀ k, side E o (corner s k)=0 → marks k=true) : ContactGlued s t marks := by
  intro p hp hq
  obtain ⟨a,b,c,ha,hb,hc,h1,he⟩ := hp
  obtain ⟨x,y,z,hx,hy,hz,h2,hf⟩ := hq
  have hs0 : side E o s.a≤0 := hs 0
  have hs1 : side E o s.b≤0 := hs 1
  have hs2 : side E o s.c≤0 := hs 2
  have ht0 := Rat.mul_nonneg hx (ht 0)
  have ht1 := Rat.mul_nonneg hy (ht 1)
  have ht2 := Rat.mul_nonneg hz (ht 2)
  change 0≤x*side E o t.a at ht0
  change 0≤y*side E o t.b at ht1
  change 0≤z*side E o t.c at ht2
  have hleft := side_combination E o s a b c h1
  have hright := side_combination E o t x y z h2
  rw [← he] at hleft
  rw [← hf] at hright
  have hn0 := Rat.mul_nonneg ha (show 0≤-side E o s.a by grind)
  have hn1 := Rat.mul_nonneg hb (show 0≤-side E o s.b by grind)
  have hn2 := Rat.mul_nonneg hc (show 0≤-side E o s.c by grind)
  have hzero : a*side E o s.a=0 ∧ b*side E o s.b=0 ∧ c*side E o s.c=0 := by grind
  refine ⟨a,b,c,ha,hb,hc,h1,he,?_⟩
  intro k hk
  have hn : side E o (corner s k)≠0 := fun h => by have h' := hm k h; simp [h'] at hk
  rcases MaskPermutation.fin3_cases k with rfl|rfl|rfl
  · exact (Rat.mul_eq_zero.mp hzero.1).resolve_right hn
  · exact (Rat.mul_eq_zero.mp hzero.2.1).resolve_right hn
  · exact (Rat.mul_eq_zero.mp hzero.2.2).resolve_right hn

/-- Weak comparison on all nine corner pairs, with a marked endpoint on all equalities,
    implies contact only in the marked hull of the first triangle. -/
theorem w_nine_closed (E : Point Rat) (s t : Triangle Rat) (marks : Fin 3 → Bool)
    (hn : ∀ i j, 0≤side E (corner s i) (corner t j))
    (hz : (∀ i j, side E (corner s i) (corner t j)=0 → marks i=true) ∨
      (∀ i j, side E (corner s i) (corner t j)=0 → ∃ k, marks k=true ∧ corner s k=corner t j)) :
    ContactGlued s t marks := by
  obtain ⟨i,hi⟩ := w_attains (fun k => side E (0,0) (corner s k))
  let o := corner s i
  have hs (k : Fin 3) : side E o (corner s k)≤0 := by
    rw [w_side_difference E (0,0)]
    have h := hi k
    dsimp only [o] at *
    grind
  have ht (k : Fin 3) : 0≤side E o (corner t k) := hn i k
  rcases hz with h|h
  · by_cases h0 : ∃ j, side E o (corner t j)=0
    · obtain ⟨j,hj⟩ := h0
      refine w_left_support E o s t marks hs ht (fun k hk => h k j ?_)
      rw [w_side_difference E o,hj,hk,Rat.sub_self]
    · exact contactGlued_of_strict E o s t marks hs (fun k => by have := ht k; have nk : side E o (corner t k)≠0 := fun e => h0 ⟨k,e⟩; grind)
  · exact contactGlued_of_cert E o s t marks ⟨hs,ht,fun j hj => h i j hj⟩

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_nine_closed
