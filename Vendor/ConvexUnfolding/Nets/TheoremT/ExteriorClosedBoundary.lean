module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasLogic
public import ConvexUnfolding.Nets.Fibers.FwdTri

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Barycentric descriptions of closed boundary points
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionK.ExteriorAtlas

def BoundarySegment (s : Triangle Rat) (p : Point Rat) : Prop :=
  ∃ a∈corners3 s, ∃ b∈corners3 s, a≠b ∧ ∃ t : Rat, 0<t ∧ t<1 ∧ p=betweenPt a b t

theorem closed_boundary_form (s : Triangle Rat) (p : Point Rat) (hp : Closed s p) (hn : ¬Interior s p) :
    p∈corners3 s ∨ BoundarySegment s p := by
  obtain ⟨a,b,c,ha,hb,hc,hs,he⟩ := hp
  have boundary (u v : Point Rat) (hu : u∈corners3 s) (hv : v∈corners3 s)
      (t : Rat) (ht : 0≤t) (ht' : t≤1) (he : p=betweenPt u v t) :
      p∈corners3 s ∨ BoundarySegment s p := by
    by_cases h0 : t=0
    · have h : p=u := by rw [he,h0]; apply Prod.ext <;> unfold betweenPt <;> grind
      exact Or.inl (h ▸ hu)
    by_cases h1 : t=1
    · have h : p=v := by rw [he,h1]; apply Prod.ext <;> unfold betweenPt <;> grind
      exact Or.inl (h ▸ hv)
    by_cases heq : u=v
    · have h : p=v := by rw [he,heq]; apply Prod.ext <;> unfold betweenPt <;> grind
      exact Or.inl (h ▸ hv)
    exact Or.inr ⟨u,hu,v,hv,heq,t,by grind,by grind,he⟩
  by_cases h0 : a=0
  · apply boundary s.b s.c (by simp [corners3]) (by simp [corners3]) c hc (by grind)
    have hb' : b=1-c := by grind
    rw [he,h0,hb']
    apply Prod.ext <;> unfold combination betweenPt <;> grind
  by_cases h1 : b=0
  · apply boundary s.c s.a (by simp [corners3]) (by simp [corners3]) a ha (by grind)
    have hc' : c=1-a := by grind
    rw [he,h1,hc']
    apply Prod.ext <;> unfold combination betweenPt <;> grind
  by_cases h2 : c=0
  · apply boundary s.a s.b (by simp [corners3]) (by simp [corners3]) b hb (by grind)
    have ha' : a=1-b := by grind
    rw [he,h2,ha']
    apply Prod.ext <;> unfold combination betweenPt <;> grind
  exact False.elim (hn ⟨a,b,c,by grind,by grind,by grind,hs,he⟩)

def NoProperVertex (s t : Triangle Rat) : Prop :=
  ∀ p∈corners3 s, ¬BoundarySegment t p

theorem boundary_vertex_common (s t : Triangle Rat) (h : NoProperVertex s t)
    (p : Point Rat) (hp : p∈corners3 s) (hq : Closed t p) (hn : ¬Interior t p) :
    p∈corners3 t := (closed_boundary_form t p hq hn).resolve_right (h p hp)

#print axioms closed_boundary_form
end ConvexUnfolding.SectionK.ExteriorSAT
