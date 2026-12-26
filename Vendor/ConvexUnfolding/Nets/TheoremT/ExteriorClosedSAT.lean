module

public import ConvexUnfolding.Nets.TheoremT.ExteriorClosedHelly

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact strict separation of closed exterior reference triangles
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.LinearFeasibility
open ConvexUnfolding.TriangleDecision ConvexUnfolding.SectionI.Fib.FwdT

def StrictOutside (u v : Point Rat) (t : Triangle Rat) : Prop :=
  orient u v t.a<0 ∧ orient u v t.b<0 ∧ orient u v t.c<0

def StrictSeparator (s t : Triangle Rat) : Prop :=
  StrictOutside s.a s.b t ∨ StrictOutside s.b s.c t ∨ StrictOutside s.c s.a t ∨
  StrictOutside t.a t.b s ∨ StrictOutside t.b t.c s ∨ StrictOutside t.c t.a s

theorem closed_inside (s : Triangle Rat) (u v : Point Rat) (h : ¬StrictOutside u v s) :
    ∃ p, Closed s p ∧ 0≤orient u v p := by
  have ho : 0≤orient u v s.a ∨ 0≤orient u v s.b ∨ 0≤orient u v s.c := by
    unfold StrictOutside at h; grind
  rcases ho with he|he|he
  · exact ⟨s.a,⟨1,0,0,by decide,by decide,by decide,by grind,by apply Prod.ext <;> unfold combination <;> grind⟩,he⟩
  · exact ⟨s.b,⟨0,1,0,by decide,by decide,by decide,by grind,by apply Prod.ext <;> unfold combination <;> grind⟩,he⟩
  · exact ⟨s.c,⟨0,0,1,by decide,by decide,by decide,by grind,by apply Prod.ext <;> unfold combination <;> grind⟩,he⟩

theorem weak_s (s t : Triangle Rat) (p : Point Rat) (h : WeakEdges s p) (j : Nat) (hj : j < 3) :
    0 ≤ eval2 (cf s t j) p.1 p.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · show 0 ≤ eval2 (edge s.a s.b) p.1 p.2; rw [eval_edge]; exact h1
  · show 0 ≤ eval2 (edge s.b s.c) p.1 p.2; rw [eval_edge]; exact h2
  · show 0 ≤ eval2 (edge s.c s.a) p.1 p.2; rw [eval_edge]; exact h3

theorem weak_t (s t : Triangle Rat) (p : Point Rat) (h : WeakEdges t p) (j : Nat) (hj : 3 ≤ j)
    (hj' : j < 6) : 0 ≤ eval2 (cf s t j) p.1 p.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases (by omega : j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl
  · show 0 ≤ eval2 (edge t.a t.b) p.1 p.2; rw [eval_edge]; exact h1
  · show 0 ≤ eval2 (edge t.b t.c) p.1 p.2; rw [eval_edge]; exact h2
  · show 0 ≤ eval2 (edge t.c t.a) p.1 p.2; rw [eval_edge]; exact h3

theorem closed_point_of_no_strict_separator (s t : Triangle Rat) (hs : Counterclockwise s)
    (ht : Counterclockwise t) (hn : ¬ StrictSeparator s t) : ∃ p, Closed s p ∧ Closed t p := by
  -- no single edge separates
  have nt : ∀ m, 3 ≤ m → m < 6 → ¬ StrictOutside (tEdge t m).1 (tEdge t m).2 s := by
    intro m h3 h6 hE; apply hn; unfold StrictSeparator
    rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl hE)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hE))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hE))))
  have ns : ∀ i, i < 3 → ¬ StrictOutside (sEdge s i).1 (sEdge s i).2 t := by
    intro i h3 hE; apply hn; unfold StrictSeparator
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact Or.inl hE
    · exact Or.inr (Or.inl hE)
    · exact Or.inr (Or.inr (Or.inl hE))
  have base : ∀ T : List Nat, T.length ≤ 3 → (∀ j ∈ T, j ∈ [0,1,2,3,4,5]) → WeakFeasible (cf s t) T := by
    intro T hl hT
    have hr : ∀ j ∈ T, j < 6 := by
      intro j hj; have := hT j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    rcases small_split T hl hr with ⟨m, h3, h6, hm⟩ | ⟨i, h3, hi⟩
    · obtain ⟨p, hp, hpm⟩ := closed_inside s _ _ (nt m h3 h6)
      have hps := (closed_iff_weakEdges s p hs).mp hp
      refine ⟨p.1, p.2, fun j hj => ?_⟩
      rcases hm j hj with hj' | rfl
      · exact weak_s s t p hps j hj'
      · rw [cf_t s t j h3 h6, eval_edge]; exact hpm
    · obtain ⟨p, hp, hpi⟩ := closed_inside t _ _ (ns i h3)
      have hpt := (closed_iff_weakEdges t p ht).mp hp
      refine ⟨p.1, p.2, fun j hj => ?_⟩
      rcases hi j hj with ⟨hj3, hj6⟩ | rfl
      · exact weak_t s t p hpt j hj3 hj6
      · rw [cf_s s t j h3, eval_edge]; exact hpi
  obtain ⟨x, y, hxy⟩ := closed_helly (cf s t) 6 [0,1,2,3,4,5] (by decide) (by decide) base
  have g : ∀ j, j < 6 → 0 ≤ eval2 (cf s t j) x y := by
    intro j hj; apply hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have es : WeakEdges s (x, y) := by
    refine ⟨?_, ?_, ?_⟩
    · have := g 0 (by omega); rwa [show cf s t 0 = edge s.a s.b from rfl, eval_cf_edge] at this
    · have := g 1 (by omega); rwa [show cf s t 1 = edge s.b s.c from rfl, eval_cf_edge] at this
    · have := g 2 (by omega); rwa [show cf s t 2 = edge s.c s.a from rfl, eval_cf_edge] at this
  have et : WeakEdges t (x, y) := by
    refine ⟨?_, ?_, ?_⟩
    · have := g 3 (by omega); rwa [show cf s t 3 = edge t.a t.b from rfl, eval_cf_edge] at this
    · have := g 4 (by omega); rwa [show cf s t 4 = edge t.b t.c from rfl, eval_cf_edge] at this
    · have := g 5 (by omega); rwa [show cf s t 5 = edge t.c t.a from rfl, eval_cf_edge] at this
  exact ⟨(x, y), (closed_iff_weakEdges s _ hs).mpr es, (closed_iff_weakEdges t _ ht).mpr et⟩

theorem strict_separator_of_closed_disjoint (s t : Triangle Rat) (hs : Counterclockwise s)
    (ht : Counterclockwise t) (h : ∀ p, Closed s p → Closed t p → False) : StrictSeparator s t := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨p,hp,hq⟩ := closed_point_of_no_strict_separator s t hs ht hn
  exact h p hp hq

#print axioms strict_separator_of_closed_disjoint
end ConvexUnfolding.SectionK.ExteriorSAT
