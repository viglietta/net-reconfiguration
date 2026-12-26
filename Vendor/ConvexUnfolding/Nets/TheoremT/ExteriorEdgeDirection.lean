module

public import ConvexUnfolding.Nets.TheoremT.ExteriorContactShapes

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A full common edge has its literal classifier direction, including scale
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorOverlap

theorem parallel_triangle_vertices (u v w p r : Q2) (hw : 0<orient u v w)
    (hp : p=u ∨ p=v ∨ p=w) (hr : r=u ∨ r=v ∨ r=w) (hne : p≠r)
    (he : det2 (sub2 v u) (sub2 r p)=0) : (p=u ∧ r=v) ∨ (p=v ∧ r=u) := by
  rw [det_difference] at he
  rcases hp with rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl
  all_goals first | exact False.elim (hne rfl) | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | skip
  all_goals unfold orient at hw he; grind

theorem parallel_edge_direction (s : Triangle Rat) (hs : Counterclockwise s)
    (k : Nat) (hk : k∈[0,1,2]) (p r : Q2) (hp : p∈corners3 s) (hr : r∈corners3 s)
    (hne : p≠r) (he : det2 (edgeDir (corners3 s) k) (sub2 r p)=0) :
    edgeDir (corners3 s) k=sub2 r p ∨ edgeDir (corners3 s) k=sub2 p r := by
  have localDir (u v w : Q2) (hcc : 0<orient u v w)
      (hp : p=u ∨ p=v ∨ p=w) (hr : r=u ∨ r=v ∨ r=w)
      (hh : det2 (sub2 v u) (sub2 r p)=0) :
      sub2 v u=sub2 r p ∨ sub2 v u=sub2 p r := by
    rcases parallel_triangle_vertices u v w p r hcc hp hr hne hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hp hr
  rcases hk with rfl|rfl|rfl
  · exact localDir s.a s.b s.c hs hp hr he
  · apply localDir s.b s.c s.a _ (by grind) (by grind) he
    unfold Counterclockwise orient at hs; unfold orient; grind
  · apply localDir s.c s.a s.b _ (by grind) (by grind) he
    unfold Counterclockwise orient at hs; unfold orient; grind

theorem full_axis_direction (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (p r d : Q2) (hp : p∈corners3 s ∧ p∈corners3 t) (hr : r∈corners3 s ∧ r∈corners3 t)
    (hn : p≠r) (hd : d∈axisDirections (corners3 s) (corners3 t)) (hz : det2 d (sub2 r p)=0) :
    ∃ sg : Rat, (sg=1 ∨ sg= -1) ∧ d=scale2 sg (sub2 r p) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨hm,_⟩ := List.mem_filter.mp hc
  obtain ⟨L,hL,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  let v := edgeDir L k
  change det2 (scale2 a v) (sub2 r p)=0 at hz
  change ∃ sg : Rat, (sg=1 ∨ sg= -1) ∧ scale2 a v=scale2 sg (sub2 r p)
  have ha' : a= -1 ∨ a=1 := by simpa using ha
  have hpar : det2 v (sub2 r p)=0 := by
    rcases ha' with rfl|rfl <;> unfold det2 scale2 at hz <;> unfold det2 <;> grind
  have hv : v=sub2 r p ∨ v=sub2 p r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
    rcases hL with rfl|rfl
    · exact parallel_edge_direction s hs k hk p r hp.1 hr.1 hn hpar
    · exact parallel_edge_direction t ht k hk p r hp.2 hr.2 hn hpar
  rcases hv with hh|hh
  · exact ⟨a,ha'.symm,hh ▸ rfl⟩
  · refine ⟨-a,?_,?_⟩
    · rcases ha' with rfl|rfl <;> simp
    · rw [hh]
      apply Prod.ext <;> unfold scale2 sub2 <;> grind

#print axioms full_axis_direction
end ConvexUnfolding.SectionK.ExteriorSAT
