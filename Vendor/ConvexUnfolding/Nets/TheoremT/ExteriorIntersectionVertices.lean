module

public import ConvexUnfolding.Nets.TheoremT.ExteriorSegmentSupport
public import ConvexUnfolding.Nets.Strong.ClosedContact
public import ConvexUnfolding.Nets.PropW.Classify

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every vertex returned on a supporting line is a common triangle corner
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib.FwdK

theorem closedContains_iff (s : Triangle Rat) (hs : Counterclockwise s) (p : Q2) :
    closedContains (corners3 s) p=true ↔ Closed s p := by
  rw [closed_iff_weakEdges s p hs]
  change (decide (0≤orient s.a s.b p) && (decide (0≤orient s.b s.c p) &&
    (decide (0≤orient s.c s.a p) && true)))=true ↔ _
  simp only [Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,WeakEdges]

theorem edge_ends (s : Triangle Rat) (hs : Counterclockwise s) (k : Nat) (hk : k∈[0,1,2]) :
    let a := (corners3 s).getD k (0,0)
    let b := (corners3 s).getD ((k+1)%3) (0,0)
    a∈corners3 s ∧ b∈corners3 s ∧ a≠b := by
  have hab : s.a≠s.b := by
    intro h; unfold Counterclockwise orient at hs; rw [h] at hs; grind
  have hbc : s.b≠s.c := by
    intro h; unfold Counterclockwise orient at hs; rw [h] at hs; grind
  have hca : s.c≠s.a := by
    intro h; unfold Counterclockwise orient at hs; rw [h] at hs; grind
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact ⟨by simp [corners3],by simp [corners3],hab⟩
  · exact ⟨by simp [corners3],by simp [corners3],hbc⟩
  · exact ⟨by simp [corners3],by simp [corners3],hca⟩

theorem intersection_vertices_common (s t : Triangle Rat) (hs : Counterclockwise s)
    (ht : Counterclockwise t) (u v : Rat) (hn : u≠0 ∨ v≠0) (h : Supports s t u v)
    (hS : NoProperVertex s t) (hT : NoProperVertex t s) (p : Q2) :
    p∈interVerts (corners3 s) (corners3 t) ↔ p∈corners3 s ∧ p∈corners3 t := by
  simp only [interVerts,List.mem_eraseDups,List.mem_append,List.mem_filter]
  constructor
  · rintro ((⟨h1,h2⟩|⟨h1,h2⟩)|he)
    · exact ⟨h1,supported_vertex_common s t ht u v hn h hS p h1 ((closedContains_iff _ ht _).mp h2)⟩
    · exact ⟨supported_vertex_common t s hs (-u) (-v) (by grind) (support_reverse _ _ _ _ h) hT p h1
        ((closedContains_iff _ hs _).mp h2),h1⟩
    · obtain ⟨k,hk,h1⟩ := List.mem_flatMap.mp he
      obtain ⟨l,hl,h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨ha,hb,hab⟩ := edge_ends s hs k hk
      obtain ⟨hc,hd,hcd⟩ := edge_ends t ht l hl
      exact segment_inter_common s t u v hn h hS hT _ _ _ _ _ hab hcd ha hb hc hd h2
  · rintro ⟨h1,h2⟩
    exact Or.inl (Or.inl ⟨h1,(closedContains_iff _ ht _).mpr (closed_corner _ _ h2)⟩)

#print axioms intersection_vertices_common
end ConvexUnfolding.SectionK.ExteriorSAT
