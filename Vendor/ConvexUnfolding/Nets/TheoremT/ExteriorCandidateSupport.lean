module

public import ConvexUnfolding.Nets.TheoremT.ExteriorOverlap
public import ConvexUnfolding.Nets.TheoremT.ExteriorIntersectionVertices
public import ConvexUnfolding.Nets.TheoremT.ExteriorClosedSAT

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Supporting lines and closed intersection from the flat axis tests
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorOverlap

def NonpositiveCandidates (s t : Triangle Rat) : Prop :=
  ∀ c∈axisCandidates (corners3 s) (corners3 t), c.2≤0

theorem candidate_corner_le (s t : Triangle Rat) (H : NonpositiveCandidates s t)
    (L : List Q2) (hL : L∈[corners3 s,corners3 t]) (k : Nat) (hk : k∈[0,1,2])
    (sg : Rat) (hsg : sg∈[-1,1]) :
    ∃ x∈corners3 s, ∃ y∈corners3 t, sg*det2 (edgeDir L k) (sub2 y x)≤0 := by
  let l := (corners3 s).flatMap (fun x => (corners3 t).map (fun y => sg*det2 (edgeDir L k) (sub2 y x)))
  have hc : (scale2 sg (edgeDir L k), minL l)∈axisCandidates (corners3 s) (corners3 t) :=
    List.mem_flatMap.mpr ⟨L,hL,List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨sg,hsg,rfl⟩⟩⟩
  have hle : minL l≤0 := H _ hc
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp (SectionJ.Canonical.minL_mem l (by simp [l,corners3]))
  obtain ⟨y,hy,he⟩ := List.mem_map.mp h
  exact ⟨x,hx,y,hy,by rw [he]; exact hle⟩

theorem no_separator_candidates (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (H : NonpositiveCandidates s t) : ¬StrictSeparator s t := by
  have outside (u v : Q2) (q : Triangle Rat) (ho : StrictOutside u v q) (z : Q2) (hz : z∈corners3 q) :
      orient u v z<0 := by
    simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> first | exact ho.1 | exact ho.2.1 | exact ho.2.2
  have left (e : Q2 × Q2 × Q2) (he : e∈cyclicEdges s) : ¬StrictOutside e.1 e.2.1 t := by
    intro ho
    obtain ⟨⟨k,hk,ed⟩,hmem,hcc⟩ := cyclic_at s e he hs
    obtain ⟨x,hx,y,hy,hh⟩ := candidate_corner_le s t H (corners3 s) (by simp) k hk (-1) (by simp)
    rw [ed,det_difference] at hh
    have h1 := outside e.1 e.2.1 t ho y hy
    have h2 := (edge_extremes _ _ _ _ hcc (hmem x hx)).1
    grind
  have right (e : Q2 × Q2 × Q2) (he : e∈cyclicEdges t) : ¬StrictOutside e.1 e.2.1 s := by
    intro ho
    obtain ⟨⟨k,hk,ed⟩,hmem,hcc⟩ := cyclic_at t e he ht
    obtain ⟨x,hx,y,hy,hh⟩ := candidate_corner_le s t H (corners3 t) (by simp) k hk 1 (by simp)
    rw [ed,det_difference] at hh
    have h1 := outside e.1 e.2.1 s ho x hx
    have h2 := (edge_extremes _ _ _ _ hcc (hmem y hy)).1
    grind
  intro hc
  rcases hc with h|h|h|h|h|h
  · exact left (s.a,s.b,s.c) (by simp [cyclicEdges]) h
  · exact left (s.b,s.c,s.a) (by simp [cyclicEdges]) h
  · exact left (s.c,s.a,s.b) (by simp [cyclicEdges]) h
  · exact right (t.a,t.b,t.c) (by simp [cyclicEdges]) h
  · exact right (t.b,t.c,t.a) (by simp [cyclicEdges]) h
  · exact right (t.c,t.a,t.b) (by simp [cyclicEdges]) h

theorem axis_support (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (d : Q2) (hd : d∈axisDirections (corners3 s) (corners3 t)) :
    ((-d.2)≠0 ∨ d.1≠0) ∧ Supports s t (-d.2) d.1 := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨hm,hzero⟩ := List.mem_filter.mp hc
  have h0 : c.2=0 := _root_.of_decide_eq_true hzero
  obtain ⟨L,hL,hk'⟩ := List.mem_flatMap.mp hm
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hk'
  obtain ⟨sg,hsg,rfl⟩ := List.mem_map.mp hm
  let a := L.getD k (0,0)
  let b := L.getD ((k+1)%3) (0,0)
  let e := sub2 b a
  let l := (corners3 s).flatMap (fun x => (corners3 t).map (fun y => sg*det2 e (sub2 y x)))
  change minL l=0 at h0
  have hsg' : sg= -1 ∨ sg=1 := by simpa using hsg
  have hne : a≠b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hL
    rcases hL with rfl|rfl
    · exact (edge_ends s hs k hk).2.2
    · exact (edge_ends t ht k hk).2.2
  change ((-(scale2 sg e).2)≠0 ∨ (scale2 sg e).1≠0) ∧ Supports s t (-(scale2 sg e).2) (scale2 sg e).1
  constructor
  · apply Classical.byContradiction; intro hn; apply hne
    rcases hsg' with rfl|rfl <;> apply Prod.ext <;> simp only [scale2,e,sub2] at * <;> grind
  · intro z hz w hw
    have hin : sg*det2 e (sub2 w z)∈l := List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨w,hw,rfl⟩⟩
    have hh : minL l≤sg*det2 e (sub2 w z) := (fold_min_bounds l (l.headD 0)).2 _ hin
    rw [h0] at hh
    unfold det2 sub2 at hh
    unfold projection scale2
    grind

theorem unexpected_axis (s t : Triangle Rat) (h : classifyPair (corners3 s) (corners3 t)=.unexpected) :
    NonpositiveCandidates s t ∧ ∃ d, d∈axisDirections (corners3 s) (corners3 t) := by
  unfold classifyPair at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    next hn =>
      have hc : NonpositiveCandidates s t := by
        intro c hm
        have hle : ¬0<c.2 := fun h => hn (List.any_eq_true.mpr ⟨c,hm,decide_eq_true h⟩)
        grind
      split at h
      · cases h
      next haxes =>
        refine ⟨hc,?_⟩
        cases he : axisDirections (corners3 s) (corners3 t) with
        | nil => exact False.elim (haxes (by change (axisDirections (corners3 s) (corners3 t)).isEmpty=true; rw [he]; rfl))
        | cons d ds => exact ⟨d,List.mem_cons_self⟩

#print axioms no_separator_candidates
#print axioms axis_support
end ConvexUnfolding.SectionK.ExteriorSAT
