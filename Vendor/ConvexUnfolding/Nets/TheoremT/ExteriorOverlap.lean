module

public import ConvexUnfolding.Nets.TheoremT.ContactGeometry
public import ConvexUnfolding.Nets.Canonical.SepTools
public import ConvexUnfolding.Nets.Fibers.FwdCert

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The twelve strict failures behind an exterior overlap

The overlap branch excludes both strictly separating and tight signed
axes. Its minimum on each signed edge direction is attained by a pair
of corners, giving the edge and the opposite parallel witnesses.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorOverlap

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase

theorem overlap_negative (aa bb : List Q2) (hc : classifyPair aa bb=.overlap)
    (c : Q2 × Rat) (hm : c∈axisCandidates aa bb) : c.2<0 := by
  unfold classifyPair at hc
  dsimp only at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    next hpos =>
      have hn : ¬(axisCandidates aa bb).any (fun z => decide (0<z.2))=true := hpos
      have hle : ¬0<c.2 := fun h => hn (List.any_eq_true.mpr
        ⟨c,hm,decide_eq_true h⟩)
      split at hc
      next he =>
        have he' : (axisDirections aa bb).isEmpty=true := he
        have hne : c.2≠0 := by
          intro hzero
          have hmem : c.1∈axisDirections aa bb := List.mem_map.mpr
            ⟨c,List.mem_filter.mpr ⟨hm,decide_eq_true hzero⟩,rfl⟩
          rw [List.isEmpty_iff.mp he'] at hmem
          exact List.not_mem_nil hmem
        grind
      next =>
        repeat' split at hc
        all_goals cases hc

def edgeDir (t : List Q2) (k : Nat) := sub2 (t.getD ((k+1)%3) (0,0)) (t.getD k (0,0))

theorem negative_corners (a b : Triangle Rat) (hc : classifyPair (corners3 a) (corners3 b)=.overlap)
    (t : List Q2) (ht : t∈[corners3 a,corners3 b]) (k : Nat) (hk : k∈[0,1,2])
    (s : Rat) (hs : s∈[-1,1]) :
    ∃ x∈corners3 a, ∃ y∈corners3 b, s*det2 (edgeDir t k) (sub2 y x)<0 := by
  let ed := edgeDir t k
  let l := (corners3 a).flatMap (fun x => (corners3 b).map (fun y => s*det2 ed (sub2 y x)))
  have cm : (scale2 s ed,minL l)∈axisCandidates (corners3 a) (corners3 b) :=
    List.mem_flatMap.mpr ⟨t,ht,List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨s,hs,rfl⟩⟩⟩
  have hlt := overlap_negative _ _ hc _ cm
  have hm := SectionJ.Canonical.minL_mem l (by simp [l,corners3])
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hm
  obtain ⟨y,hm,he⟩ := List.mem_map.mp hy
  exact ⟨x,hx,y,hm,by rw [he]; exact hlt⟩

/-- Along an oriented edge, its triangle's signed heights range from zero
to the height of the third corner. -/
theorem edge_extremes (u v w z : Q2) (hh : 0<orient u v w) (hz : z=u ∨ z=v ∨ z=w) :
    0≤orient u v z ∧ orient u v z≤orient u v w := by
  rcases hz with rfl|rfl|rfl <;> unfold orient at * <;> grind

theorem det_difference (u v x y : Q2) :
    det2 (sub2 v u) (sub2 y x)=orient u v y-orient u v x := by
  unfold det2 sub2 orient
  grind

theorem edge_from_heights (t : Triangle Rat) (u v w : Q2) (hh : 0<orient u v w)
    (hn : ∃ x, (x=u ∨ x=v ∨ x=w) ∧ ∃ y∈corners3 t, det2 (sub2 v u) (sub2 y x)<0)
    (hp : ∃ x, (x=u ∨ x=v ∨ x=w) ∧ ∃ y∈corners3 t, 0<det2 (sub2 v u) (sub2 y x)) :
    EdgeFails t u v w := by
  obtain ⟨n,hn,yn,hyn,hneg⟩ := hn
  obtain ⟨p,hp,yp,hyp,hpos⟩ := hp
  rw [det_difference] at hneg hpos
  have hn' := edge_extremes u v w n hh hn
  have hp' := edge_extremes u v w p hh hp
  exact ⟨⟨yp,hyp,by grind⟩,⟨yn,hyn,by grind⟩⟩

def cyclicEdges (a : Triangle Rat) : List (Q2 × Q2 × Q2) :=
  [(a.a,a.b,a.c),(a.b,a.c,a.a),(a.c,a.a,a.b)]

theorem cyclic_at (a : Triangle Rat) (e : Q2 × Q2 × Q2) (he : e∈cyclicEdges a)
    (ha : Counterclockwise a) :
    (∃ k∈[0,1,2], edgeDir (corners3 a) k=sub2 e.2.1 e.1) ∧
    (∀ x∈corners3 a, x=e.1 ∨ x=e.2.1 ∨ x=e.2.2) ∧ 0<orient e.1 e.2.1 e.2.2 := by
  simp only [cyclicEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · refine ⟨⟨0,by simp,rfl⟩,?_,ha⟩
    simp [corners3]
  · refine ⟨⟨1,by simp,rfl⟩,?_,?_⟩
    · simp [corners3]
    · unfold Counterclockwise orient at ha; unfold orient; grind
  · refine ⟨⟨2,by simp,rfl⟩,?_,?_⟩
    · simp [corners3]
    · unfold Counterclockwise orient at ha; unfold orient; grind

theorem overlap_left (a b : Triangle Rat) (ha : Counterclockwise a)
    (hc : classifyPair (corners3 a) (corners3 b)=.overlap)
    (e : Q2 × Q2 × Q2) (he : e∈cyclicEdges a) : EdgeFails b e.1 e.2.1 e.2.2 := by
  obtain ⟨⟨k,hk,hed⟩,hmem,hcc⟩ := cyclic_at a e he ha
  apply edge_from_heights _ _ _ _ hcc
  · obtain ⟨x,hx,y,hy,hn⟩ := negative_corners a b hc (corners3 a) (by simp) k hk 1 (by simp)
    exact ⟨x,hmem x hx,y,hy,by simpa only [Rat.one_mul,hed] using hn⟩
  · obtain ⟨x,hx,y,hy,hn⟩ := negative_corners a b hc (corners3 a) (by simp) k hk (-1) (by simp)
    rw [hed] at hn
    exact ⟨x,hmem x hx,y,hy,by grind⟩

theorem overlap_right (a b : Triangle Rat) (hb : Counterclockwise b)
    (hc : classifyPair (corners3 a) (corners3 b)=.overlap)
    (e : Q2 × Q2 × Q2) (he : e∈cyclicEdges b) : EdgeFails a e.1 e.2.1 e.2.2 := by
  obtain ⟨⟨k,hk,hed⟩,hmem,hcc⟩ := cyclic_at b e he hb
  have rev (u v x y : Q2) : det2 (sub2 v u) (sub2 x y)= -det2 (sub2 v u) (sub2 y x) := by
    unfold det2 sub2; grind
  apply edge_from_heights _ _ _ _ hcc
  · obtain ⟨x,hx,y,hy,hn⟩ := negative_corners a b hc (corners3 b) (by simp) k hk (-1) (by simp)
    rw [hed] at hn
    exact ⟨y,hmem y hy,x,hx,by rw [rev]; grind⟩
  · obtain ⟨x,hx,y,hy,hn⟩ := negative_corners a b hc (corners3 b) (by simp) k hk 1 (by simp)
    rw [hed] at hn
    exact ⟨y,hmem y hy,x,hx,by rw [rev]; grind⟩

theorem classifier_overlap_allFail (a b : Triangle Rat) (ha : Counterclockwise a)
    (hb : Counterclockwise b) (hc : classifyPair (corners3 a) (corners3 b)=.overlap) : AllFail a b := by
  exact ⟨overlap_left a b ha hc (a.a,a.b,a.c) (by simp [cyclicEdges]),
    overlap_left a b ha hc (a.b,a.c,a.a) (by simp [cyclicEdges]),
    overlap_left a b ha hc (a.c,a.a,a.b) (by simp [cyclicEdges]),
    overlap_right a b hb hc (b.a,b.b,b.c) (by simp [cyclicEdges]),
    overlap_right a b hb hc (b.b,b.c,b.a) (by simp [cyclicEdges]),
    overlap_right a b hb hc (b.c,b.a,b.b) (by simp [cyclicEdges])⟩

#print axioms classifier_overlap_allFail
end ConvexUnfolding.SectionK.ExteriorOverlap
