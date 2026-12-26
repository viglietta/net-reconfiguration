module

public import ConvexUnfolding.Nets.TheoremT.SourceGeometry

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Geometric support of the literal finite contact rows

Every row returned by `classifyPair` uses two equal existing corners and a
signed edge direction of one input triangle. This is a symbolic proof of the
classifier's control flow; no exterior state or row table is enumerated.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
  ConvexUnfolding.SectionC.CircuitBounds

abbrev pairBoxGap (aa bb : List Q2) : Prop :=
  let gap := fun c : Q2 → Rat =>
    max (minL (bb.map c)-maxL (aa.map c)) (minL (aa.map c)-maxL (bb.map c))
  0<gap Prod.fst ∨ 0<gap Prod.snd

def axisCandidates (aa bb : List Q2) : List (Q2 × Rat) :=
  [aa,bb].flatMap (fun t => [0,1,2].flatMap (fun k => [(-1:Rat),1].map (fun sg =>
    let ed := sub2 (t.getD ((k+1)%3) (0,0)) (t.getD k (0,0))
    (scale2 sg ed,minL (aa.flatMap (fun x => bb.map (fun y => sg*det2 ed (sub2 y x))))))))

def axisDirections (aa bb : List Q2) : List Q2 :=
  ((axisCandidates aa bb).filter (fun c => decide (c.2=0))).map Prod.fst

def pairCommon (aa bb : List Q2) : List Q2 := (aa.filter (fun p => bb.contains p)).eraseDups

theorem getD_box (l : List Q2) (R : Rat) (hR : 0≤R) (hl : ∀ p, p∈l → Box p R) (k : Nat) :
    Box (l.getD k (0,0)) R := by
  by_cases hk : k<l.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
    exact hl _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
    exact box_zero R hR

theorem axes_box (aa bb : List Q2) (R : Rat) (hR : 0≤R)
    (ha : ∀ p, p∈aa → Box p R) (hb : ∀ p, p∈bb → Box p R)
    (d : Q2) (hd : d∈axisDirections aa bb) : Box d (2*R) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  have hc' := (List.mem_filter.mp hc).1
  unfold axisCandidates at hc'
  obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hc'
  obtain ⟨k,_,hm'⟩ := List.mem_flatMap.mp hm
  obtain ⟨sg,hsg,he⟩ := List.mem_map.mp hm'
  have htbox : ∀ p, p∈t → Box p R := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact ha
    · exact hb
  have hs : Bounded sg 1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hsg
    rcases hsg with rfl|rfl <;> (unfold Bounded; decide)
  have hbnd := box_scale sg _ 1 (R+R) hs
    (box_sub _ _ _ _ (getD_box t R hR htbox ((k+1)%3)) (getD_box t R hR htbox k))
  rw [← he]
  have hconst : (1:Rat)*(R+R)=2*R := by grind
  rw [hconst] at hbnd
  exact hbnd

theorem common_mem (aa bb : List Q2) (p : Q2) (hp : (pairCommon aa bb).contains p=true) :
    p∈aa ∧ p∈bb := by
  have hm := List.contains_iff_mem.mp hp
  rw [pairCommon,List.mem_eraseDups] at hm
  exact ⟨(List.mem_filter.mp hm).1,List.contains_iff_mem.mp (List.mem_filter.mp hm).2⟩

theorem getD_idxOf (l : List Q2) (p : Q2) (hp : p∈l) : l.getD (l.idxOf p) (0,0)=p := by
  have hi := List.idxOf_lt_length_of_mem hp
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_idxOf hi

/-- The row supports are genuine common corners, and its direction belongs to
the existing signed-edge candidate list. -/
theorem classify_row_support (aa bb : List Q2) (r : Row)
    (hr : r∈contactRows (classifyPair aa bb)) :
    r.1<aa.length ∧ r.2.1<bb.length ∧ aa.getD r.1 (0,0)=bb.getD r.2.1 (0,0) ∧
      r.2.2∈axisDirections aa bb := by
  change r∈contactRows (
    if pairBoxGap aa bb then .disjoint else
    if (axisCandidates aa bb).any (fun c => decide (0<c.2)) then .disjoint else
    if (axisDirections aa bb).isEmpty then .overlap else
    if (interVerts aa bb).length=1 then
      if (pairCommon aa bb).contains ((interVerts aa bb).headD (0,0)) then
        .point ((axisDirections aa bb).map (fun q =>
          (aa.idxOf ((interVerts aa bb).headD (0,0)),bb.idxOf ((interVerts aa bb).headD (0,0)),q)))
      else .unexpected
    else if 2≤(interVerts aa bb).length then
      if (pairCommon aa bb).length=2 ∧ (pairCommon aa bb).contains (minQ2 (interVerts aa bb)) ∧
        (pairCommon aa bb).contains (maxQ2 (interVerts aa bb)) ∧
        (interVerts aa bb).all (fun z => decide (det2 (sub2 (maxQ2 (interVerts aa bb))
          (minQ2 (interVerts aa bb))) (sub2 z (minQ2 (interVerts aa bb)))=0)) then
        match (axisDirections aa bb).find? (fun q => decide (det2 q
          (sub2 (maxQ2 (interVerts aa bb)) (minQ2 (interVerts aa bb)))=0)) with
        | some q => .edge [(aa.idxOf (minQ2 (interVerts aa bb)),bb.idxOf (minQ2 (interVerts aa bb)),q),
          (aa.idxOf (maxQ2 (interVerts aa bb)),bb.idxOf (maxQ2 (interVerts aa bb)),q)]
        | none => .unexpected
      else .unexpected
    else .unexpected) at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · split at hr
      · cases hr
      · split at hr
        · split at hr
          next hcommon =>
            obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
            obtain ⟨ha,hb⟩ := common_mem aa bb _ hcommon
            exact ⟨List.idxOf_lt_length_of_mem ha,List.idxOf_lt_length_of_mem hb,
              (getD_idxOf aa _ ha).trans (getD_idxOf bb _ hb).symm,hq⟩
          next => cases hr
        · split at hr
          · split at hr
            next hcommon =>
              split at hr
              next q hfind =>
                have hq := List.mem_of_find?_eq_some hfind
                simp only [contactRows,List.mem_cons,List.not_mem_nil,or_false] at hr
                rcases hr with rfl|rfl
                · obtain ⟨ha,hb⟩ := common_mem aa bb _ hcommon.2.1
                  exact ⟨List.idxOf_lt_length_of_mem ha,List.idxOf_lt_length_of_mem hb,
                    (getD_idxOf aa _ ha).trans (getD_idxOf bb _ hb).symm,hq⟩
                · obtain ⟨ha,hb⟩ := common_mem aa bb _ hcommon.2.2.1
                  exact ⟨List.idxOf_lt_length_of_mem ha,List.idxOf_lt_length_of_mem hb,
                    (getD_idxOf aa _ ha).trans (getD_idxOf bb _ hb).symm,hq⟩
              next => cases hr
            next => cases hr
          · cases hr

theorem classify_row_bounds (aa bb : List Q2) (R : Rat) (hR : 0≤R)
    (ha : ∀ p, p∈aa → Box p R) (hb : ∀ p, p∈bb → Box p R) (r : Row)
    (hr : r∈contactRows (classifyPair aa bb)) :
    r.1<aa.length ∧ r.2.1<bb.length ∧ aa.getD r.1 (0,0)=bb.getD r.2.1 (0,0) ∧ Box r.2.2 (2*R) := by
  obtain ⟨hf,hg,hp,hd⟩ := classify_row_support aa bb r hr
  exact ⟨hf,hg,hp,axes_box aa bb R hR ha hb _ hd⟩

#print axioms classify_row_support
#print axioms classify_row_bounds
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
