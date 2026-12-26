module

public import ConvexUnfolding.Nets.TheoremT.ExteriorContactShapes
public import ConvexUnfolding.Nets.TheoremT.ExteriorBoundaryMeeting

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Singleton contact forbids two nontrivial tangent edges on the same ray
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionK.ExteriorAtlas

def OnlyPoint (s t : Triangle Rat) (p : Q2) : Prop :=
  (∀ a∈corners3 s, Closed t a → a=p) ∧ (∀ b∈corners3 t, Closed s b → b=p)

theorem classified_only_point (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (p : Q2) (h : interVerts (corners3 s) (corners3 t)=[p]) : OnlyPoint s t p := by
  constructor
  · intro a ha hc
    have hm : a∈interVerts (corners3 s) (corners3 t) := by
      simp only [interVerts,List.mem_eraseDups,List.mem_append,List.mem_filter]
      exact Or.inl (Or.inl ⟨ha,(closedContains_iff t ht a).mpr hc⟩)
    rw [h] at hm
    exact List.mem_singleton.mp hm
  · intro b hb hc
    have hm : b∈interVerts (corners3 s) (corners3 t) := by
      simp only [interVerts,List.mem_eraseDups,List.mem_append,List.mem_filter]
      exact Or.inl (Or.inr ⟨hb,(closedContains_iff s hs b).mpr hc⟩)
    rw [h] at hm
    exact List.mem_singleton.mp hm

theorem corner_segment_closed (q : Triangle Rat) (hq : Counterclockwise q)
    (a b : Q2) (ha : a∈corners3 q) (hb : b∈corners3 q) (step : Rat) (h0 : 0≤step) (h1 : step≤1) :
    Closed q (betweenPt a b step) := by
  obtain ⟨a0,a1,a2⟩ := (closed_iff_weakEdges q _ hq).mp (closed_corner q a ha)
  obtain ⟨b0,b1,b2⟩ := (closed_iff_weakEdges q _ hq).mp (closed_corner q b hb)
  have side (u v : Q2) (hA : 0≤orient u v a) (hB : 0≤orient u v b) :
      0≤orient u v (betweenPt a b step) := by
    have e : orient u v (betweenPt a b step)=(1-step)*orient u v a+step*orient u v b := by
      unfold orient betweenPt; grind
    rw [e]
    have hF := Rat.mul_nonneg (show 0≤1-step by grind) hA
    have hG := Rat.mul_nonneg h0 hB
    grind
  exact (closed_iff_weakEdges q _ hq).mpr ⟨side _ _ a0 b0,side _ _ a1 b1,side _ _ a2 b2⟩

theorem opposite_incident_rays (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (p a b : Q2) (hp : p∈corners3 s ∧ p∈corners3 t) (ha : a∈corners3 s) (hb : b∈corners3 t)
    (hana : a≠p) (hbnb : b≠p) (hc : det2 (sub2 a p) (sub2 b p)=0) (honly : OnlyPoint s t p) :
    ∃ l : Rat, l<0 ∧ sub2 b p=scale2 l (sub2 a p) := by
  have hne : sub2 a p≠(0,0) := by
    intro he
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    exact hana (by apply Prod.ext <;> unfold sub2 at e1 e2 <;> grind)
  obtain ⟨l,he⟩ := exact_multiple _ _ hne hc
  refine ⟨l,?_,he⟩
  have x := congrArg Prod.fst he
  have y := congrArg Prod.snd he
  have hb' : b=betweenPt p a l := by apply Prod.ext <;> unfold sub2 scale2 betweenPt at * <;> grind
  apply Classical.byContradiction; intro hn
  have hl : 0≤l := Rat.not_lt.mp hn
  by_cases h1 : l≤1
  · exact hbnb (honly.2 b hb (hb' ▸ corner_segment_closed s hs p a hp.1 ha l hl h1))
  · have hg : 1<l := Rat.not_le.mp h1
    have hpos : 0<l := by grind
    have hinv := Rat.inv_pos.mpr hpos
    have hinv' : l⁻¹≤1 := by
      apply Rat.le_of_mul_le_mul_right (c:=l) _ hpos
      rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hpos),Rat.one_mul]
      exact Rat.le_of_lt hg
    have ha' : a=betweenPt p b l⁻¹ := by
      rw [hb']
      have hinv := Rat.inv_mul_cancel l (Rat.ne_of_gt hpos)
      apply Prod.ext <;> unfold betweenPt <;> grind
    exact hana (honly.1 a ha (ha' ▸ corner_segment_closed t ht p b hp.2 hb _ (Rat.le_of_lt hinv) hinv'))

#print axioms opposite_incident_rays
end ConvexUnfolding.SectionK.ExteriorSAT
