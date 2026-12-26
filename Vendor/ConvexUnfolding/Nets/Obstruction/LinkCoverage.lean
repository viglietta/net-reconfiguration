module

public import ConvexUnfolding.Nets.Validation.StrictHull

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Recovering an anchored facet in the actual cyclic link

The strict-hull vertex and edge lemmas identify the two neighbouring labels
of a supported facet in the cyclic vertex link. Retaining the cycle index
lets a developed fan start at its actual facet.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.LinkCoverage

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI.Val

theorem supported_edge {vs : List Q3} {fs : List FacetLabel} (hf : ∀f, f∈fs → FaceOK vs f)
    {a b c : Nat} {cyc : List Nat} (hc : LinkCycle fs a cyc)
    (hb : b<vs.length) (hcn : c<vs.length) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (nv : Q3) (hle : ∀x, x<vs.length → dot3 nv (sub3 (pointAt vs x) (pointAt vs a))≤0)
    (hzb : dot3 nv (sub3 (pointAt vs b) (pointAt vs a))=0)
    (hzc : dot3 nv (sub3 (pointAt vs c) (pointAt vs a))=0) :
    ∃m, m<cyc.length ∧ dot3 nv (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs a))=0 ∧
      dot3 nv (sub3 (pointAt vs (cyc.getD (nxt cyc.length m) 0)) (pointAt vs a))=0 := by
  obtain ⟨s,_,hor⟩ := cycle_orientation hf hc
  have hk : 3≤cyc.length := hc.1
  have step1 : ∃ m, m<cyc.length ∧
      dot3 nv (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs a))=0 := by
    by_cases hex : ∃ m, m<cyc.length ∧
        dot3 nv (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs a))=0
    · exact hex
    · exfalso
      have hneg : ∀ m, m<cyc.length →
          dot3 nv (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs a))<0 := by
        intro m hm
        have h1 := hle _ (cycle_face hf hc m hm).2.2.1
        have h2 : dot3 nv (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs a))≠0 :=
          fun h => hex ⟨m,hm,h⟩
        grind
      have hjn : b∉cyc := by
        intro hj
        obtain ⟨m,hm,hme⟩ := List.mem_iff_getElem.mp hj
        have : cyc.getD m 0=b := by rw [←List.getElem_eq_getD (h:=hm)]; exact hme
        exact hex ⟨m,hm,by rw [this]; exact hzb⟩
      apply vertex_core cyc.length (by omega)
        (fun m => sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs a)) nv
        (sub3 (pointAt vs b) (pointAt vs a)) s hneg hzb
      intro m hm
      have hn := nxt_lt cyc.length m (by omega)
      exact hor m hm b (by omega) (by omega)
        (fun h => hjn (by rw [h]; exact getD_mem_of_lt _ _ hm))
        (fun h => hjn (by rw [h]; exact getD_mem_of_lt _ _ hn))
  obtain ⟨m,hm,hm0⟩ := step1
  obtain ⟨mp,hmp,hnmp⟩ : ∃ mp, mp<cyc.length ∧ nxt cyc.length mp=m := by
    by_cases h0 : m=0
    · exact ⟨cyc.length-1,by omega,by unfold nxt; split <;> omega⟩
    · exact ⟨m-1,by omega,by unfold nxt; split <;> omega⟩
  have hnm := nxt_lt cyc.length m (by omega)
  have hb1 := (cycle_face hf hc mp hmp).2.2.1
  have hb2 := (cycle_face hf hc m hm).2.2.2.1
  by_cases e1 : dot3 nv (sub3 (pointAt vs (cyc.getD mp 0)) (pointAt vs a))=0
  · exact ⟨mp,hmp,e1,by rw [hnmp]; exact hm0⟩
  by_cases e2 : dot3 nv
      (sub3 (pointAt vs (cyc.getD (nxt cyc.length m) 0)) (pointAt vs a))=0
  · exact ⟨m,hm,hm0,e2⟩
  exfalso
  have l1 := hle _ hb1
  have l2 := hle _ hb2
  obtain ⟨q,hqn,hqa,hqm,hqz⟩ : ∃ q, q<vs.length ∧ q≠a ∧ q≠cyc.getD m 0 ∧
      dot3 nv (sub3 (pointAt vs q) (pointAt vs a))=0 := by
    by_cases hq : b=cyc.getD m 0
    · exact ⟨c,hcn,by omega,by omega,hzc⟩
    · exact ⟨b,by omega,by omega,hq,hzb⟩
  have hq1 : q≠cyc.getD mp 0 := fun h => e1 (by rw [←h]; exact hqz)
  have hq2 : q≠cyc.getD (nxt cyc.length m) 0 := fun h => e2 (by rw [←h]; exact hqz)
  have p1 := hor mp hmp q hqn hqa hq1 (by rw [hnmp]; exact hqm)
  rw [hnmp] at p1
  have p2 := hor m hm q hqn hqa hqm hq2
  exact edge_core (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs a))
    (sub3 (pointAt vs (cyc.getD mp 0)) (pointAt vs a))
    (sub3 (pointAt vs (cyc.getD (nxt cyc.length m) 0)) (pointAt vs a))
    (sub3 (pointAt vs q) (pointAt vs a)) nv s hm0 hqz
    (by grind) (by grind) p1 p2


/-- For a strictly supported anchored triangular facet the two endpoints
of the recovered cycle edge are its two physical neighbours. -/
theorem facet_position {vs : List Q3} {fs : List FacetLabel} (hf : ∀f, f∈fs → FaceOK vs f)
    {a b c : Nat} {cyc : List Nat} (hc : LinkCycle fs a cyc)
    (hb : b<vs.length) (hcn : c<vs.length) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hst : StrictTri vs a b c) :
    ∃m, m<cyc.length ∧ ((cyc.getD m 0=b ∧ cyc.getD (nxt cyc.length m) 0=c) ∨
      (cyc.getD m 0=c ∧ cyc.getD (nxt cyc.length m) 0=b)) := by
  let v := cross3 (sub3 (pointAt vs b) (pointAt vs a)) (sub3 (pointAt vs c) (pointAt vs a))
  have e (x : Nat) : dot3 v (sub3 (pointAt vs x) (pointAt vs a))=ori vs a b c x := rfl
  have sc : ∃s : Rat, (s=1 ∨ s=-1) ∧ ∀x, x<vs.length → s*ori vs a b c x≤0 := by
    rcases hst with h|h
    · refine ⟨-1,Or.inr rfl,fun x hx => ?_⟩
      by_cases h1 : x=a
      · rw [h1,ori_at_a]; grind
      by_cases h2 : x=b
      · rw [h2,ori_at_b]; grind
      by_cases h3 : x=c
      · rw [h3,ori_at_c]; grind
      have := h x hx h1 h2 h3; grind
    · refine ⟨1,Or.inl rfl,fun x hx => ?_⟩
      by_cases h1 : x=a
      · rw [h1,ori_at_a]; grind
      by_cases h2 : x=b
      · rw [h2,ori_at_b]; grind
      by_cases h3 : x=c
      · rw [h3,ori_at_c]; grind
      have := h x hx h1 h2 h3; grind
  obtain ⟨s,hs,hw⟩ := sc
  have es (x : Nat) : dot3 (scale3 s v) (sub3 (pointAt vs x) (pointAt vs a))=s*ori vs a b c x := by rw [dot3_scale_left,e]
  obtain ⟨m,hm,h1,h2⟩ := supported_edge hf hc hb hcn hab hac hbc (scale3 s v)
    (fun x hx => by rw [es]; exact hw x hx) (by rw [es,ori_at_b]; grind) (by rw [es,ori_at_c]; grind)
  have cf := cycle_face hf hc m hm
  have zero (x : Nat) (hx : x<vs.length) (hz : dot3 (scale3 s v) (sub3 (pointAt vs x) (pointAt vs a))=0) :
      x=a ∨ x=b ∨ x=c := by
    rw [es] at hz
    have e0 : ori vs a b c x=0 := by rcases hs with rfl|rfl <;> grind
    exact (ori_zero_iff hst x hx).mp e0
  have x1 := zero _ cf.2.2.1 h1
  have x2 := zero _ cf.2.2.2.1 h2
  refine ⟨m,hm,?_⟩
  grind

end ConvexUnfolding.SectionJ.LinkCoverage

#print axioms ConvexUnfolding.SectionJ.LinkCoverage.facet_position
