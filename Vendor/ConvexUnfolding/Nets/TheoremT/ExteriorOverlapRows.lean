module

public import ConvexUnfolding.Nets.TheoremT.ExteriorOverlap
public import ConvexUnfolding.Nets.TheoremT.ExteriorSideGap
public import ConvexUnfolding.Nets.TheoremT.ExteriorOrders
public import ConvexUnfolding.Nets.TheoremT.PortGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict rejection witnesses for the exterior overlap branch

Every one of the twelve failing comparison lines has a strictly violating
physical-scale side. For a flat interior overlap, this branch is independent
of the first-order field.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorOverlap

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode (decode)

noncomputable section

theorem weight_of_corner (t : Triangle Rat) (p : Q2) (hp : p∈corners3 t) :
    ∃ w∈U3, carry t w=p := by
  simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨e0,by simp [U3],carry_e0 _⟩
  · exact ⟨e1,by simp [U3],carry_e1 _⟩
  · exact ⟨e2,by simp [U3],carry_e2 _⟩

theorem weight_grid (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (f : Nat) (hf : f<1797) (w : Wt) (hw : w∈U3) :
    Grid latticeDen (carry (nominalLayout P N e f) w) := by
  have h (k : Fin 3) : Grid latticeDen (corner (nominalLayout P N e f) k) := by
    rw [nominal_corner_table]
    exact table_corner_grid P N e hP f hf k
  simp only [U3,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · rw [carry_e0]; exact h 0
  · rw [carry_e1]; exact h 1
  · rw [carry_e2]; exact h 2

def PositiveSideReserve (C : Q2 → Prop) (d : Rat) : Prop :=
  ∀ a b c z : Q2, C a → C b → C c → C z →
    0<det2 (sub2 a b) (sub2 c z) → d≤det2 (sub2 a b) (sub2 c z)

theorem lattice_side_reserve (x : W) : PositiveSideReserve (Grid latticeDen) (sideGap x) := by
  intro a b c d ha hb hc hd h
  exact Rat.le_trans (reserve_le_lattice x) (det_gap lattice_pos (grid_sub ha hb) (grid_sub hc hd) h)

theorem edge_rejection (x : W) (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (f g : Nat)
    (e : Wt × Wt × Wt) (he : e∈edges3)
    (C : Q2 → Prop) (hgap : PositiveSideReserve C (sideGap x))
    (hgrid : ∀ i, i=f ∨ i=g → ∀ w∈U3, C (carry (q i) w))
    (hfail : EdgeFails (q g) (carry (q f) e.1) (carry (q f) e.2.1) (carry (q f) e.2.2))
    (dr : Rat) : CandFail q V f g e (sideGap x) dr := by
  have hwt : e.1∈U3 ∧ e.2.1∈U3 ∧ e.2.2∈U3 := by
    simp only [edges3,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [U3]
  let u := carry (q f) e.1
  let v := carry (q f) e.2.1
  let w := carry (q f) e.2.2
  have hu : C u := hgrid _ (Or.inl rfl) _ hwt.1
  have hv : C v := hgrid _ (Or.inl rfl) _ hwt.2.1
  have hw : C w := hgrid _ (Or.inl rfl) _ hwt.2.2
  obtain ⟨⟨p,hp,hlo⟩,⟨z,hz,hhi⟩⟩ := hfail
  obtain ⟨b,hb,rfl⟩ := weight_of_corner _ _ hp
  obtain ⟨c,hc,rfl⟩ := weight_of_corner _ _ hz
  let B := carry (q g) b
  let Cpt := carry (q g) c
  have hb' : C B := hgrid _ (Or.inr rfl) _ hb
  have hc' : C Cpt := hgrid _ (Or.inr rfl) _ hc
  change 0<orient u v B at hlo
  change orient u v Cpt<orient u v w at hhi
  have hlo' : 0<det2 (sub2 v u) (sub2 B u) := by
    simpa only [det2,sub2,orient] using hlo
  have hhi' : 0<det2 (sub2 v u) (sub2 w Cpt) := by
    rw [det_difference]
    grind
  have h1 := hgap v u B u hv hu hb' hu hlo'
  have h2 := hgap v u w Cpt hv hu hw hc' hhi'
  constructor
  · refine ⟨b,hb,Or.inl ?_⟩
    rw [Rat.one_mul,dval_orient]
    change sideGap x≤orient u v B
    exact h1
  · refine ⟨c,hc,Or.inl ?_⟩
    rw [dval_par]
    change sideGap x≤ -1*(orient u v Cpt-orient u v w)
    change sideGap x≤det2 (sub2 v u) (sub2 w Cpt) at h2
    rw [det_difference] at h2
    grind

theorem allFail_rejection (x : W) (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2)
    (f g : Nat) (C : Q2 → Prop) (hgap : PositiveSideReserve C (sideGap x))
    (hgrid : ∀ i, i=f ∨ i=g → ∀ w∈U3, C (carry (q i) w))
    (h : AllFail (q f) (q g)) (dr : Rat) : Rejection q V f g (sideGap x) dr := by
  have he (u : Wt × Wt × Wt) (hu : u∈edges3) :
      EdgeFails (q g) (carry (q f) u.1) (carry (q f) u.2.1) (carry (q f) u.2.2) ∧
      EdgeFails (q f) (carry (q g) u.1) (carry (q g) u.2.1) (carry (q g) u.2.2) := by
    simp only [edges3,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · simpa only [carry_e0,carry_e1,carry_e2] using And.intro h.1 h.2.2.2.1
    · simpa only [carry_e0,carry_e1,carry_e2] using And.intro h.2.1 h.2.2.2.2.1
    · simpa only [carry_e0,carry_e1,carry_e2] using And.intro h.2.2.1 h.2.2.2.2.2
  intro u hu
  exact ⟨edge_rejection x q V f g u hu C hgap hgrid (he u hu).1 dr,
    edge_rejection x q V g f u hu C hgap (fun i hi => hgrid i hi.symm) (he u hu).2 dr⟩

theorem exterior_overlap_rejection (x : W) (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (V : Nat → Fin 3 → Q2) (f g : Nat) (hf : f<1797) (hg : g<1797)
    (hd : decode N e=true) (h : classifyPair (layoutTri P N e f) (layoutTri P N e g)=.overlap) :
    Rejection (nominalLayout P N e) V f g (sideGap x) (rowGap x) := by
  have hccf := nominal_layout_positive P N e hP hd f hf
  have hccg := nominal_layout_positive P N e hP hd g hg
  change classifyPair (corners3 (nominalLayout P N e f)) (corners3 (nominalLayout P N e g))=.overlap at h
  apply allFail_rejection x _ V f g (Grid latticeDen) (lattice_side_reserve x) _ (classifier_overlap_allFail _ _ hccf hccg h)
  intro i hi w hw
  exact weight_grid P N e hP i (by rcases hi with rfl|rfl <;> assumption) w hw

#print axioms exterior_overlap_rejection
end
end ConvexUnfolding.SectionK.ExteriorOverlap
