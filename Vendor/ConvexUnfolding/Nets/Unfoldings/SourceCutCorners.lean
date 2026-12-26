module

public import ConvexUnfolding.Nets.Unfoldings.SourceCutArea

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Oriented corners and barycentric reserves at a bad-block cut
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.Fib.CP ConvexUnfolding.SectionG.SourcePatchLabels

def cyclicOrder (q : Order) : Prop := q=.abc ∨ q=.bca ∨ q=.cab

theorem root_cut_orders (N : Nat) (rest : Nat → Nat → Nat) (k r : Nat)
    (hk : k+2≤N) (hr : r=0 ∨ r=1) :
    let l := DS.lfP N rest (285+k) r
    let g := DS.lfP N rest r (285+k)
    l≤2*N ∧ g≤2*N ∧ l≠g ∧ ∃ a b : Order, cyclicOrder a ∧ cyclicOrder b ∧
      SourceFlat.label N l a.first=285+k ∧ SourceFlat.label N l a.second=r ∧
      SourceFlat.label N g b.first=r ∧ SourceFlat.label N g b.second=285+k := by
  have h0 : k<N := by omega
  have h1 : k+1<N := by omega
  rcases hr with rfl|rfl
  · dsimp only
    rw [DS.sf3 N rest k h0,ite_eq_left h1,DS.sf1 N rest k h0]
    refine ⟨by omega,by omega,by omega,.abc,.bca,Or.inl rfl,Or.inr (Or.inl rfl),?_,?_,?_,?_⟩
    all_goals simp [SourceFlat.label,SourceFlat.gen_left N (k+1) h1,SourceFlat.gen_left N k h0,
      SourceFlat.prev_next,Labels.labelAt,Order.first,Order.second]
  · dsimp only
    rw [DS.sf2 N rest k h0,DS.sf4 N rest k h0,ite_eq_left h1]
    refine ⟨by omega,by omega,by omega,.cab,.abc,Or.inr (Or.inr rfl),Or.inl rfl,?_,?_,?_,?_⟩
    all_goals simp [SourceFlat.label,SourceFlat.gen_right N (k+1) h1,SourceFlat.gen_right N k h0,
      SourceFlat.prev_next,Labels.labelAt,Order.first,Order.second]

def cornerOrder (o q : Order) : P3 := (o.index q.first,o.index q.second,o.index q.third)

theorem cornerOrder_perm (o q : Order) : Perm3 (cornerOrder o q) := by
  cases o <;> cases q <;> decide

theorem cornerOrder_pt (t : Triangle Rat) (o q : Order) :
    pt t (cornerOrder o q)=permute q (permute o t) := by
  change (⟨corner t (o.index q.first),corner t (o.index q.second),
    corner t (o.index q.third)⟩ : Triangle Rat)=
    ⟨corner (permute o t) q.first,corner (permute o t) q.second,corner (permute o t) q.third⟩
  simp only [corner_permute]

theorem cornerOrder_area (t : Triangle Rat) (o q : Order) (h : cyclicOrder q) :
    let u := pt t (cornerOrder o q)
    orient u.a u.b u.c=orient (permute o t).a (permute o t).b (permute o t).c := by
  rw [cornerOrder_pt]
  rcases h with rfl|rfl|rfl <;>
    simp [permute,Order.first,Order.second,Order.third,corner,orient] <;> grind

/-- The inward barycentric coordinates on the two non-cut sides are the
two coefficients of the point placed on the common cut segment. -/
theorem cut_two_sides (Lay : Nat → Triangle Rat) (f g : Nat) (s t : P3)
    (hs : Perm3 s) (ht : Perm3 t)
    (hab : (pt (Lay f) s).a=(pt (Lay g) t).b)
    (hba : (pt (Lay f) s).b=(pt (Lay g) t).a)
    (a b C : Rat) (hsum : a+b=1)
    (h0 : C < b*orient (pt (Lay f) s).a (pt (Lay f) s).b (pt (Lay f) s).c)
    (h1 : C < a*orient (pt (Lay f) s).a (pt (Lay f) s).b (pt (Lay f) s).c) :
    C < Dval Lay f g (place s H2W.e1) (place s H2W.e2) (place t (a,b,0)) ∧
    C < Dval Lay f g (place s H2W.e2) (place s H2W.e0) (place t (a,b,0)) := by
  let l := pt (Lay f) s
  let r := pt (Lay g) t
  have hcarry : carry r (a,b,0)=combination l b a 0 := by
    change l.a=r.b at hab
    change l.b=r.a at hba
    simp [carry,combination,←hab,←hba,Rat.add_comm]
  have hsum' : b+a+0=1 := by grind
  constructor
  · rw [H2W.dval_orient,←carry_pt _ _ hs,←carry_pt _ _ hs,←carry_pt _ _ ht,
      H2W.carry_e1,H2W.carry_e2]
    change C<orient l.b l.c (carry r (a,b,0))
    rw [hcarry,orient_bc_combination l b a 0 hsum']
    exact h0
  · rw [H2W.dval_orient,←carry_pt _ _ hs,←carry_pt _ _ hs,←carry_pt _ _ ht,
      H2W.carry_e2,H2W.carry_e0]
    change C<orient l.c l.a (carry r (a,b,0))
    rw [hcarry,orient_ca_combination l b a 0 hsum']
    exact h1

#print axioms root_cut_orders
#print axioms cut_two_sides
end ConvexUnfolding.SectionJ.Development.SourceCut
