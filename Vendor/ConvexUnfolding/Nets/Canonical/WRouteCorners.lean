module

public import ConvexUnfolding.Nets.Canonical.WHingeGraph
public import ConvexUnfolding.Nets.Unfoldings.RouteHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual W hinges correspond to parent edges of the canonical traversal
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionI.Fib.CT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.PropW.FlatBind ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

def wTraversalHinge (I : DeterministicTreeChecker.Input) (a b : Nat) : Prop :=
  ∃ i, 0<i ∧ i<I.length ∧
    ((a=DeterministicTreeChecker.parent I i ∧ b=i) ∨ (a=i ∧ b=DeterministicTreeChecker.parent I i))

private theorem w_traversal_swap (I : DeterministicTreeChecker.Input) (a b : Nat)
    (h : wTraversalHinge I a b) : wTraversalHinge I b a := by
  obtain ⟨i,hp,hi,h⟩ := h
  refine ⟨i,hp,hi,?_⟩
  rcases h with ⟨h0,h1⟩|⟨h0,h1⟩
  · exact Or.inr ⟨h1,h0⟩
  · exact Or.inl ⟨h1,h0⟩

theorem w_adjacent_route (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hr : RouteValid m mask (traversal m mask)) (a b : Nat) (adj : Adjacent m mask a b) :
    wTraversalHinge (trIn m mask) (sourceToOrder (traversal m mask) a) (sourceToOrder (traversal m mask) b) := by
  obtain ⟨e,he,hmk,ho⟩ := adj
  obtain ⟨i,hp,hi,h,_,_,_,_⟩ := retained_route_hinge m mask hm hr (fun _ => 0) e he hmk
  refine ⟨i,hp,hi,?_⟩
  rcases ho with ⟨h0,h1⟩|⟨h1,h0⟩
  · rwa [h0,h1] at h
  · rw [h0,h1] at h
    rcases h with ⟨h0,h1⟩|⟨h0,h1⟩
    · exact Or.inr ⟨h1,h0⟩
    · exact Or.inl ⟨h1,h0⟩

theorem w_retained_traversal (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (part : List Nat) (hp : part∈parts x) (a b : Nat) (ha : a∈part) (hb : b∈part)
    (hret : (a,b)∈Ext.retainedPairs (srcN x) CanB.e0 ∨ (b,a)∈Ext.retainedPairs (srcN x) CanB.e0) :
    wTraversalHinge (canonicalInput x part) (fullViewRecord x part a) (fullViewRecord x part b) := by
  let A := canonicalA x part
  let V := bodyView x A (canonicalG x)
  have hv := canonical_view_valid x src hx part hp
  rcases hret with h|h
  · exact w_adjacent_route V.1 V.2 hv.1 hv.2 _ _ (w_retained_adjacent x src hx part a b ha hb h)
  · exact w_traversal_swap _ _ _ (w_adjacent_route V.1 V.2 hv.1 hv.2 _ _ (w_retained_adjacent x src hx part b a hb ha h))

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_adjacent_route
#print axioms ConvexUnfolding.SectionJ.Canonical.w_retained_traversal
