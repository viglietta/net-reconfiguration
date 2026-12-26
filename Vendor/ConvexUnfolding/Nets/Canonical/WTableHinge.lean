module

public import ConvexUnfolding.Nets.Canonical.WRouteFieldGlue
public import ConvexUnfolding.Nets.Canonical.WHingeLabels

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Recovering the specified W hinge in the physical record field
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.TheoremT

noncomputable section

private theorem w_order_inj (p : Order) (a b : Fin 3) (h : p.index a=p.index b) : a=b := by
  simpa only [index_inverse] using congrArg p.inverse.index h

theorem w_common_reorder (F G : Fin 3 → Nat) (X Y U V : Fin 3 → Point Rat) (o p : Order)
    (h : ∃ a b c d, WCommonEdge F G X Y U V a b c d) :
    ∃ a b c d, WCommonEdge (fun k => F (o.inverse.index k)) (fun k => G (p.inverse.index k))
      (fun k => X (o.inverse.index k)) (fun k => Y (p.inverse.index k))
      (fun k => U (o.inverse.index k)) (fun k => V (p.inverse.index k)) a b c d := by
  obtain ⟨a,b,c,d,hab,hcd,h0,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨o.index a,o.index b,p.index c,p.index d,fun h => hab (w_order_inj _ _ _ h),fun h => hcd (w_order_inj _ _ _ h),?_⟩
  simp only [index_inverse,← index_remaining o a b hab,← index_remaining p c d hcd]
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

/-- This uses the particular W corner pairs named by the step, even when the actual
    BFS traverses the hinge in the reverse direction and permutes both triangles. -/
theorem w_field_on_named_step (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (part : List Nat) (hp : part∈parts x)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (fc : Nat → Tri3) (s : Step)
    (r t : Nat) (R T : Order) (ht : wTraversalHinge (canonicalInput x part) r t)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x part)
      (viewPoint x (canonicalA x part) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x part).length (DeterministicTreeChecker.parent (canonicalInput x part))
      (DeterministicTreeChecker.left (canonicalInput x part)) (DeterministicTreeChecker.right (canonicalInput x part))
      L (viewHeight x (canonicalA x part) (canonicalG x) o) U)
    (hr : ∀ k, viewLabel x (canonicalA x part) (canonicalG x) r k=wOriginalLabel x (cid fc (sG s) (R.index k).val))
    (ht' : ∀ k, viewLabel x (canonicalA x part) (canonicalG x) t k=wOriginalLabel x (cid fc (sF s) (T.index k).val))
    (hs : wLabelledHinge fc s=true) (hn : sG s≠sF s)
    (a b c d : Fin 3) (hka : a.val=sKa s) (hkb : b.val=sKb s) (hfa : c.val=sFa s) (hfb : d.val=sFb s) :
    let A := fun k => corner (L r) (R.inverse.index k)
    let B := fun k => corner (L t) (T.inverse.index k)
    A a=B c ∧ A b=B d ∧ U r (R.inverse.index a)=U t (T.inverse.index c) ∧
      U r (R.inverse.index b)=U t (T.inverse.index d) ∧
      Opposite (A a) (A b) (A (remaining a b)) (B (remaining c d)) := by
  intro A B
  let lab := viewLabel x (canonicalA x part) (canonicalG x)
  have h := w_common_reorder (lab r) (lab t) (corner (L r)) (corner (L t)) (U r) (U t) R T
    (w_canonical_hinge_field x src hx o part hp L U r t ht hL hU)
  have he (i j : Fin 3) : lab r (R.inverse.index i)=lab t (T.inverse.index j) ↔
      (i=a ∧ j=c) ∨ (i=b ∧ j=d) := by
    dsimp only [lab]
    rw [hr,ht',inverse_index,inverse_index,w_shared_hinge_labels x (LocalComb.srcN_pos x src hx) fc s hs hn _ _ i.isLt j.isLt]
    simp only [← hka,← hkb,← hfa,← hfb,Fin.val_inj]
  have hh := w_named_common_edge _ _ A B _ _ a b c d h he
  exact hh.2.2.2.2

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_field_on_named_step
