module
public import ConvexUnfolding.Nets.Fibers.StrainDecomposition
public import ConvexUnfolding.Nets.Fibers.CutHolonomy

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The curvature of a cyclic vertex star follows from the height strain on
its incident triangles. The labels may be those of the fixed exterior
or those of the complete triangulation with the source patch inserted.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootHelpers
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.PropW

theorem labelled_star_gram (P : Nat → Point Rat) (H : Nat → Rat)
    (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat) (z : Nat) (l : List Nat)
    (hcyc : Hol.Cyclic lf z l) (Q : Nat) (label : Nat → Fin 3 → Nat)
    (T : Nat → Triangle Rat) (g : Nat → Point Rat)
    (hpos : ∀ q k, corner (T q) k=P (label q k))
    (hnd : ∀ q, q<Q → Nondegenerate (T q))
    (hface : ∀ w∈l, ∀ q, q=lf z w ∨ q=lf w z →
      q<Q ∧ ∃ a b, a≠b ∧ label q a=z ∧ label q b=w)
    (hs : ∀ q, q<Q → ∀ a b, 2*dot (sub (P (label q b)) (P (label q a)))
      (sub (u q (label q b)) (u q (label q a)))=(H (label q b)-H (label q a))*(H (label q b)-H (label q a)))
    (hg : ∀ q, q<Q → ∀ a b, dot (g q) (sub (P (label q b)) (P (label q a)))=H (label q b)-H (label q a)) :
    Hol.kap P u lf z l=Hol.lsum l (fun w => det (g (lf w z)) (g (lf z w))/2) := by
  let U := fun q k => u q (label q k)
  let rot := fun q => SectionJ.Fib.strainRotation (T q) (U q) (g q)
  apply Hol.kap_gradient P u lf z l hcyc g rot
  · intro w hw
    obtain ⟨hq,a,b,hab,ha,hb⟩ := hface w hw (lf z w) (Or.inl rfl)
    have hn := hinge_length_nonzero _ _ _ (hingeView_nondegenerate _ a b hab (hnd _ hq))
    simpa only [hingeView,hpos,ha,hb] using hn
  · intro w hw q hd
    obtain ⟨hq,a,b,_,ha,hb⟩ := hface w hw q hd
    have h := SectionJ.Fib.face_strain_difference (T q) (U q) (fun k => H (label q k)) (g q) (hnd q hq)
      (fun i j => by simpa only [hpos,U] using hs q hq i j)
      (fun i j => by simpa only [hpos] using hg q hq i j) a b
    simpa only [U,rot,hpos,ha,hb] using h
  · intro w hw
    have same (q : Nat) (hq : q=lf z w ∨ q=lf w z) :
        dot (g q) (sub (P w) (P z))=H w-H z := by
      obtain ⟨hd,a,b,_,ha,hb⟩ := hface w hw q hq
      simpa only [ha,hb] using hg q hd a b
    exact (same _ (Or.inl rfl)).trans (same _ (Or.inr rfl)).symm

#print axioms labelled_star_gram
end ConvexUnfolding.SectionK.RootHelpers
