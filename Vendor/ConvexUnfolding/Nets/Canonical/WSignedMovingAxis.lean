module

public import ConvexUnfolding.Nets.Canonical.WMovingAxis

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Signed separating axes attached to either of two actual faces
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.TheoremT

def wSignedArea (X : Nat → Triangle Rat) (a b : Nat) (i j k l : Fin 3) (ownerB rev : Bool) : Rat :=
  let f := if ownerB then b else a
  let sg : Rat := if rev then -1 else 1
  sg*det (sub (corner (X f) l) (corner (X f) k)) (sub (corner (X b) j) (corner (X a) i))

def wSignedDiff (X : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (a b : Nat)
    (i j k l : Fin 3) (ownerB rev : Bool) : Rat :=
  let f := if ownerB then b else a
  let sg : Rat := if rev then -1 else 1
  sg*(det (sub (V f l) (V f k)) (sub (corner (X b) j) (corner (X a) i))+
    det (sub (corner (X f) l) (corner (X f) k)) (sub (V b j) (V a i)))

private theorem w_area_as_moving (X : Nat → Triangle Rat) (a b : Nat) (i j k l : Fin 3) (ownerB rev : Bool) :
    wSignedArea X a b i j k l ownerB rev=
      wMovingValue X (if ownerB then b else a) (if ownerB then a else b)
        (if ownerB then j else i) (if ownerB then i else j)
        (if ownerB=rev then k else l) (if ownerB=rev then l else k) := by
  cases ownerB <;> cases rev <;>
    simp only [wSignedArea,wMovingValue,ite_true,ite_false,reduceCtorEq,
      Rat.one_mul] <;> unfold det sub <;> grind

private theorem w_diff_as_moving (X : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (a b : Nat)
    (i j k l : Fin 3) (ownerB rev : Bool) :
    wSignedDiff X V a b i j k l ownerB rev=
      wMovingDerivative X V (if ownerB then b else a) (if ownerB then a else b)
        (if ownerB then j else i) (if ownerB then i else j)
        (if ownerB=rev then k else l) (if ownerB=rev then l else k) := by
  cases ownerB <;> cases rev <;>
    simp only [wSignedDiff,wMovingDerivative,ite_true,ite_false,reduceCtorEq,
      Rat.one_mul] <;> unfold det sub <;> grind

theorem w_cort_signed (n : Nat) (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (C Γ : Rat)
    (hc : CorTF n X L U (AdmW 4) C Γ) (a b : Nat) (ha : a<n) (hb : b<n) (i j k l : Fin 3)
    (ownerB rev : Bool) (h : C<wSignedArea L a b i j k l ownerB rev ∨
      (wSignedArea L a b i j k l ownerB rev=0 ∧ Γ<wSignedDiff L U a b i j k l ownerB rev)) :
    0<wSignedArea X a b i j k l ownerB rev := by
  rw [w_area_as_moving]
  simp only [w_area_as_moving,w_diff_as_moving] at h
  apply w_cort_moving n X L U C Γ hc _ _ _ _ _ _ _ _ h <;> cases ownerB <;> assumption

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_cort_signed
