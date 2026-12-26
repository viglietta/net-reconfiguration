module

public import ConvexUnfolding.Nets.Unfoldings.FieldNormalize

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Inverse rigid normalization of the whole field and layout
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionI.TheoremT

theorem frameMap_transpose (u v : Point Rat) (ε : Rat) (hlen : sq v=sq u) (w : Point Rat) :
    (dot (frameMap u v ε (1,0)) w,dot (frameMap u v ε (0,1)) w)=frameMap v u ε w := by
  unfold frameMap
  rw [hlen]
  apply Prod.ext <;> unfold hinge dot det <;> grind

theorem pullVector_frameMap (s t : Triangle Rat) (hg : RootGram s t) (v : Point Rat) :
    pullVector s t v=frameMap (sub t.b t.a) (sub s.b s.a)
      (det (sub t.b t.a) (sub t.c t.a)/det (sub s.b s.a) (sub s.c s.a)) v :=
  frameMap_transpose _ _ _ hg.1 v

theorem pullVector_dot (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (u v : Point Rat) : dot (pullVector s t u) (pullVector s t v)=dot u v := by
  rw [pullVector_frameMap s t hg,pullVector_frameMap s t hg]
  apply frameMap_dot
  · rw [hg.1]
    exact nonzero_hinge_of_det (sub s.b s.a) (sub s.c s.a) hd
  · exact hg.1.symm
  · exact determinant_ratio_square (sub s.b s.a) (sub s.c s.a) (sub t.b t.a) (sub t.c t.a) hd hg

theorem pullVector_det (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (u v : Point Rat) : det (pullVector s t u) (pullVector s t v)=
      (orient t.a t.b t.c/orient s.a s.b s.c)*det u v := by
  rw [pullVector_frameMap s t hg,pullVector_frameMap s t hg]
  apply frameMap_det
  · rw [hg.1]
    exact nonzero_hinge_of_det (sub s.b s.a) (sub s.c s.a) hd
  · exact hg.1.symm

def inversePoint (s t : Triangle Rat) (x : Point Rat) : Point Rat :=
  add s.a (pullVector s t (sub x t.a))

theorem inversePoint_difference (s t : Triangle Rat) (x y : Point Rat) :
    sub (inversePoint s t x) (inversePoint s t y)=pullVector s t (sub x y) := by
  unfold inversePoint pullVector sub add dot
  apply Prod.ext <;> simp only <;> grind

theorem inversePoint_normalize (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (x : Point Rat) : inversePoint s t (normalize s t x)=x := by
  unfold inversePoint
  rw [← normalize_first s t,normalize_difference]
  change add s.a (pullVector s t (linearNormalize s t (sub x s.a)))=x
  rw [pullVector_linearNormalize s t hd hg]
  apply Prod.ext <;> unfold add sub <;> grind

def inverseLayout (s t : Triangle Rat) (q : Nat → Triangle Rat) : Nat → Triangle Rat :=
  fun i => mapTriangle (inversePoint s t) (q i)

def pulledField (s t : Triangle Rat) (U : Nat → Fin 3 → Point Rat) : Nat → Fin 3 → Point Rat :=
  fun i k => pullVector s t (U i k)

theorem firstOrder_pullback (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (q : Nat → Triangle Rat)
    (H : Nat → Fin 3 → Rat) (U : Nat → Fin 3 → Point Rat)
    (hU : FirstOrderField F parent left right q H U) :
    FirstOrderField F parent left right (inverseLayout s t q) H (pulledField s t U) := by
  refine ⟨?_,?_⟩
  · intro i h0 hi
    exact ⟨congrArg (pullVector s t) (hU.1 i h0 hi).1,
      congrArg (pullVector s t) (hU.1 i h0 hi).2⟩
  · intro i hi k l
    have hh := hU.2 i hi k l
    simp only [inverseLayout,corner_map,pulledField,inversePoint_difference,
      ← pullVector_sub,pullVector_dot s t hd hg,Rat.zero_mul,Rat.add_zero] at hh ⊢
    exact hh

#print axioms inversePoint_normalize
#print axioms firstOrder_pullback
end ConvexUnfolding.SectionJ.Development
