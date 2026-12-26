module

public import ConvexUnfolding.Nets.Unfoldings.DevelopmentPullback
public import ConvexUnfolding.Nets.Unfoldings.RowPullback

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Orientation and reference geometry in the inverse rigid frame
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionJ.Fib

def orderSign : Order → Rat
  | .abc | .bca | .cab => 1
  | .acb | .bac | .cba => -1

theorem orderSign_cases (p : Order) : orderSign p=1 ∨ orderSign p= -1 := by
  cases p <;> decide

theorem orient_permute_sign (p : Order) (q : Triangle Rat) :
    orient (permute p q).a (permute p q).b (permute p q).c=
      orderSign p*orient q.a q.b q.c := by
  cases p <;>
    simp only [permute,Order.first,Order.second,Order.third,corner,orderSign] <;>
    unfold orient <;> grind

theorem refGeometry_pullback (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (I : DeterministicTreeChecker.Input) (P : Nat → Fin 3 → Point Rat)
    (q : Nat → Triangle Rat) (hq : RefTreeGeometry I P q) :
    RefTreeGeometry I P (inverseLayout s t q) := by
  refine ⟨tree_map _ _ _ _ q (inversePoint s t) hq.1,?_,?_⟩
  · intro i hi k l
    simp only [inverseLayout,corner_map]
    rw [inversePoint_metric s t hd hg]
    exact hq.2.1 i hi k l
  · intro i h0 hi
    have hh := inversePoint_opposite s t hd hg _ _ _ _ (hq.2.2 i h0 hi)
    simp only [inverseLayout,corner_map]
    simpa only [mapTriangle] using hh

theorem inverse_permuted_positive (s t : Triangle Rat) (hd : Nondegenerate s)
    (hg : RootGram s t) (p : Order) (B L : Triangle Rat)
    (hsg : (0<orient B.a B.b B.c ∧ 0<orient L.a L.b L.c) ∨
      (orient B.a B.b B.c<0 ∧ orient L.a L.b L.c<0))
    (hL : 0<orient (permute p (mapTriangle (inversePoint s t) L)).a
      (permute p (mapTriangle (inversePoint s t) L)).b
      (permute p (mapTriangle (inversePoint s t) L)).c) :
    0<orient (permute p (mapTriangle (inversePoint s t) B)).a
      (permute p (mapTriangle (inversePoint s t) B)).b
      (permute p (mapTriangle (inversePoint s t) B)).c := by
  rw [orient_permute_sign] at hL ⊢
  change 0<orderSign p*orient (inversePoint s t L.a) (inversePoint s t L.b)
    (inversePoint s t L.c) at hL
  change 0<orderSign p*orient (inversePoint s t B.a) (inversePoint s t B.b)
    (inversePoint s t B.c)
  rw [inversePoint_orient s t hd hg] at hL ⊢
  rcases orderSign_cases p with hp|hp <;>
    rcases normalize_sign s t hd hg with he|he <;>
    rw [hp,he] at hL ⊢ <;> grind

#print axioms refGeometry_pullback
#print axioms inverse_permuted_positive
end ConvexUnfolding.SectionJ.Development
