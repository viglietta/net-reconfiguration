module

public import ConvexUnfolding.Nets.Unfoldings.FieldPullback

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The global checker unfolding in the literal source frame
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
  ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI.TheoremT

theorem inversePoint_metric (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (a b : Point Rat) : sq (sub (inversePoint s t a) (inversePoint s t b))=sq (sub a b) := by
  rw [inversePoint_difference]
  exact pullVector_dot s t hd hg _ _

theorem inversePoint_orient (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (a b c : Point Rat) : orient (inversePoint s t a) (inversePoint s t b) (inversePoint s t c)=
      (orient t.a t.b t.c/orient s.a s.b s.c)*orient a b c := by
  change det (sub (inversePoint s t b) (inversePoint s t a))
    (sub (inversePoint s t c) (inversePoint s t a))=_
  rw [inversePoint_difference,inversePoint_difference,pullVector_det s t hd hg]
  rfl

theorem inversePoint_opposite (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (a b c d : Point Rat) (ho : Opposite a b c d) :
    Opposite (inversePoint s t a) (inversePoint s t b) (inversePoint s t c) (inversePoint s t d) := by
  have hsq := determinant_ratio_square (sub s.b s.a) (sub s.c s.a) (sub t.b t.a) (sub t.c t.a) hd hg
  have hsign : orient t.a t.b t.c/orient s.a s.b s.c=1 ∨
      orient t.a t.b t.c/orient s.a s.b s.c= -1 :=
    square_two_signs _ 1 (by simpa only [orient_as_det,Rat.mul_one] using hsq)
  unfold Opposite
  rw [inversePoint_orient s t hd hg,inversePoint_orient s t hd hg]
  unfold Opposite at ho
  rcases hsign with h|h <;> rw [h] <;> grind

theorem unfolding_pullback (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (I : DeterministicTreeChecker.Input) (q : Nat → Triangle Rat) (hq : Unfolding I q) :
    Unfolding I (inverseLayout s t q) := by
  refine ⟨tree_map _ _ _ _ q (inversePoint s t) hq.1,?_,?_⟩
  · intro i hi
    obtain ⟨ha,hb,hc⟩ := hq.2.1 i hi
    exact ⟨(inversePoint_metric s t hd hg (q i).b (q i).a).trans ha,
      (inversePoint_metric s t hd hg (q i).c (q i).a).trans hb,
      (inversePoint_metric s t hd hg (q i).b (q i).c).trans hc⟩
  · intro i h0 hi
    have hh := inversePoint_opposite s t hd hg _ _ _ _ (hq.2.2 i h0 hi)
    simp only [inverseLayout,corner_map]
    simpa only [mapTriangle] using hh

theorem inverseLayout_source_corners (N : Nat) (P : Nat → Point Rat) (q : Nat → Triangle Rat)
    (gi : Nat → Nat) (ord : Nat → Order) (s t : Triangle Rat)
    (hd : Nondegenerate s) (hg : RootGram s t)
    (hplace : ∀ f, f≤2*N → permute (ord f) (q (gi f))=
      mapTriangle (normalize s t) (SourceFlat.face N P f))
    (f : Nat) (hf : f≤2*N) (k : Fin 3) :
    corner (inverseLayout s t q (gi f)) ((ord f).index k)=P (SourceFlat.label N f k) := by
  have hh := congrArg (fun v => corner v k) (hplace f hf)
  rw [corner_permute,corner_map] at hh
  rw [inverseLayout,corner_map,hh,inversePoint_normalize s t hd hg,SourceFlat.corner_face]

#print axioms unfolding_pullback
#print axioms inverseLayout_source_corners
end ConvexUnfolding.SectionJ.Development
