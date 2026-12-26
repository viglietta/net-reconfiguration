module

public import ConvexUnfolding.Nets.Unfoldings.SourcePlacement

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Pulling a first-order field into a common source frame
The transpose of the explicit
normalization's linear part transports edge strain back to literal
reference coordinates, including reflected root frames.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionI.TheoremT

def linearNormalize (s t : Triangle Rat) (v : Point Rat) : Point Rat :=
  frameMap (sub s.b s.a) (sub t.b t.a)
    (det (sub t.b t.a) (sub t.c t.a)/det (sub s.b s.a) (sub s.c s.a)) v

def pullVector (s t : Triangle Rat) (v : Point Rat) : Point Rat :=
  (dot (linearNormalize s t (1,0)) v,dot (linearNormalize s t (0,1)) v)

theorem pullVector_sub (s t : Triangle Rat) (u v : Point Rat) :
    pullVector s t (sub u v)=sub (pullVector s t u) (pullVector s t v) := by
  unfold pullVector sub dot
  apply Prod.ext <;> simp only <;> grind

theorem linearNormalize_adjoint (s t : Triangle Rat) (e v : Point Rat) :
    dot (linearNormalize s t e) v=dot e (pullVector s t v) := by
  unfold pullVector linearNormalize frameMap hinge det sq dot
  grind

theorem normalize_difference_adjoint (s t : Triangle Rat) (a b u v : Point Rat) :
    dot (sub (normalize s t b) (normalize s t a)) (sub v u)=
      dot (sub b a) (sub (pullVector s t v) (pullVector s t u)) := by
  rw [normalize_difference,← pullVector_sub]
  exact linearNormalize_adjoint s t (sub b a) (sub v u)

theorem linearNormalize_dot (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (u v : Point Rat) : dot (linearNormalize s t u) (linearNormalize s t v)=dot u v :=
  frameMap_dot _ _ _ _ _ (nonzero_hinge_of_det (sub s.b s.a) (sub s.c s.a) hd) hg.1
    (determinant_ratio_square (sub s.b s.a) (sub s.c s.a) (sub t.b t.a) (sub t.c t.a) hd hg)

theorem pullVector_linearNormalize (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (v : Point Rat) : pullVector s t (linearNormalize s t v)=v := by
  unfold pullVector
  rw [linearNormalize_dot s t hd hg,linearNormalize_dot s t hd hg]
  apply Prod.ext <;> unfold dot <;> grind

theorem normalized_face_strain (s t r q : Triangle Rat)
    (hplace : q=mapTriangle (normalize s t) r)
    (H : Fin 3 → Rat) (U : Fin 3 → Point Rat)
    (hstrain : ∀ k l : Fin 3,
      2*dot (sub (corner q l) (corner q k)) (sub (U l) (U k))=(H l-H k)*(H l-H k)) :
    ∀ k l : Fin 3,
      2*dot (sub (corner r l) (corner r k))
        (sub (pullVector s t (U l)) (pullVector s t (U k)))=(H l-H k)*(H l-H k) := by
  intro k l
  have h := hstrain k l
  rw [hplace,corner_map,corner_map,normalize_difference_adjoint] at h
  exact h

#print axioms pullVector_linearNormalize
#print axioms normalized_face_strain
end ConvexUnfolding.SectionJ.Development
