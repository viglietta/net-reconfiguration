module

public import ConvexUnfolding.Nets.Canonical.ViewFieldStep
public import ConvexUnfolding.Nets.Unfoldings.FieldNormalize

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Converting the physical first-order field to integer W coordinates

The literal W layout stores `denB` times the physical coordinates. The
field in that layout is the pulled-back physical field divided by `denB`.
These reciprocal factors preserve the edge-strain equation exactly.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Development

noncomputable section

def wRawField (D : Rat) (s t : Triangle Rat) (v : Point Rat) : Point Rat :=
  smul (1/D) (pullVector s t v)

theorem w_scale_strain (D : Rat) (hD : D≠0) (x y u v : Point Rat) :
    dot (sub (smul D y) (smul D x)) (sub (smul (1/D) v) (smul (1/D) u))=
      dot (sub y x) (sub v u) := by
  have hd : D*(1/D)=1 := by grind
  unfold dot sub smul
  grind

/-- The signed W recurrence in the literal integer frame, after any common rigid normalization. -/
theorem w_frame_field_step (D : Rat) (hD : D≠0) (s t raw flat actual : Triangle Rat)
    (H : Fin 3 → Rat) (U : Fin 3 → Point Rat)
    (hr : raw=mapTriangle (smul D) flat) (ha : actual=mapTriangle (normalize s t) flat)
    (hn : Nondegenerate raw) (hs : ∀ k l, 2*dot (sub (corner actual l) (corner actual k))
      (sub (U l) (U k))=(H l-H k)*(H l-H k)) :
    ViewFieldStep raw H (fun k => wRawField D s t (U k)) := by
  apply viewFieldStep_of_strain raw H _ hn
  intro k l
  rw [hr,corner_map,corner_map]
  unfold wRawField
  rw [w_scale_strain D hD]
  exact normalized_face_strain s t flat actual ha H U hs k l

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_frame_field_step
