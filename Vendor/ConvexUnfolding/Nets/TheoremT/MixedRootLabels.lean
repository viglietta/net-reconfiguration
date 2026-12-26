module
public import ConvexUnfolding.Nets.Unfoldings.SourceFanLabels

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Shared root labels on original source and exterior faces
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development.SourceFlat

def NoCommonRoot (N f g : Nat) : Prop := ∀ a b : Fin 3,
  label N f a<3 → label N f a≠Labels.labelAt (F0 g) b

end ConvexUnfolding.SectionK.MixedFaces
