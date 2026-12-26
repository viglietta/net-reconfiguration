module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Vertex ranges of the two reference patches
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 20000 in
theorem face_labels_checked : partCheck faceLabelsCheck 0 1797=true := by decide +kernel

theorem face_labels_check (f : Nat) (hf : f<1797) : faceLabelsCheck f=true :=
  List.all_eq_true.mp face_labels_checked f (List.mem_range'_1.mpr (by omega))

#print axioms face_labels_check
end ConvexUnfolding.SectionK.ExteriorAtlas
