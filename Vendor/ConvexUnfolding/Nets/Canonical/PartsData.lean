module

public import ConvexUnfolding.Nets.Canonical.X1Layout

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Small root and B-component checks for the canonical exterior

These checks traverse the certified label table. They do not evaluate union-find
or repeatedly search its component lists. Their results will be used with a
symbolic proof of the component-index formula in `ConvexUnfolding.Nets.Canonical.Parts`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- The all-face forest has exactly these three certified roots. -/
theorem all_root_filter :
    (List.range 1797).filter (fun q => allV q && lk 64 DecodeData.L_all 0 q == q) =
      [0, 1, 141] := by
  decide +kernel

/-- The recorded 49-face component B is exactly the label-1 fibre. -/
theorem all_b_filter :
    (List.range 1797).filter (fun q => lk 64 DecodeData.L_all 0 q == 1) = bList := by
  decide +kernel

theorem all_root_labels :
    lk 64 DecodeData.L_all 0 0 = 0 ∧ lk 64 DecodeData.L_all 0 1 = 1 ∧
      lk 64 DecodeData.L_all 0 141 = 141 := by
  decide +kernel

theorem all_bridge_labels :
    (I0 (portIdx 0)).1 < 1797 ∧ (I0 (portIdx 1)).1 < 1797 ∧
      (I0 (portIdx 2)).1 < 1797 ∧
      lk 64 DecodeData.L_all 0 (I0 (portIdx 0)).1 = 1 ∧
      lk 64 DecodeData.L_all 0 (I0 (portIdx 1)).1 = 141 ∧
      lk 64 DecodeData.L_all 0 (I0 (portIdx 2)).1 = 0 := by
  decide +kernel

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.all_root_filter
#print axioms ConvexUnfolding.SectionJ.Canonical.all_b_filter
#print axioms ConvexUnfolding.SectionJ.Canonical.all_bridge_labels
