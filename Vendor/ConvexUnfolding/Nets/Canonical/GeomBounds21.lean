module

public import ConvexUnfolding.Nets.Canonical.GeomBoundsFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Fixed canonical geometry bounds

Every inequality concerns the unchanged inherited canonical triangle table.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem geometry_bounds_21 : (List.range' 1344 64).all geometryCheck=true := by
  rw [← geometryCheckF_eq]; decide +kernel

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.geometry_bounds_21
