module
public import ConvexUnfolding.Nets.Canonical.WFloorCache
public import ConvexUnfolding.Nets.Canonical.WFloorJointFast
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Exact integer row comparisons for the first groups of the positive pure slot.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.FloorRows
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem start8 : (List.range' 8 8).all floorChunk=true := by rw [← floorChunkF_eq]; decide +kernel
end
end ConvexUnfolding.SectionJ.Canonical.FloorRows
