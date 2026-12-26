module
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
theorem rows_0_24 : (List.range' 0 24).all rowCheck=true := by decide +kernel
theorem rows_561_24 : (List.range' 561 24).all rowCheck=true := by decide +kernel
#print axioms rows_561_24
end ConvexUnfolding.SectionK.MixedFaces
