module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_7945_32_c0 : (List.range' 7945 16).all rowCheck=true := by decide +kernel

private theorem rows_7945_32_c1 : (List.range' 7961 16).all rowCheck=true := by decide +kernel

theorem rows_7945_32 : (List.range' 7945 32).all rowCheck=true :=
  FastTable.join _ 7945 16 16 rows_7945_32_c0
    (rows_7945_32_c1)
end ConvexUnfolding.SectionK.MixedFaces
