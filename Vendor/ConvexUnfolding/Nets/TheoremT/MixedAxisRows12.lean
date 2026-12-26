module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_3081_64_c0 : (List.range' 3081 16).all rowCheck=true := by decide +kernel

private theorem rows_3081_64_c1 : (List.range' 3097 16).all rowCheck=true := by decide +kernel

private theorem rows_3081_64_c2 : (List.range' 3113 16).all rowCheck=true := by decide +kernel

private theorem rows_3081_64_c3 : (List.range' 3129 16).all rowCheck=true := by decide +kernel

theorem rows_3081_64 : (List.range' 3081 64).all rowCheck=true :=
  FastTable.join _ 3081 16 48 rows_3081_64_c0
    (FastTable.join _ 3097 16 32 rows_3081_64_c1
    (FastTable.join _ 3113 16 16 rows_3081_64_c2
    (rows_3081_64_c3)))
private theorem rows_3145_64_c0 : (List.range' 3145 16).all rowCheck=true := by decide +kernel

private theorem rows_3145_64_c1 : (List.range' 3161 16).all rowCheck=true := by decide +kernel

private theorem rows_3145_64_c2 : (List.range' 3177 16).all rowCheck=true := by decide +kernel

private theorem rows_3145_64_c3 : (List.range' 3193 16).all rowCheck=true := by decide +kernel

theorem rows_3145_64 : (List.range' 3145 64).all rowCheck=true :=
  FastTable.join _ 3145 16 48 rows_3145_64_c0
    (FastTable.join _ 3161 16 32 rows_3145_64_c1
    (FastTable.join _ 3177 16 16 rows_3145_64_c2
    (rows_3145_64_c3)))
private theorem rows_3209_64_c0 : (List.range' 3209 16).all rowCheck=true := by decide +kernel

private theorem rows_3209_64_c1 : (List.range' 3225 16).all rowCheck=true := by decide +kernel

private theorem rows_3209_64_c2 : (List.range' 3241 16).all rowCheck=true := by decide +kernel

private theorem rows_3209_64_c3 : (List.range' 3257 16).all rowCheck=true := by decide +kernel

theorem rows_3209_64 : (List.range' 3209 64).all rowCheck=true :=
  FastTable.join _ 3209 16 48 rows_3209_64_c0
    (FastTable.join _ 3225 16 32 rows_3209_64_c1
    (FastTable.join _ 3241 16 16 rows_3209_64_c2
    (rows_3209_64_c3)))
private theorem rows_3273_64_c0 : (List.range' 3273 16).all rowCheck=true := by decide +kernel

private theorem rows_3273_64_c1 : (List.range' 3289 16).all rowCheck=true := by decide +kernel

private theorem rows_3273_64_c2 : (List.range' 3305 16).all rowCheck=true := by decide +kernel

private theorem rows_3273_64_c3 : (List.range' 3321 16).all rowCheck=true := by decide +kernel

theorem rows_3273_64 : (List.range' 3273 64).all rowCheck=true :=
  FastTable.join _ 3273 16 48 rows_3273_64_c0
    (FastTable.join _ 3289 16 32 rows_3273_64_c1
    (FastTable.join _ 3305 16 16 rows_3273_64_c2
    (rows_3273_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
