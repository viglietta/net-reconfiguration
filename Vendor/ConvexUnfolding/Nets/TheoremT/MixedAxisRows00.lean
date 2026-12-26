module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_24_64_c0 : (List.range' 24 16).all rowCheck=true := by decide +kernel

private theorem rows_24_64_c1 : (List.range' 40 16).all rowCheck=true := by decide +kernel

private theorem rows_24_64_c2 : (List.range' 56 16).all rowCheck=true := by decide +kernel

private theorem rows_24_64_c3 : (List.range' 72 16).all rowCheck=true := by decide +kernel

theorem rows_24_64 : (List.range' 24 64).all rowCheck=true :=
  FastTable.join _ 24 16 48 rows_24_64_c0
    (FastTable.join _ 40 16 32 rows_24_64_c1
    (FastTable.join _ 56 16 16 rows_24_64_c2
    (rows_24_64_c3)))
private theorem rows_88_64_c0 : (List.range' 88 16).all rowCheck=true := by decide +kernel

private theorem rows_88_64_c1 : (List.range' 104 16).all rowCheck=true := by decide +kernel

private theorem rows_88_64_c2 : (List.range' 120 16).all rowCheck=true := by decide +kernel

private theorem rows_88_64_c3 : (List.range' 136 16).all rowCheck=true := by decide +kernel

theorem rows_88_64 : (List.range' 88 64).all rowCheck=true :=
  FastTable.join _ 88 16 48 rows_88_64_c0
    (FastTable.join _ 104 16 32 rows_88_64_c1
    (FastTable.join _ 120 16 16 rows_88_64_c2
    (rows_88_64_c3)))
private theorem rows_152_64_c0 : (List.range' 152 16).all rowCheck=true := by decide +kernel

private theorem rows_152_64_c1 : (List.range' 168 16).all rowCheck=true := by decide +kernel

private theorem rows_152_64_c2 : (List.range' 184 16).all rowCheck=true := by decide +kernel

private theorem rows_152_64_c3 : (List.range' 200 16).all rowCheck=true := by decide +kernel

theorem rows_152_64 : (List.range' 152 64).all rowCheck=true :=
  FastTable.join _ 152 16 48 rows_152_64_c0
    (FastTable.join _ 168 16 32 rows_152_64_c1
    (FastTable.join _ 184 16 16 rows_152_64_c2
    (rows_152_64_c3)))
private theorem rows_216_64_c0 : (List.range' 216 16).all rowCheck=true := by decide +kernel

private theorem rows_216_64_c1 : (List.range' 232 16).all rowCheck=true := by decide +kernel

private theorem rows_216_64_c2 : (List.range' 248 16).all rowCheck=true := by decide +kernel

private theorem rows_216_64_c3 : (List.range' 264 16).all rowCheck=true := by decide +kernel

theorem rows_216_64 : (List.range' 216 64).all rowCheck=true :=
  FastTable.join _ 216 16 48 rows_216_64_c0
    (FastTable.join _ 232 16 32 rows_216_64_c1
    (FastTable.join _ 248 16 16 rows_216_64_c2
    (rows_216_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
