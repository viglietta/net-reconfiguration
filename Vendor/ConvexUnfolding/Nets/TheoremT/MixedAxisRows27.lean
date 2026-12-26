module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_6921_64_c0 : (List.range' 6921 16).all rowCheck=true := by decide +kernel

private theorem rows_6921_64_c1 : (List.range' 6937 16).all rowCheck=true := by decide +kernel

private theorem rows_6921_64_c2 : (List.range' 6953 16).all rowCheck=true := by decide +kernel

private theorem rows_6921_64_c3 : (List.range' 6969 16).all rowCheck=true := by decide +kernel

theorem rows_6921_64 : (List.range' 6921 64).all rowCheck=true :=
  FastTable.join _ 6921 16 48 rows_6921_64_c0
    (FastTable.join _ 6937 16 32 rows_6921_64_c1
    (FastTable.join _ 6953 16 16 rows_6921_64_c2
    (rows_6921_64_c3)))
private theorem rows_6985_64_c0 : (List.range' 6985 16).all rowCheck=true := by decide +kernel

private theorem rows_6985_64_c1 : (List.range' 7001 16).all rowCheck=true := by decide +kernel

private theorem rows_6985_64_c2 : (List.range' 7017 16).all rowCheck=true := by decide +kernel

private theorem rows_6985_64_c3 : (List.range' 7033 16).all rowCheck=true := by decide +kernel

theorem rows_6985_64 : (List.range' 6985 64).all rowCheck=true :=
  FastTable.join _ 6985 16 48 rows_6985_64_c0
    (FastTable.join _ 7001 16 32 rows_6985_64_c1
    (FastTable.join _ 7017 16 16 rows_6985_64_c2
    (rows_6985_64_c3)))
private theorem rows_7049_64_c0 : (List.range' 7049 16).all rowCheck=true := by decide +kernel

private theorem rows_7049_64_c1 : (List.range' 7065 16).all rowCheck=true := by decide +kernel

private theorem rows_7049_64_c2 : (List.range' 7081 16).all rowCheck=true := by decide +kernel

private theorem rows_7049_64_c3 : (List.range' 7097 16).all rowCheck=true := by decide +kernel

theorem rows_7049_64 : (List.range' 7049 64).all rowCheck=true :=
  FastTable.join _ 7049 16 48 rows_7049_64_c0
    (FastTable.join _ 7065 16 32 rows_7049_64_c1
    (FastTable.join _ 7081 16 16 rows_7049_64_c2
    (rows_7049_64_c3)))
private theorem rows_7113_64_c0 : (List.range' 7113 16).all rowCheck=true := by decide +kernel

private theorem rows_7113_64_c1 : (List.range' 7129 16).all rowCheck=true := by decide +kernel

private theorem rows_7113_64_c2 : (List.range' 7145 16).all rowCheck=true := by decide +kernel

private theorem rows_7113_64_c3 : (List.range' 7161 16).all rowCheck=true := by decide +kernel

theorem rows_7113_64 : (List.range' 7113 64).all rowCheck=true :=
  FastTable.join _ 7113 16 48 rows_7113_64_c0
    (FastTable.join _ 7129 16 32 rows_7113_64_c1
    (FastTable.join _ 7145 16 16 rows_7113_64_c2
    (rows_7113_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
