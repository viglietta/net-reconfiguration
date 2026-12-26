module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_1033_64_c0 : (List.range' 1033 16).all rowCheck=true := by decide +kernel

private theorem rows_1033_64_c1 : (List.range' 1049 16).all rowCheck=true := by decide +kernel

private theorem rows_1033_64_c2 : (List.range' 1065 16).all rowCheck=true := by decide +kernel

private theorem rows_1033_64_c3 : (List.range' 1081 16).all rowCheck=true := by decide +kernel

theorem rows_1033_64 : (List.range' 1033 64).all rowCheck=true :=
  FastTable.join _ 1033 16 48 rows_1033_64_c0
    (FastTable.join _ 1049 16 32 rows_1033_64_c1
    (FastTable.join _ 1065 16 16 rows_1033_64_c2
    (rows_1033_64_c3)))
private theorem rows_1097_64_c0 : (List.range' 1097 16).all rowCheck=true := by decide +kernel

private theorem rows_1097_64_c1 : (List.range' 1113 16).all rowCheck=true := by decide +kernel

private theorem rows_1097_64_c2 : (List.range' 1129 16).all rowCheck=true := by decide +kernel

private theorem rows_1097_64_c3 : (List.range' 1145 16).all rowCheck=true := by decide +kernel

theorem rows_1097_64 : (List.range' 1097 64).all rowCheck=true :=
  FastTable.join _ 1097 16 48 rows_1097_64_c0
    (FastTable.join _ 1113 16 32 rows_1097_64_c1
    (FastTable.join _ 1129 16 16 rows_1097_64_c2
    (rows_1097_64_c3)))
private theorem rows_1161_64_c0 : (List.range' 1161 16).all rowCheck=true := by decide +kernel

private theorem rows_1161_64_c1 : (List.range' 1177 16).all rowCheck=true := by decide +kernel

private theorem rows_1161_64_c2 : (List.range' 1193 16).all rowCheck=true := by decide +kernel

private theorem rows_1161_64_c3 : (List.range' 1209 16).all rowCheck=true := by decide +kernel

theorem rows_1161_64 : (List.range' 1161 64).all rowCheck=true :=
  FastTable.join _ 1161 16 48 rows_1161_64_c0
    (FastTable.join _ 1177 16 32 rows_1161_64_c1
    (FastTable.join _ 1193 16 16 rows_1161_64_c2
    (rows_1161_64_c3)))
private theorem rows_1225_64_c0 : (List.range' 1225 16).all rowCheck=true := by decide +kernel

private theorem rows_1225_64_c1 : (List.range' 1241 16).all rowCheck=true := by decide +kernel

private theorem rows_1225_64_c2 : (List.range' 1257 16).all rowCheck=true := by decide +kernel

private theorem rows_1225_64_c3 : (List.range' 1273 16).all rowCheck=true := by decide +kernel

theorem rows_1225_64 : (List.range' 1225 64).all rowCheck=true :=
  FastTable.join _ 1225 16 48 rows_1225_64_c0
    (FastTable.join _ 1241 16 32 rows_1225_64_c1
    (FastTable.join _ 1257 16 16 rows_1225_64_c2
    (rows_1225_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
