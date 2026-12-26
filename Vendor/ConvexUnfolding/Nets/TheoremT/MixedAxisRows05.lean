module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_1289_64_c0 : (List.range' 1289 16).all rowCheck=true := by decide +kernel

private theorem rows_1289_64_c1 : (List.range' 1305 16).all rowCheck=true := by decide +kernel

private theorem rows_1289_64_c2 : (List.range' 1321 16).all rowCheck=true := by decide +kernel

private theorem rows_1289_64_c3 : (List.range' 1337 16).all rowCheck=true := by decide +kernel

theorem rows_1289_64 : (List.range' 1289 64).all rowCheck=true :=
  FastTable.join _ 1289 16 48 rows_1289_64_c0
    (FastTable.join _ 1305 16 32 rows_1289_64_c1
    (FastTable.join _ 1321 16 16 rows_1289_64_c2
    (rows_1289_64_c3)))
private theorem rows_1353_64_c0 : (List.range' 1353 16).all rowCheck=true := by decide +kernel

private theorem rows_1353_64_c1 : (List.range' 1369 16).all rowCheck=true := by decide +kernel

private theorem rows_1353_64_c2 : (List.range' 1385 16).all rowCheck=true := by decide +kernel

private theorem rows_1353_64_c3 : (List.range' 1401 16).all rowCheck=true := by decide +kernel

theorem rows_1353_64 : (List.range' 1353 64).all rowCheck=true :=
  FastTable.join _ 1353 16 48 rows_1353_64_c0
    (FastTable.join _ 1369 16 32 rows_1353_64_c1
    (FastTable.join _ 1385 16 16 rows_1353_64_c2
    (rows_1353_64_c3)))
private theorem rows_1417_64_c0 : (List.range' 1417 16).all rowCheck=true := by decide +kernel

private theorem rows_1417_64_c1 : (List.range' 1433 16).all rowCheck=true := by decide +kernel

private theorem rows_1417_64_c2 : (List.range' 1449 16).all rowCheck=true := by decide +kernel

private theorem rows_1417_64_c3 : (List.range' 1465 16).all rowCheck=true := by decide +kernel

theorem rows_1417_64 : (List.range' 1417 64).all rowCheck=true :=
  FastTable.join _ 1417 16 48 rows_1417_64_c0
    (FastTable.join _ 1433 16 32 rows_1417_64_c1
    (FastTable.join _ 1449 16 16 rows_1417_64_c2
    (rows_1417_64_c3)))
private theorem rows_1481_64_c0 : (List.range' 1481 16).all rowCheck=true := by decide +kernel

private theorem rows_1481_64_c1 : (List.range' 1497 16).all rowCheck=true := by decide +kernel

private theorem rows_1481_64_c2 : (List.range' 1513 16).all rowCheck=true := by decide +kernel

private theorem rows_1481_64_c3 : (List.range' 1529 16).all rowCheck=true := by decide +kernel

theorem rows_1481_64 : (List.range' 1481 64).all rowCheck=true :=
  FastTable.join _ 1481 16 48 rows_1481_64_c0
    (FastTable.join _ 1497 16 32 rows_1481_64_c1
    (FastTable.join _ 1513 16 16 rows_1481_64_c2
    (rows_1481_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
