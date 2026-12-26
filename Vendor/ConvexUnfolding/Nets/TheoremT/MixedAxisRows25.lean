module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_6409_64_c0 : (List.range' 6409 16).all rowCheck=true := by decide +kernel

private theorem rows_6409_64_c1 : (List.range' 6425 16).all rowCheck=true := by decide +kernel

private theorem rows_6409_64_c2 : (List.range' 6441 16).all rowCheck=true := by decide +kernel

private theorem rows_6409_64_c3 : (List.range' 6457 16).all rowCheck=true := by decide +kernel

theorem rows_6409_64 : (List.range' 6409 64).all rowCheck=true :=
  FastTable.join _ 6409 16 48 rows_6409_64_c0
    (FastTable.join _ 6425 16 32 rows_6409_64_c1
    (FastTable.join _ 6441 16 16 rows_6409_64_c2
    (rows_6409_64_c3)))
private theorem rows_6473_64_c0 : (List.range' 6473 16).all rowCheck=true := by decide +kernel

private theorem rows_6473_64_c1 : (List.range' 6489 16).all rowCheck=true := by decide +kernel

private theorem rows_6473_64_c2 : (List.range' 6505 16).all rowCheck=true := by decide +kernel

private theorem rows_6473_64_c3 : (List.range' 6521 16).all rowCheck=true := by decide +kernel

theorem rows_6473_64 : (List.range' 6473 64).all rowCheck=true :=
  FastTable.join _ 6473 16 48 rows_6473_64_c0
    (FastTable.join _ 6489 16 32 rows_6473_64_c1
    (FastTable.join _ 6505 16 16 rows_6473_64_c2
    (rows_6473_64_c3)))
private theorem rows_6537_64_c0 : (List.range' 6537 16).all rowCheck=true := by decide +kernel

private theorem rows_6537_64_c1 : (List.range' 6553 16).all rowCheck=true := by decide +kernel

private theorem rows_6537_64_c2 : (List.range' 6569 16).all rowCheck=true := by decide +kernel

private theorem rows_6537_64_c3 : (List.range' 6585 16).all rowCheck=true := by decide +kernel

theorem rows_6537_64 : (List.range' 6537 64).all rowCheck=true :=
  FastTable.join _ 6537 16 48 rows_6537_64_c0
    (FastTable.join _ 6553 16 32 rows_6537_64_c1
    (FastTable.join _ 6569 16 16 rows_6537_64_c2
    (rows_6537_64_c3)))
private theorem rows_6601_64_c0 : (List.range' 6601 16).all rowCheck=true := by decide +kernel

private theorem rows_6601_64_c1 : (List.range' 6617 16).all rowCheck=true := by decide +kernel

private theorem rows_6601_64_c2 : (List.range' 6633 16).all rowCheck=true := by decide +kernel

private theorem rows_6601_64_c3 : (List.range' 6649 16).all rowCheck=true := by decide +kernel

theorem rows_6601_64 : (List.range' 6601 64).all rowCheck=true :=
  FastTable.join _ 6601 16 48 rows_6601_64_c0
    (FastTable.join _ 6617 16 32 rows_6601_64_c1
    (FastTable.join _ 6633 16 16 rows_6601_64_c2
    (rows_6601_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
