module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_5385_64_c0 : (List.range' 5385 16).all rowCheck=true := by decide +kernel

private theorem rows_5385_64_c1 : (List.range' 5401 16).all rowCheck=true := by decide +kernel

private theorem rows_5385_64_c2 : (List.range' 5417 16).all rowCheck=true := by decide +kernel

private theorem rows_5385_64_c3 : (List.range' 5433 16).all rowCheck=true := by decide +kernel

theorem rows_5385_64 : (List.range' 5385 64).all rowCheck=true :=
  FastTable.join _ 5385 16 48 rows_5385_64_c0
    (FastTable.join _ 5401 16 32 rows_5385_64_c1
    (FastTable.join _ 5417 16 16 rows_5385_64_c2
    (rows_5385_64_c3)))
private theorem rows_5449_64_c0 : (List.range' 5449 16).all rowCheck=true := by decide +kernel

private theorem rows_5449_64_c1 : (List.range' 5465 16).all rowCheck=true := by decide +kernel

private theorem rows_5449_64_c2 : (List.range' 5481 16).all rowCheck=true := by decide +kernel

private theorem rows_5449_64_c3 : (List.range' 5497 16).all rowCheck=true := by decide +kernel

theorem rows_5449_64 : (List.range' 5449 64).all rowCheck=true :=
  FastTable.join _ 5449 16 48 rows_5449_64_c0
    (FastTable.join _ 5465 16 32 rows_5449_64_c1
    (FastTable.join _ 5481 16 16 rows_5449_64_c2
    (rows_5449_64_c3)))
private theorem rows_5513_64_c0 : (List.range' 5513 16).all rowCheck=true := by decide +kernel

private theorem rows_5513_64_c1 : (List.range' 5529 16).all rowCheck=true := by decide +kernel

private theorem rows_5513_64_c2 : (List.range' 5545 16).all rowCheck=true := by decide +kernel

private theorem rows_5513_64_c3 : (List.range' 5561 16).all rowCheck=true := by decide +kernel

theorem rows_5513_64 : (List.range' 5513 64).all rowCheck=true :=
  FastTable.join _ 5513 16 48 rows_5513_64_c0
    (FastTable.join _ 5529 16 32 rows_5513_64_c1
    (FastTable.join _ 5545 16 16 rows_5513_64_c2
    (rows_5513_64_c3)))
private theorem rows_5577_64_c0 : (List.range' 5577 16).all rowCheck=true := by decide +kernel

private theorem rows_5577_64_c1 : (List.range' 5593 16).all rowCheck=true := by decide +kernel

private theorem rows_5577_64_c2 : (List.range' 5609 16).all rowCheck=true := by decide +kernel

private theorem rows_5577_64_c3 : (List.range' 5625 16).all rowCheck=true := by decide +kernel

theorem rows_5577_64 : (List.range' 5577 64).all rowCheck=true :=
  FastTable.join _ 5577 16 48 rows_5577_64_c0
    (FastTable.join _ 5593 16 32 rows_5577_64_c1
    (FastTable.join _ 5609 16 16 rows_5577_64_c2
    (rows_5577_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
