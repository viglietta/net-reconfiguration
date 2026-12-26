module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_4361_64_c0 : (List.range' 4361 16).all rowCheck=true := by decide +kernel

private theorem rows_4361_64_c1 : (List.range' 4377 16).all rowCheck=true := by decide +kernel

private theorem rows_4361_64_c2 : (List.range' 4393 16).all rowCheck=true := by decide +kernel

private theorem rows_4361_64_c3 : (List.range' 4409 16).all rowCheck=true := by decide +kernel

theorem rows_4361_64 : (List.range' 4361 64).all rowCheck=true :=
  FastTable.join _ 4361 16 48 rows_4361_64_c0
    (FastTable.join _ 4377 16 32 rows_4361_64_c1
    (FastTable.join _ 4393 16 16 rows_4361_64_c2
    (rows_4361_64_c3)))
private theorem rows_4425_64_c0 : (List.range' 4425 16).all rowCheck=true := by decide +kernel

private theorem rows_4425_64_c1 : (List.range' 4441 16).all rowCheck=true := by decide +kernel

private theorem rows_4425_64_c2 : (List.range' 4457 16).all rowCheck=true := by decide +kernel

private theorem rows_4425_64_c3 : (List.range' 4473 16).all rowCheck=true := by decide +kernel

theorem rows_4425_64 : (List.range' 4425 64).all rowCheck=true :=
  FastTable.join _ 4425 16 48 rows_4425_64_c0
    (FastTable.join _ 4441 16 32 rows_4425_64_c1
    (FastTable.join _ 4457 16 16 rows_4425_64_c2
    (rows_4425_64_c3)))
private theorem rows_4489_64_c0 : (List.range' 4489 16).all rowCheck=true := by decide +kernel

private theorem rows_4489_64_c1 : (List.range' 4505 16).all rowCheck=true := by decide +kernel

private theorem rows_4489_64_c2 : (List.range' 4521 16).all rowCheck=true := by decide +kernel

private theorem rows_4489_64_c3 : (List.range' 4537 16).all rowCheck=true := by decide +kernel

theorem rows_4489_64 : (List.range' 4489 64).all rowCheck=true :=
  FastTable.join _ 4489 16 48 rows_4489_64_c0
    (FastTable.join _ 4505 16 32 rows_4489_64_c1
    (FastTable.join _ 4521 16 16 rows_4489_64_c2
    (rows_4489_64_c3)))
private theorem rows_4553_64_c0 : (List.range' 4553 16).all rowCheck=true := by decide +kernel

private theorem rows_4553_64_c1 : (List.range' 4569 16).all rowCheck=true := by decide +kernel

private theorem rows_4553_64_c2 : (List.range' 4585 16).all rowCheck=true := by decide +kernel

private theorem rows_4553_64_c3 : (List.range' 4601 16).all rowCheck=true := by decide +kernel

theorem rows_4553_64 : (List.range' 4553 64).all rowCheck=true :=
  FastTable.join _ 4553 16 48 rows_4553_64_c0
    (FastTable.join _ 4569 16 32 rows_4553_64_c1
    (FastTable.join _ 4585 16 16 rows_4553_64_c2
    (rows_4553_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
