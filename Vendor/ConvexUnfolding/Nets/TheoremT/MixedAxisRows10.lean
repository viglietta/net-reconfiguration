module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_2569_64_c0 : (List.range' 2569 16).all rowCheck=true := by decide +kernel

private theorem rows_2569_64_c1 : (List.range' 2585 16).all rowCheck=true := by decide +kernel

private theorem rows_2569_64_c2 : (List.range' 2601 16).all rowCheck=true := by decide +kernel

private theorem rows_2569_64_c3 : (List.range' 2617 16).all rowCheck=true := by decide +kernel

theorem rows_2569_64 : (List.range' 2569 64).all rowCheck=true :=
  FastTable.join _ 2569 16 48 rows_2569_64_c0
    (FastTable.join _ 2585 16 32 rows_2569_64_c1
    (FastTable.join _ 2601 16 16 rows_2569_64_c2
    (rows_2569_64_c3)))
private theorem rows_2633_64_c0 : (List.range' 2633 16).all rowCheck=true := by decide +kernel

private theorem rows_2633_64_c1 : (List.range' 2649 16).all rowCheck=true := by decide +kernel

private theorem rows_2633_64_c2 : (List.range' 2665 16).all rowCheck=true := by decide +kernel

private theorem rows_2633_64_c3 : (List.range' 2681 16).all rowCheck=true := by decide +kernel

theorem rows_2633_64 : (List.range' 2633 64).all rowCheck=true :=
  FastTable.join _ 2633 16 48 rows_2633_64_c0
    (FastTable.join _ 2649 16 32 rows_2633_64_c1
    (FastTable.join _ 2665 16 16 rows_2633_64_c2
    (rows_2633_64_c3)))
private theorem rows_2697_64_c0 : (List.range' 2697 16).all rowCheck=true := by decide +kernel

private theorem rows_2697_64_c1 : (List.range' 2713 16).all rowCheck=true := by decide +kernel

private theorem rows_2697_64_c2 : (List.range' 2729 16).all rowCheck=true := by decide +kernel

private theorem rows_2697_64_c3 : (List.range' 2745 16).all rowCheck=true := by decide +kernel

theorem rows_2697_64 : (List.range' 2697 64).all rowCheck=true :=
  FastTable.join _ 2697 16 48 rows_2697_64_c0
    (FastTable.join _ 2713 16 32 rows_2697_64_c1
    (FastTable.join _ 2729 16 16 rows_2697_64_c2
    (rows_2697_64_c3)))
private theorem rows_2761_64_c0 : (List.range' 2761 16).all rowCheck=true := by decide +kernel

private theorem rows_2761_64_c1 : (List.range' 2777 16).all rowCheck=true := by decide +kernel

private theorem rows_2761_64_c2 : (List.range' 2793 16).all rowCheck=true := by decide +kernel

private theorem rows_2761_64_c3 : (List.range' 2809 16).all rowCheck=true := by decide +kernel

theorem rows_2761_64 : (List.range' 2761 64).all rowCheck=true :=
  FastTable.join _ 2761 16 48 rows_2761_64_c0
    (FastTable.join _ 2777 16 32 rows_2761_64_c1
    (FastTable.join _ 2793 16 16 rows_2761_64_c2
    (rows_2761_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
