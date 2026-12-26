module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_3593_64_c0 : (List.range' 3593 16).all rowCheck=true := by decide +kernel

private theorem rows_3593_64_c1 : (List.range' 3609 16).all rowCheck=true := by decide +kernel

private theorem rows_3593_64_c2 : (List.range' 3625 16).all rowCheck=true := by decide +kernel

private theorem rows_3593_64_c3 : (List.range' 3641 16).all rowCheck=true := by decide +kernel

theorem rows_3593_64 : (List.range' 3593 64).all rowCheck=true :=
  FastTable.join _ 3593 16 48 rows_3593_64_c0
    (FastTable.join _ 3609 16 32 rows_3593_64_c1
    (FastTable.join _ 3625 16 16 rows_3593_64_c2
    (rows_3593_64_c3)))
private theorem rows_3657_64_c0 : (List.range' 3657 16).all rowCheck=true := by decide +kernel

private theorem rows_3657_64_c1 : (List.range' 3673 16).all rowCheck=true := by decide +kernel

private theorem rows_3657_64_c2 : (List.range' 3689 16).all rowCheck=true := by decide +kernel

private theorem rows_3657_64_c3 : (List.range' 3705 16).all rowCheck=true := by decide +kernel

theorem rows_3657_64 : (List.range' 3657 64).all rowCheck=true :=
  FastTable.join _ 3657 16 48 rows_3657_64_c0
    (FastTable.join _ 3673 16 32 rows_3657_64_c1
    (FastTable.join _ 3689 16 16 rows_3657_64_c2
    (rows_3657_64_c3)))
private theorem rows_3721_64_c0 : (List.range' 3721 16).all rowCheck=true := by decide +kernel

private theorem rows_3721_64_c1 : (List.range' 3737 16).all rowCheck=true := by decide +kernel

private theorem rows_3721_64_c2 : (List.range' 3753 16).all rowCheck=true := by decide +kernel

private theorem rows_3721_64_c3 : (List.range' 3769 16).all rowCheck=true := by decide +kernel

theorem rows_3721_64 : (List.range' 3721 64).all rowCheck=true :=
  FastTable.join _ 3721 16 48 rows_3721_64_c0
    (FastTable.join _ 3737 16 32 rows_3721_64_c1
    (FastTable.join _ 3753 16 16 rows_3721_64_c2
    (rows_3721_64_c3)))
private theorem rows_3785_64_c0 : (List.range' 3785 16).all rowCheck=true := by decide +kernel

private theorem rows_3785_64_c1 : (List.range' 3801 16).all rowCheck=true := by decide +kernel

private theorem rows_3785_64_c2 : (List.range' 3817 16).all rowCheck=true := by decide +kernel

private theorem rows_3785_64_c3 : (List.range' 3833 16).all rowCheck=true := by decide +kernel

theorem rows_3785_64 : (List.range' 3785 64).all rowCheck=true :=
  FastTable.join _ 3785 16 48 rows_3785_64_c0
    (FastTable.join _ 3801 16 32 rows_3785_64_c1
    (FastTable.join _ 3817 16 16 rows_3785_64_c2
    (rows_3785_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
