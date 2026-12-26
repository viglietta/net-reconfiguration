module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_4617_64_c0 : (List.range' 4617 16).all rowCheck=true := by decide +kernel

private theorem rows_4617_64_c1 : (List.range' 4633 16).all rowCheck=true := by decide +kernel

private theorem rows_4617_64_c2 : (List.range' 4649 16).all rowCheck=true := by decide +kernel

private theorem rows_4617_64_c3 : (List.range' 4665 16).all rowCheck=true := by decide +kernel

theorem rows_4617_64 : (List.range' 4617 64).all rowCheck=true :=
  FastTable.join _ 4617 16 48 rows_4617_64_c0
    (FastTable.join _ 4633 16 32 rows_4617_64_c1
    (FastTable.join _ 4649 16 16 rows_4617_64_c2
    (rows_4617_64_c3)))
private theorem rows_4681_64_c0 : (List.range' 4681 16).all rowCheck=true := by decide +kernel

private theorem rows_4681_64_c1 : (List.range' 4697 16).all rowCheck=true := by decide +kernel

private theorem rows_4681_64_c2 : (List.range' 4713 16).all rowCheck=true := by decide +kernel

private theorem rows_4681_64_c3 : (List.range' 4729 16).all rowCheck=true := by decide +kernel

theorem rows_4681_64 : (List.range' 4681 64).all rowCheck=true :=
  FastTable.join _ 4681 16 48 rows_4681_64_c0
    (FastTable.join _ 4697 16 32 rows_4681_64_c1
    (FastTable.join _ 4713 16 16 rows_4681_64_c2
    (rows_4681_64_c3)))
private theorem rows_4745_64_c0 : (List.range' 4745 16).all rowCheck=true := by decide +kernel

private theorem rows_4745_64_c1 : (List.range' 4761 16).all rowCheck=true := by decide +kernel

private theorem rows_4745_64_c2 : (List.range' 4777 16).all rowCheck=true := by decide +kernel

private theorem rows_4745_64_c3 : (List.range' 4793 16).all rowCheck=true := by decide +kernel

theorem rows_4745_64 : (List.range' 4745 64).all rowCheck=true :=
  FastTable.join _ 4745 16 48 rows_4745_64_c0
    (FastTable.join _ 4761 16 32 rows_4745_64_c1
    (FastTable.join _ 4777 16 16 rows_4745_64_c2
    (rows_4745_64_c3)))
private theorem rows_4809_64_c0 : (List.range' 4809 16).all rowCheck=true := by decide +kernel

private theorem rows_4809_64_c1 : (List.range' 4825 16).all rowCheck=true := by decide +kernel

private theorem rows_4809_64_c2 : (List.range' 4841 16).all rowCheck=true := by decide +kernel

private theorem rows_4809_64_c3 : (List.range' 4857 16).all rowCheck=true := by decide +kernel

theorem rows_4809_64 : (List.range' 4809 64).all rowCheck=true :=
  FastTable.join _ 4809 16 48 rows_4809_64_c0
    (FastTable.join _ 4825 16 32 rows_4809_64_c1
    (FastTable.join _ 4841 16 16 rows_4809_64_c2
    (rows_4809_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
