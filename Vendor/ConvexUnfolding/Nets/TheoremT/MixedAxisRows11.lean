module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_2825_64_c0 : (List.range' 2825 16).all rowCheck=true := by decide +kernel

private theorem rows_2825_64_c1 : (List.range' 2841 16).all rowCheck=true := by decide +kernel

private theorem rows_2825_64_c2 : (List.range' 2857 16).all rowCheck=true := by decide +kernel

private theorem rows_2825_64_c3 : (List.range' 2873 16).all rowCheck=true := by decide +kernel

theorem rows_2825_64 : (List.range' 2825 64).all rowCheck=true :=
  FastTable.join _ 2825 16 48 rows_2825_64_c0
    (FastTable.join _ 2841 16 32 rows_2825_64_c1
    (FastTable.join _ 2857 16 16 rows_2825_64_c2
    (rows_2825_64_c3)))
private theorem rows_2889_64_c0 : (List.range' 2889 16).all rowCheck=true := by decide +kernel

private theorem rows_2889_64_c1 : (List.range' 2905 16).all rowCheck=true := by decide +kernel

private theorem rows_2889_64_c2 : (List.range' 2921 16).all rowCheck=true := by decide +kernel

private theorem rows_2889_64_c3 : (List.range' 2937 16).all rowCheck=true := by decide +kernel

theorem rows_2889_64 : (List.range' 2889 64).all rowCheck=true :=
  FastTable.join _ 2889 16 48 rows_2889_64_c0
    (FastTable.join _ 2905 16 32 rows_2889_64_c1
    (FastTable.join _ 2921 16 16 rows_2889_64_c2
    (rows_2889_64_c3)))
private theorem rows_2953_64_c0 : (List.range' 2953 16).all rowCheck=true := by decide +kernel

private theorem rows_2953_64_c1 : (List.range' 2969 16).all rowCheck=true := by decide +kernel

private theorem rows_2953_64_c2 : (List.range' 2985 16).all rowCheck=true := by decide +kernel

private theorem rows_2953_64_c3 : (List.range' 3001 16).all rowCheck=true := by decide +kernel

theorem rows_2953_64 : (List.range' 2953 64).all rowCheck=true :=
  FastTable.join _ 2953 16 48 rows_2953_64_c0
    (FastTable.join _ 2969 16 32 rows_2953_64_c1
    (FastTable.join _ 2985 16 16 rows_2953_64_c2
    (rows_2953_64_c3)))
private theorem rows_3017_64_c0 : (List.range' 3017 16).all rowCheck=true := by decide +kernel

private theorem rows_3017_64_c1 : (List.range' 3033 16).all rowCheck=true := by decide +kernel

private theorem rows_3017_64_c2 : (List.range' 3049 16).all rowCheck=true := by decide +kernel

private theorem rows_3017_64_c3 : (List.range' 3065 16).all rowCheck=true := by decide +kernel

theorem rows_3017_64 : (List.range' 3017 64).all rowCheck=true :=
  FastTable.join _ 3017 16 48 rows_3017_64_c0
    (FastTable.join _ 3033 16 32 rows_3017_64_c1
    (FastTable.join _ 3049 16 16 rows_3017_64_c2
    (rows_3017_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
