module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_4873_64_c0 : (List.range' 4873 16).all rowCheck=true := by decide +kernel

private theorem rows_4873_64_c1 : (List.range' 4889 16).all rowCheck=true := by decide +kernel

private theorem rows_4873_64_c2 : (List.range' 4905 16).all rowCheck=true := by decide +kernel

private theorem rows_4873_64_c3 : (List.range' 4921 16).all rowCheck=true := by decide +kernel

theorem rows_4873_64 : (List.range' 4873 64).all rowCheck=true :=
  FastTable.join _ 4873 16 48 rows_4873_64_c0
    (FastTable.join _ 4889 16 32 rows_4873_64_c1
    (FastTable.join _ 4905 16 16 rows_4873_64_c2
    (rows_4873_64_c3)))
private theorem rows_4937_64_c0 : (List.range' 4937 16).all rowCheck=true := by decide +kernel

private theorem rows_4937_64_c1 : (List.range' 4953 16).all rowCheck=true := by decide +kernel

private theorem rows_4937_64_c2 : (List.range' 4969 16).all rowCheck=true := by decide +kernel

private theorem rows_4937_64_c3 : (List.range' 4985 16).all rowCheck=true := by decide +kernel

theorem rows_4937_64 : (List.range' 4937 64).all rowCheck=true :=
  FastTable.join _ 4937 16 48 rows_4937_64_c0
    (FastTable.join _ 4953 16 32 rows_4937_64_c1
    (FastTable.join _ 4969 16 16 rows_4937_64_c2
    (rows_4937_64_c3)))
private theorem rows_5001_64_c0 : (List.range' 5001 16).all rowCheck=true := by decide +kernel

private theorem rows_5001_64_c1 : (List.range' 5017 16).all rowCheck=true := by decide +kernel

private theorem rows_5001_64_c2 : (List.range' 5033 16).all rowCheck=true := by decide +kernel

private theorem rows_5001_64_c3 : (List.range' 5049 16).all rowCheck=true := by decide +kernel

theorem rows_5001_64 : (List.range' 5001 64).all rowCheck=true :=
  FastTable.join _ 5001 16 48 rows_5001_64_c0
    (FastTable.join _ 5017 16 32 rows_5001_64_c1
    (FastTable.join _ 5033 16 16 rows_5001_64_c2
    (rows_5001_64_c3)))
private theorem rows_5065_64_c0 : (List.range' 5065 16).all rowCheck=true := by decide +kernel

private theorem rows_5065_64_c1 : (List.range' 5081 16).all rowCheck=true := by decide +kernel

private theorem rows_5065_64_c2 : (List.range' 5097 16).all rowCheck=true := by decide +kernel

private theorem rows_5065_64_c3 : (List.range' 5113 16).all rowCheck=true := by decide +kernel

theorem rows_5065_64 : (List.range' 5065 64).all rowCheck=true :=
  FastTable.join _ 5065 16 48 rows_5065_64_c0
    (FastTable.join _ 5081 16 32 rows_5065_64_c1
    (FastTable.join _ 5097 16 16 rows_5065_64_c2
    (rows_5065_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
