module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_7689_64_c0 : (List.range' 7689 16).all rowCheck=true := by decide +kernel

private theorem rows_7689_64_c1 : (List.range' 7705 16).all rowCheck=true := by decide +kernel

private theorem rows_7689_64_c2 : (List.range' 7721 16).all rowCheck=true := by decide +kernel

private theorem rows_7689_64_c3 : (List.range' 7737 16).all rowCheck=true := by decide +kernel

theorem rows_7689_64 : (List.range' 7689 64).all rowCheck=true :=
  FastTable.join _ 7689 16 48 rows_7689_64_c0
    (FastTable.join _ 7705 16 32 rows_7689_64_c1
    (FastTable.join _ 7721 16 16 rows_7689_64_c2
    (rows_7689_64_c3)))
private theorem rows_7753_64_c0 : (List.range' 7753 16).all rowCheck=true := by decide +kernel

private theorem rows_7753_64_c1 : (List.range' 7769 16).all rowCheck=true := by decide +kernel

private theorem rows_7753_64_c2 : (List.range' 7785 16).all rowCheck=true := by decide +kernel

private theorem rows_7753_64_c3 : (List.range' 7801 16).all rowCheck=true := by decide +kernel

theorem rows_7753_64 : (List.range' 7753 64).all rowCheck=true :=
  FastTable.join _ 7753 16 48 rows_7753_64_c0
    (FastTable.join _ 7769 16 32 rows_7753_64_c1
    (FastTable.join _ 7785 16 16 rows_7753_64_c2
    (rows_7753_64_c3)))
private theorem rows_7817_64_c0 : (List.range' 7817 16).all rowCheck=true := by decide +kernel

private theorem rows_7817_64_c1 : (List.range' 7833 16).all rowCheck=true := by decide +kernel

private theorem rows_7817_64_c2 : (List.range' 7849 16).all rowCheck=true := by decide +kernel

private theorem rows_7817_64_c3 : (List.range' 7865 16).all rowCheck=true := by decide +kernel

theorem rows_7817_64 : (List.range' 7817 64).all rowCheck=true :=
  FastTable.join _ 7817 16 48 rows_7817_64_c0
    (FastTable.join _ 7833 16 32 rows_7817_64_c1
    (FastTable.join _ 7849 16 16 rows_7817_64_c2
    (rows_7817_64_c3)))
private theorem rows_7881_64_c0 : (List.range' 7881 16).all rowCheck=true := by decide +kernel

private theorem rows_7881_64_c1 : (List.range' 7897 16).all rowCheck=true := by decide +kernel

private theorem rows_7881_64_c2 : (List.range' 7913 16).all rowCheck=true := by decide +kernel

private theorem rows_7881_64_c3 : (List.range' 7929 16).all rowCheck=true := by decide +kernel

theorem rows_7881_64 : (List.range' 7881 64).all rowCheck=true :=
  FastTable.join _ 7881 16 48 rows_7881_64_c0
    (FastTable.join _ 7897 16 32 rows_7881_64_c1
    (FastTable.join _ 7913 16 16 rows_7881_64_c2
    (rows_7881_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
