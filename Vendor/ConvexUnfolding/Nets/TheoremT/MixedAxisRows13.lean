module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_3337_64_c0 : (List.range' 3337 16).all rowCheck=true := by decide +kernel

private theorem rows_3337_64_c1 : (List.range' 3353 16).all rowCheck=true := by decide +kernel

private theorem rows_3337_64_c2 : (List.range' 3369 16).all rowCheck=true := by decide +kernel

private theorem rows_3337_64_c3 : (List.range' 3385 16).all rowCheck=true := by decide +kernel

theorem rows_3337_64 : (List.range' 3337 64).all rowCheck=true :=
  FastTable.join _ 3337 16 48 rows_3337_64_c0
    (FastTable.join _ 3353 16 32 rows_3337_64_c1
    (FastTable.join _ 3369 16 16 rows_3337_64_c2
    (rows_3337_64_c3)))
private theorem rows_3401_64_c0 : (List.range' 3401 16).all rowCheck=true := by decide +kernel

private theorem rows_3401_64_c1 : (List.range' 3417 16).all rowCheck=true := by decide +kernel

private theorem rows_3401_64_c2 : (List.range' 3433 16).all rowCheck=true := by decide +kernel

private theorem rows_3401_64_c3 : (List.range' 3449 16).all rowCheck=true := by decide +kernel

theorem rows_3401_64 : (List.range' 3401 64).all rowCheck=true :=
  FastTable.join _ 3401 16 48 rows_3401_64_c0
    (FastTable.join _ 3417 16 32 rows_3401_64_c1
    (FastTable.join _ 3433 16 16 rows_3401_64_c2
    (rows_3401_64_c3)))
private theorem rows_3465_64_c0 : (List.range' 3465 16).all rowCheck=true := by decide +kernel

private theorem rows_3465_64_c1 : (List.range' 3481 16).all rowCheck=true := by decide +kernel

private theorem rows_3465_64_c2 : (List.range' 3497 16).all rowCheck=true := by decide +kernel

private theorem rows_3465_64_c3 : (List.range' 3513 16).all rowCheck=true := by decide +kernel

theorem rows_3465_64 : (List.range' 3465 64).all rowCheck=true :=
  FastTable.join _ 3465 16 48 rows_3465_64_c0
    (FastTable.join _ 3481 16 32 rows_3465_64_c1
    (FastTable.join _ 3497 16 16 rows_3465_64_c2
    (rows_3465_64_c3)))
private theorem rows_3529_64_c0 : (List.range' 3529 16).all rowCheck=true := by decide +kernel

private theorem rows_3529_64_c1 : (List.range' 3545 16).all rowCheck=true := by decide +kernel

private theorem rows_3529_64_c2 : (List.range' 3561 16).all rowCheck=true := by decide +kernel

private theorem rows_3529_64_c3 : (List.range' 3577 16).all rowCheck=true := by decide +kernel

theorem rows_3529_64 : (List.range' 3529 64).all rowCheck=true :=
  FastTable.join _ 3529 16 48 rows_3529_64_c0
    (FastTable.join _ 3545 16 32 rows_3529_64_c1
    (FastTable.join _ 3561 16 16 rows_3529_64_c2
    (rows_3529_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
