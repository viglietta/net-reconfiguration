module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_280_64_c0 : (List.range' 280 16).all rowCheck=true := by decide +kernel

private theorem rows_280_64_c1 : (List.range' 296 16).all rowCheck=true := by decide +kernel

private theorem rows_280_64_c2 : (List.range' 312 16).all rowCheck=true := by decide +kernel

private theorem rows_280_64_c3 : (List.range' 328 16).all rowCheck=true := by decide +kernel

theorem rows_280_64 : (List.range' 280 64).all rowCheck=true :=
  FastTable.join _ 280 16 48 rows_280_64_c0
    (FastTable.join _ 296 16 32 rows_280_64_c1
    (FastTable.join _ 312 16 16 rows_280_64_c2
    (rows_280_64_c3)))
private theorem rows_344_64_c0 : (List.range' 344 16).all rowCheck=true := by decide +kernel

private theorem rows_344_64_c1 : (List.range' 360 16).all rowCheck=true := by decide +kernel

private theorem rows_344_64_c2 : (List.range' 376 16).all rowCheck=true := by decide +kernel

private theorem rows_344_64_c3 : (List.range' 392 16).all rowCheck=true := by decide +kernel

theorem rows_344_64 : (List.range' 344 64).all rowCheck=true :=
  FastTable.join _ 344 16 48 rows_344_64_c0
    (FastTable.join _ 360 16 32 rows_344_64_c1
    (FastTable.join _ 376 16 16 rows_344_64_c2
    (rows_344_64_c3)))
private theorem rows_408_64_c0 : (List.range' 408 16).all rowCheck=true := by decide +kernel

private theorem rows_408_64_c1 : (List.range' 424 16).all rowCheck=true := by decide +kernel

private theorem rows_408_64_c2 : (List.range' 440 16).all rowCheck=true := by decide +kernel

private theorem rows_408_64_c3 : (List.range' 456 16).all rowCheck=true := by decide +kernel

theorem rows_408_64 : (List.range' 408 64).all rowCheck=true :=
  FastTable.join _ 408 16 48 rows_408_64_c0
    (FastTable.join _ 424 16 32 rows_408_64_c1
    (FastTable.join _ 440 16 16 rows_408_64_c2
    (rows_408_64_c3)))
private theorem rows_472_64_c0 : (List.range' 472 16).all rowCheck=true := by decide +kernel

private theorem rows_472_64_c1 : (List.range' 488 16).all rowCheck=true := by decide +kernel

private theorem rows_472_64_c2 : (List.range' 504 16).all rowCheck=true := by decide +kernel

private theorem rows_472_64_c3 : (List.range' 520 16).all rowCheck=true := by decide +kernel

theorem rows_472_64 : (List.range' 472 64).all rowCheck=true :=
  FastTable.join _ 472 16 48 rows_472_64_c0
    (FastTable.join _ 488 16 32 rows_472_64_c1
    (FastTable.join _ 504 16 16 rows_472_64_c2
    (rows_472_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
