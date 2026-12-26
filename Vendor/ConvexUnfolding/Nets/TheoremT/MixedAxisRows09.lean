module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_2313_64_c0 : (List.range' 2313 16).all rowCheck=true := by decide +kernel

private theorem rows_2313_64_c1 : (List.range' 2329 16).all rowCheck=true := by decide +kernel

private theorem rows_2313_64_c2 : (List.range' 2345 16).all rowCheck=true := by decide +kernel

private theorem rows_2313_64_c3 : (List.range' 2361 16).all rowCheck=true := by decide +kernel

theorem rows_2313_64 : (List.range' 2313 64).all rowCheck=true :=
  FastTable.join _ 2313 16 48 rows_2313_64_c0
    (FastTable.join _ 2329 16 32 rows_2313_64_c1
    (FastTable.join _ 2345 16 16 rows_2313_64_c2
    (rows_2313_64_c3)))
private theorem rows_2377_64_c0 : (List.range' 2377 16).all rowCheck=true := by decide +kernel

private theorem rows_2377_64_c1 : (List.range' 2393 16).all rowCheck=true := by decide +kernel

private theorem rows_2377_64_c2 : (List.range' 2409 16).all rowCheck=true := by decide +kernel

private theorem rows_2377_64_c3 : (List.range' 2425 16).all rowCheck=true := by decide +kernel

theorem rows_2377_64 : (List.range' 2377 64).all rowCheck=true :=
  FastTable.join _ 2377 16 48 rows_2377_64_c0
    (FastTable.join _ 2393 16 32 rows_2377_64_c1
    (FastTable.join _ 2409 16 16 rows_2377_64_c2
    (rows_2377_64_c3)))
private theorem rows_2441_64_c0 : (List.range' 2441 16).all rowCheck=true := by decide +kernel

private theorem rows_2441_64_c1 : (List.range' 2457 16).all rowCheck=true := by decide +kernel

private theorem rows_2441_64_c2 : (List.range' 2473 16).all rowCheck=true := by decide +kernel

private theorem rows_2441_64_c3 : (List.range' 2489 16).all rowCheck=true := by decide +kernel

theorem rows_2441_64 : (List.range' 2441 64).all rowCheck=true :=
  FastTable.join _ 2441 16 48 rows_2441_64_c0
    (FastTable.join _ 2457 16 32 rows_2441_64_c1
    (FastTable.join _ 2473 16 16 rows_2441_64_c2
    (rows_2441_64_c3)))
private theorem rows_2505_64_c0 : (List.range' 2505 16).all rowCheck=true := by decide +kernel

private theorem rows_2505_64_c1 : (List.range' 2521 16).all rowCheck=true := by decide +kernel

private theorem rows_2505_64_c2 : (List.range' 2537 16).all rowCheck=true := by decide +kernel

private theorem rows_2505_64_c3 : (List.range' 2553 16).all rowCheck=true := by decide +kernel

theorem rows_2505_64 : (List.range' 2505 64).all rowCheck=true :=
  FastTable.join _ 2505 16 48 rows_2505_64_c0
    (FastTable.join _ 2521 16 32 rows_2505_64_c1
    (FastTable.join _ 2537 16 16 rows_2505_64_c2
    (rows_2505_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
