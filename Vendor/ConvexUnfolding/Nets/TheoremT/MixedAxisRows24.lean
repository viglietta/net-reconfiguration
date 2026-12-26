module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_6153_64_c0 : (List.range' 6153 16).all rowCheck=true := by decide +kernel

private theorem rows_6153_64_c1 : (List.range' 6169 16).all rowCheck=true := by decide +kernel

private theorem rows_6153_64_c2 : (List.range' 6185 16).all rowCheck=true := by decide +kernel

private theorem rows_6153_64_c3 : (List.range' 6201 16).all rowCheck=true := by decide +kernel

theorem rows_6153_64 : (List.range' 6153 64).all rowCheck=true :=
  FastTable.join _ 6153 16 48 rows_6153_64_c0
    (FastTable.join _ 6169 16 32 rows_6153_64_c1
    (FastTable.join _ 6185 16 16 rows_6153_64_c2
    (rows_6153_64_c3)))
private theorem rows_6217_64_c0 : (List.range' 6217 16).all rowCheck=true := by decide +kernel

private theorem rows_6217_64_c1 : (List.range' 6233 16).all rowCheck=true := by decide +kernel

private theorem rows_6217_64_c2 : (List.range' 6249 16).all rowCheck=true := by decide +kernel

private theorem rows_6217_64_c3 : (List.range' 6265 16).all rowCheck=true := by decide +kernel

theorem rows_6217_64 : (List.range' 6217 64).all rowCheck=true :=
  FastTable.join _ 6217 16 48 rows_6217_64_c0
    (FastTable.join _ 6233 16 32 rows_6217_64_c1
    (FastTable.join _ 6249 16 16 rows_6217_64_c2
    (rows_6217_64_c3)))
private theorem rows_6281_64_c0 : (List.range' 6281 16).all rowCheck=true := by decide +kernel

private theorem rows_6281_64_c1 : (List.range' 6297 16).all rowCheck=true := by decide +kernel

private theorem rows_6281_64_c2 : (List.range' 6313 16).all rowCheck=true := by decide +kernel

private theorem rows_6281_64_c3 : (List.range' 6329 16).all rowCheck=true := by decide +kernel

theorem rows_6281_64 : (List.range' 6281 64).all rowCheck=true :=
  FastTable.join _ 6281 16 48 rows_6281_64_c0
    (FastTable.join _ 6297 16 32 rows_6281_64_c1
    (FastTable.join _ 6313 16 16 rows_6281_64_c2
    (rows_6281_64_c3)))
private theorem rows_6345_64_c0 : (List.range' 6345 16).all rowCheck=true := by decide +kernel

private theorem rows_6345_64_c1 : (List.range' 6361 16).all rowCheck=true := by decide +kernel

private theorem rows_6345_64_c2 : (List.range' 6377 16).all rowCheck=true := by decide +kernel

private theorem rows_6345_64_c3 : (List.range' 6393 16).all rowCheck=true := by decide +kernel

theorem rows_6345_64 : (List.range' 6345 64).all rowCheck=true :=
  FastTable.join _ 6345 16 48 rows_6345_64_c0
    (FastTable.join _ 6361 16 32 rows_6345_64_c1
    (FastTable.join _ 6377 16 16 rows_6345_64_c2
    (rows_6345_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
