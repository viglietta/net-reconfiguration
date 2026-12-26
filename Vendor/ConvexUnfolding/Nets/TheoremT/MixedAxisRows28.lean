module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_7177_64_c0 : (List.range' 7177 16).all rowCheck=true := by decide +kernel

private theorem rows_7177_64_c1 : (List.range' 7193 16).all rowCheck=true := by decide +kernel

private theorem rows_7177_64_c2 : (List.range' 7209 16).all rowCheck=true := by decide +kernel

private theorem rows_7177_64_c3 : (List.range' 7225 16).all rowCheck=true := by decide +kernel

theorem rows_7177_64 : (List.range' 7177 64).all rowCheck=true :=
  FastTable.join _ 7177 16 48 rows_7177_64_c0
    (FastTable.join _ 7193 16 32 rows_7177_64_c1
    (FastTable.join _ 7209 16 16 rows_7177_64_c2
    (rows_7177_64_c3)))
private theorem rows_7241_64_c0 : (List.range' 7241 16).all rowCheck=true := by decide +kernel

private theorem rows_7241_64_c1 : (List.range' 7257 16).all rowCheck=true := by decide +kernel

private theorem rows_7241_64_c2 : (List.range' 7273 16).all rowCheck=true := by decide +kernel

private theorem rows_7241_64_c3 : (List.range' 7289 16).all rowCheck=true := by decide +kernel

theorem rows_7241_64 : (List.range' 7241 64).all rowCheck=true :=
  FastTable.join _ 7241 16 48 rows_7241_64_c0
    (FastTable.join _ 7257 16 32 rows_7241_64_c1
    (FastTable.join _ 7273 16 16 rows_7241_64_c2
    (rows_7241_64_c3)))
private theorem rows_7305_64_c0 : (List.range' 7305 16).all rowCheck=true := by decide +kernel

private theorem rows_7305_64_c1 : (List.range' 7321 16).all rowCheck=true := by decide +kernel

private theorem rows_7305_64_c2 : (List.range' 7337 16).all rowCheck=true := by decide +kernel

private theorem rows_7305_64_c3 : (List.range' 7353 16).all rowCheck=true := by decide +kernel

theorem rows_7305_64 : (List.range' 7305 64).all rowCheck=true :=
  FastTable.join _ 7305 16 48 rows_7305_64_c0
    (FastTable.join _ 7321 16 32 rows_7305_64_c1
    (FastTable.join _ 7337 16 16 rows_7305_64_c2
    (rows_7305_64_c3)))
private theorem rows_7369_64_c0 : (List.range' 7369 16).all rowCheck=true := by decide +kernel

private theorem rows_7369_64_c1 : (List.range' 7385 16).all rowCheck=true := by decide +kernel

private theorem rows_7369_64_c2 : (List.range' 7401 16).all rowCheck=true := by decide +kernel

private theorem rows_7369_64_c3 : (List.range' 7417 16).all rowCheck=true := by decide +kernel

theorem rows_7369_64 : (List.range' 7369 64).all rowCheck=true :=
  FastTable.join _ 7369 16 48 rows_7369_64_c0
    (FastTable.join _ 7385 16 32 rows_7369_64_c1
    (FastTable.join _ 7401 16 16 rows_7369_64_c2
    (rows_7369_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
