module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_5129_64_c0 : (List.range' 5129 16).all rowCheck=true := by decide +kernel

private theorem rows_5129_64_c1 : (List.range' 5145 16).all rowCheck=true := by decide +kernel

private theorem rows_5129_64_c2 : (List.range' 5161 16).all rowCheck=true := by decide +kernel

private theorem rows_5129_64_c3 : (List.range' 5177 16).all rowCheck=true := by decide +kernel

theorem rows_5129_64 : (List.range' 5129 64).all rowCheck=true :=
  FastTable.join _ 5129 16 48 rows_5129_64_c0
    (FastTable.join _ 5145 16 32 rows_5129_64_c1
    (FastTable.join _ 5161 16 16 rows_5129_64_c2
    (rows_5129_64_c3)))
private theorem rows_5193_64_c0 : (List.range' 5193 16).all rowCheck=true := by decide +kernel

private theorem rows_5193_64_c1 : (List.range' 5209 16).all rowCheck=true := by decide +kernel

private theorem rows_5193_64_c2 : (List.range' 5225 16).all rowCheck=true := by decide +kernel

private theorem rows_5193_64_c3 : (List.range' 5241 16).all rowCheck=true := by decide +kernel

theorem rows_5193_64 : (List.range' 5193 64).all rowCheck=true :=
  FastTable.join _ 5193 16 48 rows_5193_64_c0
    (FastTable.join _ 5209 16 32 rows_5193_64_c1
    (FastTable.join _ 5225 16 16 rows_5193_64_c2
    (rows_5193_64_c3)))
private theorem rows_5257_64_c0 : (List.range' 5257 16).all rowCheck=true := by decide +kernel

private theorem rows_5257_64_c1 : (List.range' 5273 16).all rowCheck=true := by decide +kernel

private theorem rows_5257_64_c2 : (List.range' 5289 16).all rowCheck=true := by decide +kernel

private theorem rows_5257_64_c3 : (List.range' 5305 16).all rowCheck=true := by decide +kernel

theorem rows_5257_64 : (List.range' 5257 64).all rowCheck=true :=
  FastTable.join _ 5257 16 48 rows_5257_64_c0
    (FastTable.join _ 5273 16 32 rows_5257_64_c1
    (FastTable.join _ 5289 16 16 rows_5257_64_c2
    (rows_5257_64_c3)))
private theorem rows_5321_64_c0 : (List.range' 5321 16).all rowCheck=true := by decide +kernel

private theorem rows_5321_64_c1 : (List.range' 5337 16).all rowCheck=true := by decide +kernel

private theorem rows_5321_64_c2 : (List.range' 5353 16).all rowCheck=true := by decide +kernel

private theorem rows_5321_64_c3 : (List.range' 5369 16).all rowCheck=true := by decide +kernel

theorem rows_5321_64 : (List.range' 5321 64).all rowCheck=true :=
  FastTable.join _ 5321 16 48 rows_5321_64_c0
    (FastTable.join _ 5337 16 32 rows_5321_64_c1
    (FastTable.join _ 5353 16 16 rows_5321_64_c2
    (rows_5321_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
