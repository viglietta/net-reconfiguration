module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_4105_64_c0 : (List.range' 4105 16).all rowCheck=true := by decide +kernel

private theorem rows_4105_64_c1 : (List.range' 4121 16).all rowCheck=true := by decide +kernel

private theorem rows_4105_64_c2 : (List.range' 4137 16).all rowCheck=true := by decide +kernel

private theorem rows_4105_64_c3 : (List.range' 4153 16).all rowCheck=true := by decide +kernel

theorem rows_4105_64 : (List.range' 4105 64).all rowCheck=true :=
  FastTable.join _ 4105 16 48 rows_4105_64_c0
    (FastTable.join _ 4121 16 32 rows_4105_64_c1
    (FastTable.join _ 4137 16 16 rows_4105_64_c2
    (rows_4105_64_c3)))
private theorem rows_4169_64_c0 : (List.range' 4169 16).all rowCheck=true := by decide +kernel

private theorem rows_4169_64_c1 : (List.range' 4185 16).all rowCheck=true := by decide +kernel

private theorem rows_4169_64_c2 : (List.range' 4201 16).all rowCheck=true := by decide +kernel

private theorem rows_4169_64_c3 : (List.range' 4217 16).all rowCheck=true := by decide +kernel

theorem rows_4169_64 : (List.range' 4169 64).all rowCheck=true :=
  FastTable.join _ 4169 16 48 rows_4169_64_c0
    (FastTable.join _ 4185 16 32 rows_4169_64_c1
    (FastTable.join _ 4201 16 16 rows_4169_64_c2
    (rows_4169_64_c3)))
private theorem rows_4233_64_c0 : (List.range' 4233 16).all rowCheck=true := by decide +kernel

private theorem rows_4233_64_c1 : (List.range' 4249 16).all rowCheck=true := by decide +kernel

private theorem rows_4233_64_c2 : (List.range' 4265 16).all rowCheck=true := by decide +kernel

private theorem rows_4233_64_c3 : (List.range' 4281 16).all rowCheck=true := by decide +kernel

theorem rows_4233_64 : (List.range' 4233 64).all rowCheck=true :=
  FastTable.join _ 4233 16 48 rows_4233_64_c0
    (FastTable.join _ 4249 16 32 rows_4233_64_c1
    (FastTable.join _ 4265 16 16 rows_4233_64_c2
    (rows_4233_64_c3)))
private theorem rows_4297_64_c0 : (List.range' 4297 16).all rowCheck=true := by decide +kernel

private theorem rows_4297_64_c1 : (List.range' 4313 16).all rowCheck=true := by decide +kernel

private theorem rows_4297_64_c2 : (List.range' 4329 16).all rowCheck=true := by decide +kernel

private theorem rows_4297_64_c3 : (List.range' 4345 16).all rowCheck=true := by decide +kernel

theorem rows_4297_64 : (List.range' 4297 64).all rowCheck=true :=
  FastTable.join _ 4297 16 48 rows_4297_64_c0
    (FastTable.join _ 4313 16 32 rows_4297_64_c1
    (FastTable.join _ 4329 16 16 rows_4297_64_c2
    (rows_4297_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
