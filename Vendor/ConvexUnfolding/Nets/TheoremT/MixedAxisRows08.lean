module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_2057_64_c0 : (List.range' 2057 16).all rowCheck=true := by decide +kernel

private theorem rows_2057_64_c1 : (List.range' 2073 16).all rowCheck=true := by decide +kernel

private theorem rows_2057_64_c2 : (List.range' 2089 16).all rowCheck=true := by decide +kernel

private theorem rows_2057_64_c3 : (List.range' 2105 16).all rowCheck=true := by decide +kernel

theorem rows_2057_64 : (List.range' 2057 64).all rowCheck=true :=
  FastTable.join _ 2057 16 48 rows_2057_64_c0
    (FastTable.join _ 2073 16 32 rows_2057_64_c1
    (FastTable.join _ 2089 16 16 rows_2057_64_c2
    (rows_2057_64_c3)))
private theorem rows_2121_64_c0 : (List.range' 2121 16).all rowCheck=true := by decide +kernel

private theorem rows_2121_64_c1 : (List.range' 2137 16).all rowCheck=true := by decide +kernel

private theorem rows_2121_64_c2 : (List.range' 2153 16).all rowCheck=true := by decide +kernel

private theorem rows_2121_64_c3 : (List.range' 2169 16).all rowCheck=true := by decide +kernel

theorem rows_2121_64 : (List.range' 2121 64).all rowCheck=true :=
  FastTable.join _ 2121 16 48 rows_2121_64_c0
    (FastTable.join _ 2137 16 32 rows_2121_64_c1
    (FastTable.join _ 2153 16 16 rows_2121_64_c2
    (rows_2121_64_c3)))
private theorem rows_2185_64_c0 : (List.range' 2185 16).all rowCheck=true := by decide +kernel

private theorem rows_2185_64_c1 : (List.range' 2201 16).all rowCheck=true := by decide +kernel

private theorem rows_2185_64_c2 : (List.range' 2217 16).all rowCheck=true := by decide +kernel

private theorem rows_2185_64_c3 : (List.range' 2233 16).all rowCheck=true := by decide +kernel

theorem rows_2185_64 : (List.range' 2185 64).all rowCheck=true :=
  FastTable.join _ 2185 16 48 rows_2185_64_c0
    (FastTable.join _ 2201 16 32 rows_2185_64_c1
    (FastTable.join _ 2217 16 16 rows_2185_64_c2
    (rows_2185_64_c3)))
private theorem rows_2249_64_c0 : (List.range' 2249 16).all rowCheck=true := by decide +kernel

private theorem rows_2249_64_c1 : (List.range' 2265 16).all rowCheck=true := by decide +kernel

private theorem rows_2249_64_c2 : (List.range' 2281 16).all rowCheck=true := by decide +kernel

private theorem rows_2249_64_c3 : (List.range' 2297 16).all rowCheck=true := by decide +kernel

theorem rows_2249_64 : (List.range' 2249 64).all rowCheck=true :=
  FastTable.join _ 2249 16 48 rows_2249_64_c0
    (FastTable.join _ 2265 16 32 rows_2249_64_c1
    (FastTable.join _ 2281 16 16 rows_2249_64_c2
    (rows_2249_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
