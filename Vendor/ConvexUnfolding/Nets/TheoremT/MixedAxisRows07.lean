module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_1801_64_c0 : (List.range' 1801 16).all rowCheck=true := by decide +kernel

private theorem rows_1801_64_c1 : (List.range' 1817 16).all rowCheck=true := by decide +kernel

private theorem rows_1801_64_c2 : (List.range' 1833 16).all rowCheck=true := by decide +kernel

private theorem rows_1801_64_c3 : (List.range' 1849 16).all rowCheck=true := by decide +kernel

theorem rows_1801_64 : (List.range' 1801 64).all rowCheck=true :=
  FastTable.join _ 1801 16 48 rows_1801_64_c0
    (FastTable.join _ 1817 16 32 rows_1801_64_c1
    (FastTable.join _ 1833 16 16 rows_1801_64_c2
    (rows_1801_64_c3)))
private theorem rows_1865_64_c0 : (List.range' 1865 16).all rowCheck=true := by decide +kernel

private theorem rows_1865_64_c1 : (List.range' 1881 16).all rowCheck=true := by decide +kernel

private theorem rows_1865_64_c2 : (List.range' 1897 16).all rowCheck=true := by decide +kernel

private theorem rows_1865_64_c3 : (List.range' 1913 16).all rowCheck=true := by decide +kernel

theorem rows_1865_64 : (List.range' 1865 64).all rowCheck=true :=
  FastTable.join _ 1865 16 48 rows_1865_64_c0
    (FastTable.join _ 1881 16 32 rows_1865_64_c1
    (FastTable.join _ 1897 16 16 rows_1865_64_c2
    (rows_1865_64_c3)))
private theorem rows_1929_64_c0 : (List.range' 1929 16).all rowCheck=true := by decide +kernel

private theorem rows_1929_64_c1 : (List.range' 1945 16).all rowCheck=true := by decide +kernel

private theorem rows_1929_64_c2 : (List.range' 1961 16).all rowCheck=true := by decide +kernel

private theorem rows_1929_64_c3 : (List.range' 1977 16).all rowCheck=true := by decide +kernel

theorem rows_1929_64 : (List.range' 1929 64).all rowCheck=true :=
  FastTable.join _ 1929 16 48 rows_1929_64_c0
    (FastTable.join _ 1945 16 32 rows_1929_64_c1
    (FastTable.join _ 1961 16 16 rows_1929_64_c2
    (rows_1929_64_c3)))
private theorem rows_1993_64_c0 : (List.range' 1993 16).all rowCheck=true := by decide +kernel

private theorem rows_1993_64_c1 : (List.range' 2009 16).all rowCheck=true := by decide +kernel

private theorem rows_1993_64_c2 : (List.range' 2025 16).all rowCheck=true := by decide +kernel

private theorem rows_1993_64_c3 : (List.range' 2041 16).all rowCheck=true := by decide +kernel

theorem rows_1993_64 : (List.range' 1993 64).all rowCheck=true :=
  FastTable.join _ 1993 16 48 rows_1993_64_c0
    (FastTable.join _ 2009 16 32 rows_1993_64_c1
    (FastTable.join _ 2025 16 16 rows_1993_64_c2
    (rows_1993_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
