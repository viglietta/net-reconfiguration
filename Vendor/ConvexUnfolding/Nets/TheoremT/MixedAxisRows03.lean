module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_777_64_c0 : (List.range' 777 16).all rowCheck=true := by decide +kernel

private theorem rows_777_64_c1 : (List.range' 793 16).all rowCheck=true := by decide +kernel

private theorem rows_777_64_c2 : (List.range' 809 16).all rowCheck=true := by decide +kernel

private theorem rows_777_64_c3 : (List.range' 825 16).all rowCheck=true := by decide +kernel

theorem rows_777_64 : (List.range' 777 64).all rowCheck=true :=
  FastTable.join _ 777 16 48 rows_777_64_c0
    (FastTable.join _ 793 16 32 rows_777_64_c1
    (FastTable.join _ 809 16 16 rows_777_64_c2
    (rows_777_64_c3)))
private theorem rows_841_64_c0 : (List.range' 841 16).all rowCheck=true := by decide +kernel

private theorem rows_841_64_c1 : (List.range' 857 16).all rowCheck=true := by decide +kernel

private theorem rows_841_64_c2 : (List.range' 873 16).all rowCheck=true := by decide +kernel

private theorem rows_841_64_c3 : (List.range' 889 16).all rowCheck=true := by decide +kernel

theorem rows_841_64 : (List.range' 841 64).all rowCheck=true :=
  FastTable.join _ 841 16 48 rows_841_64_c0
    (FastTable.join _ 857 16 32 rows_841_64_c1
    (FastTable.join _ 873 16 16 rows_841_64_c2
    (rows_841_64_c3)))
private theorem rows_905_64_c0 : (List.range' 905 16).all rowCheck=true := by decide +kernel

private theorem rows_905_64_c1 : (List.range' 921 16).all rowCheck=true := by decide +kernel

private theorem rows_905_64_c2 : (List.range' 937 16).all rowCheck=true := by decide +kernel

private theorem rows_905_64_c3 : (List.range' 953 16).all rowCheck=true := by decide +kernel

theorem rows_905_64 : (List.range' 905 64).all rowCheck=true :=
  FastTable.join _ 905 16 48 rows_905_64_c0
    (FastTable.join _ 921 16 32 rows_905_64_c1
    (FastTable.join _ 937 16 16 rows_905_64_c2
    (rows_905_64_c3)))
private theorem rows_969_64_c0 : (List.range' 969 16).all rowCheck=true := by decide +kernel

private theorem rows_969_64_c1 : (List.range' 985 16).all rowCheck=true := by decide +kernel

private theorem rows_969_64_c2 : (List.range' 1001 16).all rowCheck=true := by decide +kernel

private theorem rows_969_64_c3 : (List.range' 1017 16).all rowCheck=true := by decide +kernel

theorem rows_969_64 : (List.range' 969 64).all rowCheck=true :=
  FastTable.join _ 969 16 48 rows_969_64_c0
    (FastTable.join _ 985 16 32 rows_969_64_c1
    (FastTable.join _ 1001 16 16 rows_969_64_c2
    (rows_969_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
