module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_6665_64_c0 : (List.range' 6665 16).all rowCheck=true := by decide +kernel

private theorem rows_6665_64_c1 : (List.range' 6681 16).all rowCheck=true := by decide +kernel

private theorem rows_6665_64_c2 : (List.range' 6697 16).all rowCheck=true := by decide +kernel

private theorem rows_6665_64_c3 : (List.range' 6713 16).all rowCheck=true := by decide +kernel

theorem rows_6665_64 : (List.range' 6665 64).all rowCheck=true :=
  FastTable.join _ 6665 16 48 rows_6665_64_c0
    (FastTable.join _ 6681 16 32 rows_6665_64_c1
    (FastTable.join _ 6697 16 16 rows_6665_64_c2
    (rows_6665_64_c3)))
private theorem rows_6729_64_c0 : (List.range' 6729 16).all rowCheck=true := by decide +kernel

private theorem rows_6729_64_c1 : (List.range' 6745 16).all rowCheck=true := by decide +kernel

private theorem rows_6729_64_c2 : (List.range' 6761 16).all rowCheck=true := by decide +kernel

private theorem rows_6729_64_c3 : (List.range' 6777 16).all rowCheck=true := by decide +kernel

theorem rows_6729_64 : (List.range' 6729 64).all rowCheck=true :=
  FastTable.join _ 6729 16 48 rows_6729_64_c0
    (FastTable.join _ 6745 16 32 rows_6729_64_c1
    (FastTable.join _ 6761 16 16 rows_6729_64_c2
    (rows_6729_64_c3)))
private theorem rows_6793_64_c0 : (List.range' 6793 16).all rowCheck=true := by decide +kernel

private theorem rows_6793_64_c1 : (List.range' 6809 16).all rowCheck=true := by decide +kernel

private theorem rows_6793_64_c2 : (List.range' 6825 16).all rowCheck=true := by decide +kernel

private theorem rows_6793_64_c3 : (List.range' 6841 16).all rowCheck=true := by decide +kernel

theorem rows_6793_64 : (List.range' 6793 64).all rowCheck=true :=
  FastTable.join _ 6793 16 48 rows_6793_64_c0
    (FastTable.join _ 6809 16 32 rows_6793_64_c1
    (FastTable.join _ 6825 16 16 rows_6793_64_c2
    (rows_6793_64_c3)))
private theorem rows_6857_64_c0 : (List.range' 6857 16).all rowCheck=true := by decide +kernel

private theorem rows_6857_64_c1 : (List.range' 6873 16).all rowCheck=true := by decide +kernel

private theorem rows_6857_64_c2 : (List.range' 6889 16).all rowCheck=true := by decide +kernel

private theorem rows_6857_64_c3 : (List.range' 6905 16).all rowCheck=true := by decide +kernel

theorem rows_6857_64 : (List.range' 6857 64).all rowCheck=true :=
  FastTable.join _ 6857 16 48 rows_6857_64_c0
    (FastTable.join _ 6873 16 32 rows_6857_64_c1
    (FastTable.join _ 6889 16 16 rows_6857_64_c2
    (rows_6857_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
