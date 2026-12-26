module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_3849_64_c0 : (List.range' 3849 16).all rowCheck=true := by decide +kernel

private theorem rows_3849_64_c1 : (List.range' 3865 16).all rowCheck=true := by decide +kernel

private theorem rows_3849_64_c2 : (List.range' 3881 16).all rowCheck=true := by decide +kernel

private theorem rows_3849_64_c3 : (List.range' 3897 16).all rowCheck=true := by decide +kernel

theorem rows_3849_64 : (List.range' 3849 64).all rowCheck=true :=
  FastTable.join _ 3849 16 48 rows_3849_64_c0
    (FastTable.join _ 3865 16 32 rows_3849_64_c1
    (FastTable.join _ 3881 16 16 rows_3849_64_c2
    (rows_3849_64_c3)))
private theorem rows_3913_64_c0 : (List.range' 3913 16).all rowCheck=true := by decide +kernel

private theorem rows_3913_64_c1 : (List.range' 3929 16).all rowCheck=true := by decide +kernel

private theorem rows_3913_64_c2 : (List.range' 3945 16).all rowCheck=true := by decide +kernel

private theorem rows_3913_64_c3 : (List.range' 3961 16).all rowCheck=true := by decide +kernel

theorem rows_3913_64 : (List.range' 3913 64).all rowCheck=true :=
  FastTable.join _ 3913 16 48 rows_3913_64_c0
    (FastTable.join _ 3929 16 32 rows_3913_64_c1
    (FastTable.join _ 3945 16 16 rows_3913_64_c2
    (rows_3913_64_c3)))
private theorem rows_3977_64_c0 : (List.range' 3977 16).all rowCheck=true := by decide +kernel

private theorem rows_3977_64_c1 : (List.range' 3993 16).all rowCheck=true := by decide +kernel

private theorem rows_3977_64_c2 : (List.range' 4009 16).all rowCheck=true := by decide +kernel

private theorem rows_3977_64_c3 : (List.range' 4025 16).all rowCheck=true := by decide +kernel

theorem rows_3977_64 : (List.range' 3977 64).all rowCheck=true :=
  FastTable.join _ 3977 16 48 rows_3977_64_c0
    (FastTable.join _ 3993 16 32 rows_3977_64_c1
    (FastTable.join _ 4009 16 16 rows_3977_64_c2
    (rows_3977_64_c3)))
private theorem rows_4041_64_c0 : (List.range' 4041 16).all rowCheck=true := by decide +kernel

private theorem rows_4041_64_c1 : (List.range' 4057 16).all rowCheck=true := by decide +kernel

private theorem rows_4041_64_c2 : (List.range' 4073 16).all rowCheck=true := by decide +kernel

private theorem rows_4041_64_c3 : (List.range' 4089 16).all rowCheck=true := by decide +kernel

theorem rows_4041_64 : (List.range' 4041 64).all rowCheck=true :=
  FastTable.join _ 4041 16 48 rows_4041_64_c0
    (FastTable.join _ 4057 16 32 rows_4041_64_c1
    (FastTable.join _ 4073 16 16 rows_4041_64_c2
    (rows_4041_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
