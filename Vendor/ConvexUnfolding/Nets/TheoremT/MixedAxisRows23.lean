module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_5897_64_c0 : (List.range' 5897 16).all rowCheck=true := by decide +kernel

private theorem rows_5897_64_c1 : (List.range' 5913 16).all rowCheck=true := by decide +kernel

private theorem rows_5897_64_c2 : (List.range' 5929 16).all rowCheck=true := by decide +kernel

private theorem rows_5897_64_c3 : (List.range' 5945 16).all rowCheck=true := by decide +kernel

theorem rows_5897_64 : (List.range' 5897 64).all rowCheck=true :=
  FastTable.join _ 5897 16 48 rows_5897_64_c0
    (FastTable.join _ 5913 16 32 rows_5897_64_c1
    (FastTable.join _ 5929 16 16 rows_5897_64_c2
    (rows_5897_64_c3)))
private theorem rows_5961_64_c0 : (List.range' 5961 16).all rowCheck=true := by decide +kernel

private theorem rows_5961_64_c1 : (List.range' 5977 16).all rowCheck=true := by decide +kernel

private theorem rows_5961_64_c2 : (List.range' 5993 16).all rowCheck=true := by decide +kernel

private theorem rows_5961_64_c3 : (List.range' 6009 16).all rowCheck=true := by decide +kernel

theorem rows_5961_64 : (List.range' 5961 64).all rowCheck=true :=
  FastTable.join _ 5961 16 48 rows_5961_64_c0
    (FastTable.join _ 5977 16 32 rows_5961_64_c1
    (FastTable.join _ 5993 16 16 rows_5961_64_c2
    (rows_5961_64_c3)))
private theorem rows_6025_64_c0 : (List.range' 6025 16).all rowCheck=true := by decide +kernel

private theorem rows_6025_64_c1 : (List.range' 6041 16).all rowCheck=true := by decide +kernel

private theorem rows_6025_64_c2 : (List.range' 6057 16).all rowCheck=true := by decide +kernel

private theorem rows_6025_64_c3 : (List.range' 6073 16).all rowCheck=true := by decide +kernel

theorem rows_6025_64 : (List.range' 6025 64).all rowCheck=true :=
  FastTable.join _ 6025 16 48 rows_6025_64_c0
    (FastTable.join _ 6041 16 32 rows_6025_64_c1
    (FastTable.join _ 6057 16 16 rows_6025_64_c2
    (rows_6025_64_c3)))
private theorem rows_6089_64_c0 : (List.range' 6089 16).all rowCheck=true := by decide +kernel

private theorem rows_6089_64_c1 : (List.range' 6105 16).all rowCheck=true := by decide +kernel

private theorem rows_6089_64_c2 : (List.range' 6121 16).all rowCheck=true := by decide +kernel

private theorem rows_6089_64_c3 : (List.range' 6137 16).all rowCheck=true := by decide +kernel

theorem rows_6089_64 : (List.range' 6089 64).all rowCheck=true :=
  FastTable.join _ 6089 16 48 rows_6089_64_c0
    (FastTable.join _ 6105 16 32 rows_6089_64_c1
    (FastTable.join _ 6121 16 16 rows_6089_64_c2
    (rows_6089_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
