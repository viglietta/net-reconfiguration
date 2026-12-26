module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_536_25_c0 : (List.range' 536 16).all rowCheck=true := by decide +kernel

private theorem rows_536_25_c1 : (List.range' 552 9).all rowCheck=true := by decide +kernel

theorem rows_536_25 : (List.range' 536 25).all rowCheck=true :=
  FastTable.join _ 536 16 9 rows_536_25_c0
    (rows_536_25_c1)
private theorem rows_585_64_c0 : (List.range' 585 16).all rowCheck=true := by decide +kernel

private theorem rows_585_64_c1 : (List.range' 601 16).all rowCheck=true := by decide +kernel

private theorem rows_585_64_c2 : (List.range' 617 16).all rowCheck=true := by decide +kernel

private theorem rows_585_64_c3 : (List.range' 633 16).all rowCheck=true := by decide +kernel

theorem rows_585_64 : (List.range' 585 64).all rowCheck=true :=
  FastTable.join _ 585 16 48 rows_585_64_c0
    (FastTable.join _ 601 16 32 rows_585_64_c1
    (FastTable.join _ 617 16 16 rows_585_64_c2
    (rows_585_64_c3)))
private theorem rows_649_64_c0 : (List.range' 649 16).all rowCheck=true := by decide +kernel

private theorem rows_649_64_c1 : (List.range' 665 16).all rowCheck=true := by decide +kernel

private theorem rows_649_64_c2 : (List.range' 681 16).all rowCheck=true := by decide +kernel

private theorem rows_649_64_c3 : (List.range' 697 16).all rowCheck=true := by decide +kernel

theorem rows_649_64 : (List.range' 649 64).all rowCheck=true :=
  FastTable.join _ 649 16 48 rows_649_64_c0
    (FastTable.join _ 665 16 32 rows_649_64_c1
    (FastTable.join _ 681 16 16 rows_649_64_c2
    (rows_649_64_c3)))
private theorem rows_713_64_c0 : (List.range' 713 16).all rowCheck=true := by decide +kernel

private theorem rows_713_64_c1 : (List.range' 729 16).all rowCheck=true := by decide +kernel

private theorem rows_713_64_c2 : (List.range' 745 16).all rowCheck=true := by decide +kernel

private theorem rows_713_64_c3 : (List.range' 761 16).all rowCheck=true := by decide +kernel

theorem rows_713_64 : (List.range' 713 64).all rowCheck=true :=
  FastTable.join _ 713 16 48 rows_713_64_c0
    (FastTable.join _ 729 16 32 rows_713_64_c1
    (FastTable.join _ 745 16 16 rows_713_64_c2
    (rows_713_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
