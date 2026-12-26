module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_5641_64_c0 : (List.range' 5641 16).all rowCheck=true := by decide +kernel

private theorem rows_5641_64_c1 : (List.range' 5657 16).all rowCheck=true := by decide +kernel

private theorem rows_5641_64_c2 : (List.range' 5673 16).all rowCheck=true := by decide +kernel

private theorem rows_5641_64_c3 : (List.range' 5689 16).all rowCheck=true := by decide +kernel

theorem rows_5641_64 : (List.range' 5641 64).all rowCheck=true :=
  FastTable.join _ 5641 16 48 rows_5641_64_c0
    (FastTable.join _ 5657 16 32 rows_5641_64_c1
    (FastTable.join _ 5673 16 16 rows_5641_64_c2
    (rows_5641_64_c3)))
private theorem rows_5705_64_c0 : (List.range' 5705 16).all rowCheck=true := by decide +kernel

private theorem rows_5705_64_c1 : (List.range' 5721 16).all rowCheck=true := by decide +kernel

private theorem rows_5705_64_c2 : (List.range' 5737 16).all rowCheck=true := by decide +kernel

private theorem rows_5705_64_c3 : (List.range' 5753 16).all rowCheck=true := by decide +kernel

theorem rows_5705_64 : (List.range' 5705 64).all rowCheck=true :=
  FastTable.join _ 5705 16 48 rows_5705_64_c0
    (FastTable.join _ 5721 16 32 rows_5705_64_c1
    (FastTable.join _ 5737 16 16 rows_5705_64_c2
    (rows_5705_64_c3)))
private theorem rows_5769_64_c0 : (List.range' 5769 16).all rowCheck=true := by decide +kernel

private theorem rows_5769_64_c1 : (List.range' 5785 16).all rowCheck=true := by decide +kernel

private theorem rows_5769_64_c2 : (List.range' 5801 16).all rowCheck=true := by decide +kernel

private theorem rows_5769_64_c3 : (List.range' 5817 16).all rowCheck=true := by decide +kernel

theorem rows_5769_64 : (List.range' 5769 64).all rowCheck=true :=
  FastTable.join _ 5769 16 48 rows_5769_64_c0
    (FastTable.join _ 5785 16 32 rows_5769_64_c1
    (FastTable.join _ 5801 16 16 rows_5769_64_c2
    (rows_5769_64_c3)))
private theorem rows_5833_64_c0 : (List.range' 5833 16).all rowCheck=true := by decide +kernel

private theorem rows_5833_64_c1 : (List.range' 5849 16).all rowCheck=true := by decide +kernel

private theorem rows_5833_64_c2 : (List.range' 5865 16).all rowCheck=true := by decide +kernel

private theorem rows_5833_64_c3 : (List.range' 5881 16).all rowCheck=true := by decide +kernel

theorem rows_5833_64 : (List.range' 5833 64).all rowCheck=true :=
  FastTable.join _ 5833 16 48 rows_5833_64_c0
    (FastTable.join _ 5849 16 32 rows_5833_64_c1
    (FastTable.join _ 5865 16 16 rows_5833_64_c2
    (rows_5833_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
