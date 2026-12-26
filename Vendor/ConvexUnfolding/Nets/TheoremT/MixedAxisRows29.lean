module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_7433_64_c0 : (List.range' 7433 16).all rowCheck=true := by decide +kernel

private theorem rows_7433_64_c1 : (List.range' 7449 16).all rowCheck=true := by decide +kernel

private theorem rows_7433_64_c2 : (List.range' 7465 16).all rowCheck=true := by decide +kernel

private theorem rows_7433_64_c3 : (List.range' 7481 16).all rowCheck=true := by decide +kernel

theorem rows_7433_64 : (List.range' 7433 64).all rowCheck=true :=
  FastTable.join _ 7433 16 48 rows_7433_64_c0
    (FastTable.join _ 7449 16 32 rows_7433_64_c1
    (FastTable.join _ 7465 16 16 rows_7433_64_c2
    (rows_7433_64_c3)))
private theorem rows_7497_64_c0 : (List.range' 7497 16).all rowCheck=true := by decide +kernel

private theorem rows_7497_64_c1 : (List.range' 7513 16).all rowCheck=true := by decide +kernel

private theorem rows_7497_64_c2 : (List.range' 7529 16).all rowCheck=true := by decide +kernel

private theorem rows_7497_64_c3 : (List.range' 7545 16).all rowCheck=true := by decide +kernel

theorem rows_7497_64 : (List.range' 7497 64).all rowCheck=true :=
  FastTable.join _ 7497 16 48 rows_7497_64_c0
    (FastTable.join _ 7513 16 32 rows_7497_64_c1
    (FastTable.join _ 7529 16 16 rows_7497_64_c2
    (rows_7497_64_c3)))
private theorem rows_7561_64_c0 : (List.range' 7561 16).all rowCheck=true := by decide +kernel

private theorem rows_7561_64_c1 : (List.range' 7577 16).all rowCheck=true := by decide +kernel

private theorem rows_7561_64_c2 : (List.range' 7593 16).all rowCheck=true := by decide +kernel

private theorem rows_7561_64_c3 : (List.range' 7609 16).all rowCheck=true := by decide +kernel

theorem rows_7561_64 : (List.range' 7561 64).all rowCheck=true :=
  FastTable.join _ 7561 16 48 rows_7561_64_c0
    (FastTable.join _ 7577 16 32 rows_7561_64_c1
    (FastTable.join _ 7593 16 16 rows_7561_64_c2
    (rows_7561_64_c3)))
private theorem rows_7625_64_c0 : (List.range' 7625 16).all rowCheck=true := by decide +kernel

private theorem rows_7625_64_c1 : (List.range' 7641 16).all rowCheck=true := by decide +kernel

private theorem rows_7625_64_c2 : (List.range' 7657 16).all rowCheck=true := by decide +kernel

private theorem rows_7625_64_c3 : (List.range' 7673 16).all rowCheck=true := by decide +kernel

theorem rows_7625_64 : (List.range' 7625 64).all rowCheck=true :=
  FastTable.join _ 7625 16 48 rows_7625_64_c0
    (FastTable.join _ 7641 16 32 rows_7625_64_c1
    (FastTable.join _ 7657 16 16 rows_7625_64_c2
    (rows_7625_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
