module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.MixedAxisChecks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem rows_1545_64_c0 : (List.range' 1545 16).all rowCheck=true := by decide +kernel

private theorem rows_1545_64_c1 : (List.range' 1561 16).all rowCheck=true := by decide +kernel

private theorem rows_1545_64_c2 : (List.range' 1577 16).all rowCheck=true := by decide +kernel

private theorem rows_1545_64_c3 : (List.range' 1593 16).all rowCheck=true := by decide +kernel

theorem rows_1545_64 : (List.range' 1545 64).all rowCheck=true :=
  FastTable.join _ 1545 16 48 rows_1545_64_c0
    (FastTable.join _ 1561 16 32 rows_1545_64_c1
    (FastTable.join _ 1577 16 16 rows_1545_64_c2
    (rows_1545_64_c3)))
private theorem rows_1609_64_c0 : (List.range' 1609 16).all rowCheck=true := by decide +kernel

private theorem rows_1609_64_c1 : (List.range' 1625 16).all rowCheck=true := by decide +kernel

private theorem rows_1609_64_c2 : (List.range' 1641 16).all rowCheck=true := by decide +kernel

private theorem rows_1609_64_c3 : (List.range' 1657 16).all rowCheck=true := by decide +kernel

theorem rows_1609_64 : (List.range' 1609 64).all rowCheck=true :=
  FastTable.join _ 1609 16 48 rows_1609_64_c0
    (FastTable.join _ 1625 16 32 rows_1609_64_c1
    (FastTable.join _ 1641 16 16 rows_1609_64_c2
    (rows_1609_64_c3)))
private theorem rows_1673_64_c0 : (List.range' 1673 16).all rowCheck=true := by decide +kernel

private theorem rows_1673_64_c1 : (List.range' 1689 16).all rowCheck=true := by decide +kernel

private theorem rows_1673_64_c2 : (List.range' 1705 16).all rowCheck=true := by decide +kernel

private theorem rows_1673_64_c3 : (List.range' 1721 16).all rowCheck=true := by decide +kernel

theorem rows_1673_64 : (List.range' 1673 64).all rowCheck=true :=
  FastTable.join _ 1673 16 48 rows_1673_64_c0
    (FastTable.join _ 1689 16 32 rows_1673_64_c1
    (FastTable.join _ 1705 16 16 rows_1673_64_c2
    (rows_1673_64_c3)))
private theorem rows_1737_64_c0 : (List.range' 1737 16).all rowCheck=true := by decide +kernel

private theorem rows_1737_64_c1 : (List.range' 1753 16).all rowCheck=true := by decide +kernel

private theorem rows_1737_64_c2 : (List.range' 1769 16).all rowCheck=true := by decide +kernel

private theorem rows_1737_64_c3 : (List.range' 1785 16).all rowCheck=true := by decide +kernel

theorem rows_1737_64 : (List.range' 1737 64).all rowCheck=true :=
  FastTable.join _ 1737 16 48 rows_1737_64_c0
    (FastTable.join _ 1753 16 32 rows_1737_64_c1
    (FastTable.join _ 1769 16 16 rows_1737_64_c2
    (rows_1737_64_c3)))
end ConvexUnfolding.SectionK.MixedFaces
