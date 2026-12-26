module

public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Canonical.WCoreAFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Certified comparisons for the touching W core

The low five bits name the separation axis and the side with matched
corners. The remaining fields index the positive packed rows, in units
of fifteen bits per corner comparison.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.IdentCore
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem wCoreAChecked60_c0 : (List.range' 21000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c1 : (List.range' 21025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c2 : (List.range' 21050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c3 : (List.range' 21075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c4 : (List.range' 21100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c5 : (List.range' 21125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c6 : (List.range' 21150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c7 : (List.range' 21175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c8 : (List.range' 21200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c9 : (List.range' 21225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c10 : (List.range' 21250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c11 : (List.range' 21275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c12 : (List.range' 21300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked60_c13 : (List.range' 21325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked60 : (List.range' 21000 350).all wCoreACheck=true :=
  FastTable.join _ 21000 25 325 wCoreAChecked60_c0
    (FastTable.join _ 21025 25 300 wCoreAChecked60_c1
    (FastTable.join _ 21050 25 275 wCoreAChecked60_c2
    (FastTable.join _ 21075 25 250 wCoreAChecked60_c3
    (FastTable.join _ 21100 25 225 wCoreAChecked60_c4
    (FastTable.join _ 21125 25 200 wCoreAChecked60_c5
    (FastTable.join _ 21150 25 175 wCoreAChecked60_c6
    (FastTable.join _ 21175 25 150 wCoreAChecked60_c7
    (FastTable.join _ 21200 25 125 wCoreAChecked60_c8
    (FastTable.join _ 21225 25 100 wCoreAChecked60_c9
    (FastTable.join _ 21250 25 75 wCoreAChecked60_c10
    (FastTable.join _ 21275 25 50 wCoreAChecked60_c11
    (FastTable.join _ 21300 25 25 wCoreAChecked60_c12
    (wCoreAChecked60_c13)))))))))))))

private theorem wCoreAChecked61_c0 : (List.range' 21350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c1 : (List.range' 21375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c2 : (List.range' 21400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c3 : (List.range' 21425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c4 : (List.range' 21450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c5 : (List.range' 21475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c6 : (List.range' 21500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c7 : (List.range' 21525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c8 : (List.range' 21550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c9 : (List.range' 21575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c10 : (List.range' 21600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c11 : (List.range' 21625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c12 : (List.range' 21650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked61_c13 : (List.range' 21675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked61 : (List.range' 21350 350).all wCoreACheck=true :=
  FastTable.join _ 21350 25 325 wCoreAChecked61_c0
    (FastTable.join _ 21375 25 300 wCoreAChecked61_c1
    (FastTable.join _ 21400 25 275 wCoreAChecked61_c2
    (FastTable.join _ 21425 25 250 wCoreAChecked61_c3
    (FastTable.join _ 21450 25 225 wCoreAChecked61_c4
    (FastTable.join _ 21475 25 200 wCoreAChecked61_c5
    (FastTable.join _ 21500 25 175 wCoreAChecked61_c6
    (FastTable.join _ 21525 25 150 wCoreAChecked61_c7
    (FastTable.join _ 21550 25 125 wCoreAChecked61_c8
    (FastTable.join _ 21575 25 100 wCoreAChecked61_c9
    (FastTable.join _ 21600 25 75 wCoreAChecked61_c10
    (FastTable.join _ 21625 25 50 wCoreAChecked61_c11
    (FastTable.join _ 21650 25 25 wCoreAChecked61_c12
    (wCoreAChecked61_c13)))))))))))))

private theorem wCoreAChecked62_c0 : (List.range' 21700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked62_c1 : (List.range' 21725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked62_c2 : (List.range' 21750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked62_c3 : (List.range' 21775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked62_c4 : (List.range' 21800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked62_c5 : (List.range' 21825 14).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked62 : (List.range' 21700 139).all wCoreACheck=true :=
  FastTable.join _ 21700 25 114 wCoreAChecked62_c0
    (FastTable.join _ 21725 25 89 wCoreAChecked62_c1
    (FastTable.join _ 21750 25 64 wCoreAChecked62_c2
    (FastTable.join _ 21775 25 39 wCoreAChecked62_c3
    (FastTable.join _ 21800 25 14 wCoreAChecked62_c4
    (wCoreAChecked62_c5)))))


end
end ConvexUnfolding.SectionJ.Canonical
