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

private theorem wCoreAChecked0_c0 : (List.range' 0 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c1 : (List.range' 25 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c2 : (List.range' 50 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c3 : (List.range' 75 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c4 : (List.range' 100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c5 : (List.range' 125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c6 : (List.range' 150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c7 : (List.range' 175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c8 : (List.range' 200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c9 : (List.range' 225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c10 : (List.range' 250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c11 : (List.range' 275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c12 : (List.range' 300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked0_c13 : (List.range' 325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked0 : (List.range' 0 350).all wCoreACheck=true :=
  FastTable.join _ 0 25 325 wCoreAChecked0_c0
    (FastTable.join _ 25 25 300 wCoreAChecked0_c1
    (FastTable.join _ 50 25 275 wCoreAChecked0_c2
    (FastTable.join _ 75 25 250 wCoreAChecked0_c3
    (FastTable.join _ 100 25 225 wCoreAChecked0_c4
    (FastTable.join _ 125 25 200 wCoreAChecked0_c5
    (FastTable.join _ 150 25 175 wCoreAChecked0_c6
    (FastTable.join _ 175 25 150 wCoreAChecked0_c7
    (FastTable.join _ 200 25 125 wCoreAChecked0_c8
    (FastTable.join _ 225 25 100 wCoreAChecked0_c9
    (FastTable.join _ 250 25 75 wCoreAChecked0_c10
    (FastTable.join _ 275 25 50 wCoreAChecked0_c11
    (FastTable.join _ 300 25 25 wCoreAChecked0_c12
    (wCoreAChecked0_c13)))))))))))))

private theorem wCoreAChecked1_c0 : (List.range' 350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c1 : (List.range' 375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c2 : (List.range' 400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c3 : (List.range' 425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c4 : (List.range' 450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c5 : (List.range' 475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c6 : (List.range' 500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c7 : (List.range' 525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c8 : (List.range' 550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c9 : (List.range' 575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c10 : (List.range' 600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c11 : (List.range' 625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c12 : (List.range' 650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked1_c13 : (List.range' 675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked1 : (List.range' 350 350).all wCoreACheck=true :=
  FastTable.join _ 350 25 325 wCoreAChecked1_c0
    (FastTable.join _ 375 25 300 wCoreAChecked1_c1
    (FastTable.join _ 400 25 275 wCoreAChecked1_c2
    (FastTable.join _ 425 25 250 wCoreAChecked1_c3
    (FastTable.join _ 450 25 225 wCoreAChecked1_c4
    (FastTable.join _ 475 25 200 wCoreAChecked1_c5
    (FastTable.join _ 500 25 175 wCoreAChecked1_c6
    (FastTable.join _ 525 25 150 wCoreAChecked1_c7
    (FastTable.join _ 550 25 125 wCoreAChecked1_c8
    (FastTable.join _ 575 25 100 wCoreAChecked1_c9
    (FastTable.join _ 600 25 75 wCoreAChecked1_c10
    (FastTable.join _ 625 25 50 wCoreAChecked1_c11
    (FastTable.join _ 650 25 25 wCoreAChecked1_c12
    (wCoreAChecked1_c13)))))))))))))

private theorem wCoreAChecked2_c0 : (List.range' 700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c1 : (List.range' 725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c2 : (List.range' 750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c3 : (List.range' 775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c4 : (List.range' 800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c5 : (List.range' 825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c6 : (List.range' 850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c7 : (List.range' 875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c8 : (List.range' 900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c9 : (List.range' 925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c10 : (List.range' 950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c11 : (List.range' 975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c12 : (List.range' 1000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked2_c13 : (List.range' 1025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked2 : (List.range' 700 350).all wCoreACheck=true :=
  FastTable.join _ 700 25 325 wCoreAChecked2_c0
    (FastTable.join _ 725 25 300 wCoreAChecked2_c1
    (FastTable.join _ 750 25 275 wCoreAChecked2_c2
    (FastTable.join _ 775 25 250 wCoreAChecked2_c3
    (FastTable.join _ 800 25 225 wCoreAChecked2_c4
    (FastTable.join _ 825 25 200 wCoreAChecked2_c5
    (FastTable.join _ 850 25 175 wCoreAChecked2_c6
    (FastTable.join _ 875 25 150 wCoreAChecked2_c7
    (FastTable.join _ 900 25 125 wCoreAChecked2_c8
    (FastTable.join _ 925 25 100 wCoreAChecked2_c9
    (FastTable.join _ 950 25 75 wCoreAChecked2_c10
    (FastTable.join _ 975 25 50 wCoreAChecked2_c11
    (FastTable.join _ 1000 25 25 wCoreAChecked2_c12
    (wCoreAChecked2_c13)))))))))))))

private theorem wCoreAChecked3_c0 : (List.range' 1050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c1 : (List.range' 1075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c2 : (List.range' 1100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c3 : (List.range' 1125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c4 : (List.range' 1150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c5 : (List.range' 1175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c6 : (List.range' 1200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c7 : (List.range' 1225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c8 : (List.range' 1250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c9 : (List.range' 1275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c10 : (List.range' 1300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c11 : (List.range' 1325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c12 : (List.range' 1350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked3_c13 : (List.range' 1375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked3 : (List.range' 1050 350).all wCoreACheck=true :=
  FastTable.join _ 1050 25 325 wCoreAChecked3_c0
    (FastTable.join _ 1075 25 300 wCoreAChecked3_c1
    (FastTable.join _ 1100 25 275 wCoreAChecked3_c2
    (FastTable.join _ 1125 25 250 wCoreAChecked3_c3
    (FastTable.join _ 1150 25 225 wCoreAChecked3_c4
    (FastTable.join _ 1175 25 200 wCoreAChecked3_c5
    (FastTable.join _ 1200 25 175 wCoreAChecked3_c6
    (FastTable.join _ 1225 25 150 wCoreAChecked3_c7
    (FastTable.join _ 1250 25 125 wCoreAChecked3_c8
    (FastTable.join _ 1275 25 100 wCoreAChecked3_c9
    (FastTable.join _ 1300 25 75 wCoreAChecked3_c10
    (FastTable.join _ 1325 25 50 wCoreAChecked3_c11
    (FastTable.join _ 1350 25 25 wCoreAChecked3_c12
    (wCoreAChecked3_c13)))))))))))))

private theorem wCoreAChecked4_c0 : (List.range' 1400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c1 : (List.range' 1425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c2 : (List.range' 1450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c3 : (List.range' 1475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c4 : (List.range' 1500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c5 : (List.range' 1525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c6 : (List.range' 1550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c7 : (List.range' 1575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c8 : (List.range' 1600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c9 : (List.range' 1625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c10 : (List.range' 1650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c11 : (List.range' 1675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c12 : (List.range' 1700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked4_c13 : (List.range' 1725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked4 : (List.range' 1400 350).all wCoreACheck=true :=
  FastTable.join _ 1400 25 325 wCoreAChecked4_c0
    (FastTable.join _ 1425 25 300 wCoreAChecked4_c1
    (FastTable.join _ 1450 25 275 wCoreAChecked4_c2
    (FastTable.join _ 1475 25 250 wCoreAChecked4_c3
    (FastTable.join _ 1500 25 225 wCoreAChecked4_c4
    (FastTable.join _ 1525 25 200 wCoreAChecked4_c5
    (FastTable.join _ 1550 25 175 wCoreAChecked4_c6
    (FastTable.join _ 1575 25 150 wCoreAChecked4_c7
    (FastTable.join _ 1600 25 125 wCoreAChecked4_c8
    (FastTable.join _ 1625 25 100 wCoreAChecked4_c9
    (FastTable.join _ 1650 25 75 wCoreAChecked4_c10
    (FastTable.join _ 1675 25 50 wCoreAChecked4_c11
    (FastTable.join _ 1700 25 25 wCoreAChecked4_c12
    (wCoreAChecked4_c13)))))))))))))

private theorem wCoreAChecked5_c0 : (List.range' 1750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c1 : (List.range' 1775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c2 : (List.range' 1800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c3 : (List.range' 1825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c4 : (List.range' 1850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c5 : (List.range' 1875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c6 : (List.range' 1900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c7 : (List.range' 1925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c8 : (List.range' 1950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c9 : (List.range' 1975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c10 : (List.range' 2000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c11 : (List.range' 2025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c12 : (List.range' 2050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked5_c13 : (List.range' 2075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked5 : (List.range' 1750 350).all wCoreACheck=true :=
  FastTable.join _ 1750 25 325 wCoreAChecked5_c0
    (FastTable.join _ 1775 25 300 wCoreAChecked5_c1
    (FastTable.join _ 1800 25 275 wCoreAChecked5_c2
    (FastTable.join _ 1825 25 250 wCoreAChecked5_c3
    (FastTable.join _ 1850 25 225 wCoreAChecked5_c4
    (FastTable.join _ 1875 25 200 wCoreAChecked5_c5
    (FastTable.join _ 1900 25 175 wCoreAChecked5_c6
    (FastTable.join _ 1925 25 150 wCoreAChecked5_c7
    (FastTable.join _ 1950 25 125 wCoreAChecked5_c8
    (FastTable.join _ 1975 25 100 wCoreAChecked5_c9
    (FastTable.join _ 2000 25 75 wCoreAChecked5_c10
    (FastTable.join _ 2025 25 50 wCoreAChecked5_c11
    (FastTable.join _ 2050 25 25 wCoreAChecked5_c12
    (wCoreAChecked5_c13)))))))))))))

private theorem wCoreAChecked6_c0 : (List.range' 2100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c1 : (List.range' 2125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c2 : (List.range' 2150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c3 : (List.range' 2175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c4 : (List.range' 2200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c5 : (List.range' 2225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c6 : (List.range' 2250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c7 : (List.range' 2275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c8 : (List.range' 2300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c9 : (List.range' 2325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c10 : (List.range' 2350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c11 : (List.range' 2375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c12 : (List.range' 2400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked6_c13 : (List.range' 2425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked6 : (List.range' 2100 350).all wCoreACheck=true :=
  FastTable.join _ 2100 25 325 wCoreAChecked6_c0
    (FastTable.join _ 2125 25 300 wCoreAChecked6_c1
    (FastTable.join _ 2150 25 275 wCoreAChecked6_c2
    (FastTable.join _ 2175 25 250 wCoreAChecked6_c3
    (FastTable.join _ 2200 25 225 wCoreAChecked6_c4
    (FastTable.join _ 2225 25 200 wCoreAChecked6_c5
    (FastTable.join _ 2250 25 175 wCoreAChecked6_c6
    (FastTable.join _ 2275 25 150 wCoreAChecked6_c7
    (FastTable.join _ 2300 25 125 wCoreAChecked6_c8
    (FastTable.join _ 2325 25 100 wCoreAChecked6_c9
    (FastTable.join _ 2350 25 75 wCoreAChecked6_c10
    (FastTable.join _ 2375 25 50 wCoreAChecked6_c11
    (FastTable.join _ 2400 25 25 wCoreAChecked6_c12
    (wCoreAChecked6_c13)))))))))))))

private theorem wCoreAChecked7_c0 : (List.range' 2450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c1 : (List.range' 2475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c2 : (List.range' 2500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c3 : (List.range' 2525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c4 : (List.range' 2550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c5 : (List.range' 2575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c6 : (List.range' 2600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c7 : (List.range' 2625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c8 : (List.range' 2650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c9 : (List.range' 2675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c10 : (List.range' 2700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c11 : (List.range' 2725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c12 : (List.range' 2750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked7_c13 : (List.range' 2775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked7 : (List.range' 2450 350).all wCoreACheck=true :=
  FastTable.join _ 2450 25 325 wCoreAChecked7_c0
    (FastTable.join _ 2475 25 300 wCoreAChecked7_c1
    (FastTable.join _ 2500 25 275 wCoreAChecked7_c2
    (FastTable.join _ 2525 25 250 wCoreAChecked7_c3
    (FastTable.join _ 2550 25 225 wCoreAChecked7_c4
    (FastTable.join _ 2575 25 200 wCoreAChecked7_c5
    (FastTable.join _ 2600 25 175 wCoreAChecked7_c6
    (FastTable.join _ 2625 25 150 wCoreAChecked7_c7
    (FastTable.join _ 2650 25 125 wCoreAChecked7_c8
    (FastTable.join _ 2675 25 100 wCoreAChecked7_c9
    (FastTable.join _ 2700 25 75 wCoreAChecked7_c10
    (FastTable.join _ 2725 25 50 wCoreAChecked7_c11
    (FastTable.join _ 2750 25 25 wCoreAChecked7_c12
    (wCoreAChecked7_c13)))))))))))))

private theorem wCoreAChecked8_c0 : (List.range' 2800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c1 : (List.range' 2825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c2 : (List.range' 2850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c3 : (List.range' 2875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c4 : (List.range' 2900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c5 : (List.range' 2925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c6 : (List.range' 2950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c7 : (List.range' 2975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c8 : (List.range' 3000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c9 : (List.range' 3025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c10 : (List.range' 3050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c11 : (List.range' 3075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c12 : (List.range' 3100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked8_c13 : (List.range' 3125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked8 : (List.range' 2800 350).all wCoreACheck=true :=
  FastTable.join _ 2800 25 325 wCoreAChecked8_c0
    (FastTable.join _ 2825 25 300 wCoreAChecked8_c1
    (FastTable.join _ 2850 25 275 wCoreAChecked8_c2
    (FastTable.join _ 2875 25 250 wCoreAChecked8_c3
    (FastTable.join _ 2900 25 225 wCoreAChecked8_c4
    (FastTable.join _ 2925 25 200 wCoreAChecked8_c5
    (FastTable.join _ 2950 25 175 wCoreAChecked8_c6
    (FastTable.join _ 2975 25 150 wCoreAChecked8_c7
    (FastTable.join _ 3000 25 125 wCoreAChecked8_c8
    (FastTable.join _ 3025 25 100 wCoreAChecked8_c9
    (FastTable.join _ 3050 25 75 wCoreAChecked8_c10
    (FastTable.join _ 3075 25 50 wCoreAChecked8_c11
    (FastTable.join _ 3100 25 25 wCoreAChecked8_c12
    (wCoreAChecked8_c13)))))))))))))

private theorem wCoreAChecked9_c0 : (List.range' 3150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c1 : (List.range' 3175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c2 : (List.range' 3200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c3 : (List.range' 3225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c4 : (List.range' 3250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c5 : (List.range' 3275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c6 : (List.range' 3300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c7 : (List.range' 3325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c8 : (List.range' 3350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c9 : (List.range' 3375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c10 : (List.range' 3400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c11 : (List.range' 3425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c12 : (List.range' 3450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked9_c13 : (List.range' 3475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked9 : (List.range' 3150 350).all wCoreACheck=true :=
  FastTable.join _ 3150 25 325 wCoreAChecked9_c0
    (FastTable.join _ 3175 25 300 wCoreAChecked9_c1
    (FastTable.join _ 3200 25 275 wCoreAChecked9_c2
    (FastTable.join _ 3225 25 250 wCoreAChecked9_c3
    (FastTable.join _ 3250 25 225 wCoreAChecked9_c4
    (FastTable.join _ 3275 25 200 wCoreAChecked9_c5
    (FastTable.join _ 3300 25 175 wCoreAChecked9_c6
    (FastTable.join _ 3325 25 150 wCoreAChecked9_c7
    (FastTable.join _ 3350 25 125 wCoreAChecked9_c8
    (FastTable.join _ 3375 25 100 wCoreAChecked9_c9
    (FastTable.join _ 3400 25 75 wCoreAChecked9_c10
    (FastTable.join _ 3425 25 50 wCoreAChecked9_c11
    (FastTable.join _ 3450 25 25 wCoreAChecked9_c12
    (wCoreAChecked9_c13)))))))))))))


end
end ConvexUnfolding.SectionJ.Canonical
