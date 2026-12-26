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

private theorem wCoreAChecked30_c0 : (List.range' 10500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c1 : (List.range' 10525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c2 : (List.range' 10550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c3 : (List.range' 10575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c4 : (List.range' 10600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c5 : (List.range' 10625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c6 : (List.range' 10650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c7 : (List.range' 10675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c8 : (List.range' 10700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c9 : (List.range' 10725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c10 : (List.range' 10750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c11 : (List.range' 10775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c12 : (List.range' 10800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked30_c13 : (List.range' 10825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked30 : (List.range' 10500 350).all wCoreACheck=true :=
  FastTable.join _ 10500 25 325 wCoreAChecked30_c0
    (FastTable.join _ 10525 25 300 wCoreAChecked30_c1
    (FastTable.join _ 10550 25 275 wCoreAChecked30_c2
    (FastTable.join _ 10575 25 250 wCoreAChecked30_c3
    (FastTable.join _ 10600 25 225 wCoreAChecked30_c4
    (FastTable.join _ 10625 25 200 wCoreAChecked30_c5
    (FastTable.join _ 10650 25 175 wCoreAChecked30_c6
    (FastTable.join _ 10675 25 150 wCoreAChecked30_c7
    (FastTable.join _ 10700 25 125 wCoreAChecked30_c8
    (FastTable.join _ 10725 25 100 wCoreAChecked30_c9
    (FastTable.join _ 10750 25 75 wCoreAChecked30_c10
    (FastTable.join _ 10775 25 50 wCoreAChecked30_c11
    (FastTable.join _ 10800 25 25 wCoreAChecked30_c12
    (wCoreAChecked30_c13)))))))))))))

private theorem wCoreAChecked31_c0 : (List.range' 10850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c1 : (List.range' 10875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c2 : (List.range' 10900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c3 : (List.range' 10925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c4 : (List.range' 10950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c5 : (List.range' 10975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c6 : (List.range' 11000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c7 : (List.range' 11025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c8 : (List.range' 11050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c9 : (List.range' 11075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c10 : (List.range' 11100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c11 : (List.range' 11125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c12 : (List.range' 11150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked31_c13 : (List.range' 11175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked31 : (List.range' 10850 350).all wCoreACheck=true :=
  FastTable.join _ 10850 25 325 wCoreAChecked31_c0
    (FastTable.join _ 10875 25 300 wCoreAChecked31_c1
    (FastTable.join _ 10900 25 275 wCoreAChecked31_c2
    (FastTable.join _ 10925 25 250 wCoreAChecked31_c3
    (FastTable.join _ 10950 25 225 wCoreAChecked31_c4
    (FastTable.join _ 10975 25 200 wCoreAChecked31_c5
    (FastTable.join _ 11000 25 175 wCoreAChecked31_c6
    (FastTable.join _ 11025 25 150 wCoreAChecked31_c7
    (FastTable.join _ 11050 25 125 wCoreAChecked31_c8
    (FastTable.join _ 11075 25 100 wCoreAChecked31_c9
    (FastTable.join _ 11100 25 75 wCoreAChecked31_c10
    (FastTable.join _ 11125 25 50 wCoreAChecked31_c11
    (FastTable.join _ 11150 25 25 wCoreAChecked31_c12
    (wCoreAChecked31_c13)))))))))))))

private theorem wCoreAChecked32_c0 : (List.range' 11200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c1 : (List.range' 11225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c2 : (List.range' 11250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c3 : (List.range' 11275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c4 : (List.range' 11300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c5 : (List.range' 11325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c6 : (List.range' 11350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c7 : (List.range' 11375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c8 : (List.range' 11400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c9 : (List.range' 11425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c10 : (List.range' 11450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c11 : (List.range' 11475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c12 : (List.range' 11500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked32_c13 : (List.range' 11525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked32 : (List.range' 11200 350).all wCoreACheck=true :=
  FastTable.join _ 11200 25 325 wCoreAChecked32_c0
    (FastTable.join _ 11225 25 300 wCoreAChecked32_c1
    (FastTable.join _ 11250 25 275 wCoreAChecked32_c2
    (FastTable.join _ 11275 25 250 wCoreAChecked32_c3
    (FastTable.join _ 11300 25 225 wCoreAChecked32_c4
    (FastTable.join _ 11325 25 200 wCoreAChecked32_c5
    (FastTable.join _ 11350 25 175 wCoreAChecked32_c6
    (FastTable.join _ 11375 25 150 wCoreAChecked32_c7
    (FastTable.join _ 11400 25 125 wCoreAChecked32_c8
    (FastTable.join _ 11425 25 100 wCoreAChecked32_c9
    (FastTable.join _ 11450 25 75 wCoreAChecked32_c10
    (FastTable.join _ 11475 25 50 wCoreAChecked32_c11
    (FastTable.join _ 11500 25 25 wCoreAChecked32_c12
    (wCoreAChecked32_c13)))))))))))))

private theorem wCoreAChecked33_c0 : (List.range' 11550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c1 : (List.range' 11575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c2 : (List.range' 11600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c3 : (List.range' 11625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c4 : (List.range' 11650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c5 : (List.range' 11675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c6 : (List.range' 11700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c7 : (List.range' 11725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c8 : (List.range' 11750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c9 : (List.range' 11775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c10 : (List.range' 11800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c11 : (List.range' 11825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c12 : (List.range' 11850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked33_c13 : (List.range' 11875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked33 : (List.range' 11550 350).all wCoreACheck=true :=
  FastTable.join _ 11550 25 325 wCoreAChecked33_c0
    (FastTable.join _ 11575 25 300 wCoreAChecked33_c1
    (FastTable.join _ 11600 25 275 wCoreAChecked33_c2
    (FastTable.join _ 11625 25 250 wCoreAChecked33_c3
    (FastTable.join _ 11650 25 225 wCoreAChecked33_c4
    (FastTable.join _ 11675 25 200 wCoreAChecked33_c5
    (FastTable.join _ 11700 25 175 wCoreAChecked33_c6
    (FastTable.join _ 11725 25 150 wCoreAChecked33_c7
    (FastTable.join _ 11750 25 125 wCoreAChecked33_c8
    (FastTable.join _ 11775 25 100 wCoreAChecked33_c9
    (FastTable.join _ 11800 25 75 wCoreAChecked33_c10
    (FastTable.join _ 11825 25 50 wCoreAChecked33_c11
    (FastTable.join _ 11850 25 25 wCoreAChecked33_c12
    (wCoreAChecked33_c13)))))))))))))

private theorem wCoreAChecked34_c0 : (List.range' 11900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c1 : (List.range' 11925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c2 : (List.range' 11950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c3 : (List.range' 11975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c4 : (List.range' 12000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c5 : (List.range' 12025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c6 : (List.range' 12050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c7 : (List.range' 12075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c8 : (List.range' 12100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c9 : (List.range' 12125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c10 : (List.range' 12150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c11 : (List.range' 12175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c12 : (List.range' 12200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked34_c13 : (List.range' 12225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked34 : (List.range' 11900 350).all wCoreACheck=true :=
  FastTable.join _ 11900 25 325 wCoreAChecked34_c0
    (FastTable.join _ 11925 25 300 wCoreAChecked34_c1
    (FastTable.join _ 11950 25 275 wCoreAChecked34_c2
    (FastTable.join _ 11975 25 250 wCoreAChecked34_c3
    (FastTable.join _ 12000 25 225 wCoreAChecked34_c4
    (FastTable.join _ 12025 25 200 wCoreAChecked34_c5
    (FastTable.join _ 12050 25 175 wCoreAChecked34_c6
    (FastTable.join _ 12075 25 150 wCoreAChecked34_c7
    (FastTable.join _ 12100 25 125 wCoreAChecked34_c8
    (FastTable.join _ 12125 25 100 wCoreAChecked34_c9
    (FastTable.join _ 12150 25 75 wCoreAChecked34_c10
    (FastTable.join _ 12175 25 50 wCoreAChecked34_c11
    (FastTable.join _ 12200 25 25 wCoreAChecked34_c12
    (wCoreAChecked34_c13)))))))))))))

private theorem wCoreAChecked35_c0 : (List.range' 12250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c1 : (List.range' 12275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c2 : (List.range' 12300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c3 : (List.range' 12325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c4 : (List.range' 12350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c5 : (List.range' 12375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c6 : (List.range' 12400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c7 : (List.range' 12425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c8 : (List.range' 12450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c9 : (List.range' 12475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c10 : (List.range' 12500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c11 : (List.range' 12525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c12 : (List.range' 12550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked35_c13 : (List.range' 12575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked35 : (List.range' 12250 350).all wCoreACheck=true :=
  FastTable.join _ 12250 25 325 wCoreAChecked35_c0
    (FastTable.join _ 12275 25 300 wCoreAChecked35_c1
    (FastTable.join _ 12300 25 275 wCoreAChecked35_c2
    (FastTable.join _ 12325 25 250 wCoreAChecked35_c3
    (FastTable.join _ 12350 25 225 wCoreAChecked35_c4
    (FastTable.join _ 12375 25 200 wCoreAChecked35_c5
    (FastTable.join _ 12400 25 175 wCoreAChecked35_c6
    (FastTable.join _ 12425 25 150 wCoreAChecked35_c7
    (FastTable.join _ 12450 25 125 wCoreAChecked35_c8
    (FastTable.join _ 12475 25 100 wCoreAChecked35_c9
    (FastTable.join _ 12500 25 75 wCoreAChecked35_c10
    (FastTable.join _ 12525 25 50 wCoreAChecked35_c11
    (FastTable.join _ 12550 25 25 wCoreAChecked35_c12
    (wCoreAChecked35_c13)))))))))))))

private theorem wCoreAChecked36_c0 : (List.range' 12600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c1 : (List.range' 12625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c2 : (List.range' 12650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c3 : (List.range' 12675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c4 : (List.range' 12700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c5 : (List.range' 12725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c6 : (List.range' 12750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c7 : (List.range' 12775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c8 : (List.range' 12800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c9 : (List.range' 12825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c10 : (List.range' 12850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c11 : (List.range' 12875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c12 : (List.range' 12900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked36_c13 : (List.range' 12925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked36 : (List.range' 12600 350).all wCoreACheck=true :=
  FastTable.join _ 12600 25 325 wCoreAChecked36_c0
    (FastTable.join _ 12625 25 300 wCoreAChecked36_c1
    (FastTable.join _ 12650 25 275 wCoreAChecked36_c2
    (FastTable.join _ 12675 25 250 wCoreAChecked36_c3
    (FastTable.join _ 12700 25 225 wCoreAChecked36_c4
    (FastTable.join _ 12725 25 200 wCoreAChecked36_c5
    (FastTable.join _ 12750 25 175 wCoreAChecked36_c6
    (FastTable.join _ 12775 25 150 wCoreAChecked36_c7
    (FastTable.join _ 12800 25 125 wCoreAChecked36_c8
    (FastTable.join _ 12825 25 100 wCoreAChecked36_c9
    (FastTable.join _ 12850 25 75 wCoreAChecked36_c10
    (FastTable.join _ 12875 25 50 wCoreAChecked36_c11
    (FastTable.join _ 12900 25 25 wCoreAChecked36_c12
    (wCoreAChecked36_c13)))))))))))))

private theorem wCoreAChecked37_c0 : (List.range' 12950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c1 : (List.range' 12975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c2 : (List.range' 13000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c3 : (List.range' 13025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c4 : (List.range' 13050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c5 : (List.range' 13075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c6 : (List.range' 13100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c7 : (List.range' 13125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c8 : (List.range' 13150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c9 : (List.range' 13175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c10 : (List.range' 13200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c11 : (List.range' 13225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c12 : (List.range' 13250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked37_c13 : (List.range' 13275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked37 : (List.range' 12950 350).all wCoreACheck=true :=
  FastTable.join _ 12950 25 325 wCoreAChecked37_c0
    (FastTable.join _ 12975 25 300 wCoreAChecked37_c1
    (FastTable.join _ 13000 25 275 wCoreAChecked37_c2
    (FastTable.join _ 13025 25 250 wCoreAChecked37_c3
    (FastTable.join _ 13050 25 225 wCoreAChecked37_c4
    (FastTable.join _ 13075 25 200 wCoreAChecked37_c5
    (FastTable.join _ 13100 25 175 wCoreAChecked37_c6
    (FastTable.join _ 13125 25 150 wCoreAChecked37_c7
    (FastTable.join _ 13150 25 125 wCoreAChecked37_c8
    (FastTable.join _ 13175 25 100 wCoreAChecked37_c9
    (FastTable.join _ 13200 25 75 wCoreAChecked37_c10
    (FastTable.join _ 13225 25 50 wCoreAChecked37_c11
    (FastTable.join _ 13250 25 25 wCoreAChecked37_c12
    (wCoreAChecked37_c13)))))))))))))

private theorem wCoreAChecked38_c0 : (List.range' 13300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c1 : (List.range' 13325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c2 : (List.range' 13350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c3 : (List.range' 13375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c4 : (List.range' 13400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c5 : (List.range' 13425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c6 : (List.range' 13450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c7 : (List.range' 13475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c8 : (List.range' 13500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c9 : (List.range' 13525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c10 : (List.range' 13550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c11 : (List.range' 13575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c12 : (List.range' 13600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked38_c13 : (List.range' 13625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked38 : (List.range' 13300 350).all wCoreACheck=true :=
  FastTable.join _ 13300 25 325 wCoreAChecked38_c0
    (FastTable.join _ 13325 25 300 wCoreAChecked38_c1
    (FastTable.join _ 13350 25 275 wCoreAChecked38_c2
    (FastTable.join _ 13375 25 250 wCoreAChecked38_c3
    (FastTable.join _ 13400 25 225 wCoreAChecked38_c4
    (FastTable.join _ 13425 25 200 wCoreAChecked38_c5
    (FastTable.join _ 13450 25 175 wCoreAChecked38_c6
    (FastTable.join _ 13475 25 150 wCoreAChecked38_c7
    (FastTable.join _ 13500 25 125 wCoreAChecked38_c8
    (FastTable.join _ 13525 25 100 wCoreAChecked38_c9
    (FastTable.join _ 13550 25 75 wCoreAChecked38_c10
    (FastTable.join _ 13575 25 50 wCoreAChecked38_c11
    (FastTable.join _ 13600 25 25 wCoreAChecked38_c12
    (wCoreAChecked38_c13)))))))))))))

private theorem wCoreAChecked39_c0 : (List.range' 13650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c1 : (List.range' 13675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c2 : (List.range' 13700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c3 : (List.range' 13725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c4 : (List.range' 13750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c5 : (List.range' 13775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c6 : (List.range' 13800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c7 : (List.range' 13825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c8 : (List.range' 13850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c9 : (List.range' 13875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c10 : (List.range' 13900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c11 : (List.range' 13925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c12 : (List.range' 13950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked39_c13 : (List.range' 13975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked39 : (List.range' 13650 350).all wCoreACheck=true :=
  FastTable.join _ 13650 25 325 wCoreAChecked39_c0
    (FastTable.join _ 13675 25 300 wCoreAChecked39_c1
    (FastTable.join _ 13700 25 275 wCoreAChecked39_c2
    (FastTable.join _ 13725 25 250 wCoreAChecked39_c3
    (FastTable.join _ 13750 25 225 wCoreAChecked39_c4
    (FastTable.join _ 13775 25 200 wCoreAChecked39_c5
    (FastTable.join _ 13800 25 175 wCoreAChecked39_c6
    (FastTable.join _ 13825 25 150 wCoreAChecked39_c7
    (FastTable.join _ 13850 25 125 wCoreAChecked39_c8
    (FastTable.join _ 13875 25 100 wCoreAChecked39_c9
    (FastTable.join _ 13900 25 75 wCoreAChecked39_c10
    (FastTable.join _ 13925 25 50 wCoreAChecked39_c11
    (FastTable.join _ 13950 25 25 wCoreAChecked39_c12
    (wCoreAChecked39_c13)))))))))))))


end
end ConvexUnfolding.SectionJ.Canonical
