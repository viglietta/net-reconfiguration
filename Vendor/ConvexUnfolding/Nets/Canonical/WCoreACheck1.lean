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

private theorem wCoreAChecked10_c0 : (List.range' 3500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c1 : (List.range' 3525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c2 : (List.range' 3550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c3 : (List.range' 3575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c4 : (List.range' 3600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c5 : (List.range' 3625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c6 : (List.range' 3650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c7 : (List.range' 3675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c8 : (List.range' 3700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c9 : (List.range' 3725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c10 : (List.range' 3750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c11 : (List.range' 3775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c12 : (List.range' 3800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked10_c13 : (List.range' 3825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked10 : (List.range' 3500 350).all wCoreACheck=true :=
  FastTable.join _ 3500 25 325 wCoreAChecked10_c0
    (FastTable.join _ 3525 25 300 wCoreAChecked10_c1
    (FastTable.join _ 3550 25 275 wCoreAChecked10_c2
    (FastTable.join _ 3575 25 250 wCoreAChecked10_c3
    (FastTable.join _ 3600 25 225 wCoreAChecked10_c4
    (FastTable.join _ 3625 25 200 wCoreAChecked10_c5
    (FastTable.join _ 3650 25 175 wCoreAChecked10_c6
    (FastTable.join _ 3675 25 150 wCoreAChecked10_c7
    (FastTable.join _ 3700 25 125 wCoreAChecked10_c8
    (FastTable.join _ 3725 25 100 wCoreAChecked10_c9
    (FastTable.join _ 3750 25 75 wCoreAChecked10_c10
    (FastTable.join _ 3775 25 50 wCoreAChecked10_c11
    (FastTable.join _ 3800 25 25 wCoreAChecked10_c12
    (wCoreAChecked10_c13)))))))))))))

private theorem wCoreAChecked11_c0 : (List.range' 3850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c1 : (List.range' 3875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c2 : (List.range' 3900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c3 : (List.range' 3925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c4 : (List.range' 3950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c5 : (List.range' 3975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c6 : (List.range' 4000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c7 : (List.range' 4025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c8 : (List.range' 4050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c9 : (List.range' 4075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c10 : (List.range' 4100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c11 : (List.range' 4125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c12 : (List.range' 4150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked11_c13 : (List.range' 4175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked11 : (List.range' 3850 350).all wCoreACheck=true :=
  FastTable.join _ 3850 25 325 wCoreAChecked11_c0
    (FastTable.join _ 3875 25 300 wCoreAChecked11_c1
    (FastTable.join _ 3900 25 275 wCoreAChecked11_c2
    (FastTable.join _ 3925 25 250 wCoreAChecked11_c3
    (FastTable.join _ 3950 25 225 wCoreAChecked11_c4
    (FastTable.join _ 3975 25 200 wCoreAChecked11_c5
    (FastTable.join _ 4000 25 175 wCoreAChecked11_c6
    (FastTable.join _ 4025 25 150 wCoreAChecked11_c7
    (FastTable.join _ 4050 25 125 wCoreAChecked11_c8
    (FastTable.join _ 4075 25 100 wCoreAChecked11_c9
    (FastTable.join _ 4100 25 75 wCoreAChecked11_c10
    (FastTable.join _ 4125 25 50 wCoreAChecked11_c11
    (FastTable.join _ 4150 25 25 wCoreAChecked11_c12
    (wCoreAChecked11_c13)))))))))))))

private theorem wCoreAChecked12_c0 : (List.range' 4200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c1 : (List.range' 4225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c2 : (List.range' 4250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c3 : (List.range' 4275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c4 : (List.range' 4300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c5 : (List.range' 4325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c6 : (List.range' 4350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c7 : (List.range' 4375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c8 : (List.range' 4400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c9 : (List.range' 4425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c10 : (List.range' 4450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c11 : (List.range' 4475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c12 : (List.range' 4500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked12_c13 : (List.range' 4525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked12 : (List.range' 4200 350).all wCoreACheck=true :=
  FastTable.join _ 4200 25 325 wCoreAChecked12_c0
    (FastTable.join _ 4225 25 300 wCoreAChecked12_c1
    (FastTable.join _ 4250 25 275 wCoreAChecked12_c2
    (FastTable.join _ 4275 25 250 wCoreAChecked12_c3
    (FastTable.join _ 4300 25 225 wCoreAChecked12_c4
    (FastTable.join _ 4325 25 200 wCoreAChecked12_c5
    (FastTable.join _ 4350 25 175 wCoreAChecked12_c6
    (FastTable.join _ 4375 25 150 wCoreAChecked12_c7
    (FastTable.join _ 4400 25 125 wCoreAChecked12_c8
    (FastTable.join _ 4425 25 100 wCoreAChecked12_c9
    (FastTable.join _ 4450 25 75 wCoreAChecked12_c10
    (FastTable.join _ 4475 25 50 wCoreAChecked12_c11
    (FastTable.join _ 4500 25 25 wCoreAChecked12_c12
    (wCoreAChecked12_c13)))))))))))))

private theorem wCoreAChecked13_c0 : (List.range' 4550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c1 : (List.range' 4575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c2 : (List.range' 4600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c3 : (List.range' 4625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c4 : (List.range' 4650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c5 : (List.range' 4675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c6 : (List.range' 4700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c7 : (List.range' 4725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c8 : (List.range' 4750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c9 : (List.range' 4775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c10 : (List.range' 4800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c11 : (List.range' 4825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c12 : (List.range' 4850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked13_c13 : (List.range' 4875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked13 : (List.range' 4550 350).all wCoreACheck=true :=
  FastTable.join _ 4550 25 325 wCoreAChecked13_c0
    (FastTable.join _ 4575 25 300 wCoreAChecked13_c1
    (FastTable.join _ 4600 25 275 wCoreAChecked13_c2
    (FastTable.join _ 4625 25 250 wCoreAChecked13_c3
    (FastTable.join _ 4650 25 225 wCoreAChecked13_c4
    (FastTable.join _ 4675 25 200 wCoreAChecked13_c5
    (FastTable.join _ 4700 25 175 wCoreAChecked13_c6
    (FastTable.join _ 4725 25 150 wCoreAChecked13_c7
    (FastTable.join _ 4750 25 125 wCoreAChecked13_c8
    (FastTable.join _ 4775 25 100 wCoreAChecked13_c9
    (FastTable.join _ 4800 25 75 wCoreAChecked13_c10
    (FastTable.join _ 4825 25 50 wCoreAChecked13_c11
    (FastTable.join _ 4850 25 25 wCoreAChecked13_c12
    (wCoreAChecked13_c13)))))))))))))

private theorem wCoreAChecked14_c0 : (List.range' 4900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c1 : (List.range' 4925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c2 : (List.range' 4950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c3 : (List.range' 4975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c4 : (List.range' 5000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c5 : (List.range' 5025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c6 : (List.range' 5050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c7 : (List.range' 5075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c8 : (List.range' 5100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c9 : (List.range' 5125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c10 : (List.range' 5150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c11 : (List.range' 5175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c12 : (List.range' 5200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked14_c13 : (List.range' 5225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked14 : (List.range' 4900 350).all wCoreACheck=true :=
  FastTable.join _ 4900 25 325 wCoreAChecked14_c0
    (FastTable.join _ 4925 25 300 wCoreAChecked14_c1
    (FastTable.join _ 4950 25 275 wCoreAChecked14_c2
    (FastTable.join _ 4975 25 250 wCoreAChecked14_c3
    (FastTable.join _ 5000 25 225 wCoreAChecked14_c4
    (FastTable.join _ 5025 25 200 wCoreAChecked14_c5
    (FastTable.join _ 5050 25 175 wCoreAChecked14_c6
    (FastTable.join _ 5075 25 150 wCoreAChecked14_c7
    (FastTable.join _ 5100 25 125 wCoreAChecked14_c8
    (FastTable.join _ 5125 25 100 wCoreAChecked14_c9
    (FastTable.join _ 5150 25 75 wCoreAChecked14_c10
    (FastTable.join _ 5175 25 50 wCoreAChecked14_c11
    (FastTable.join _ 5200 25 25 wCoreAChecked14_c12
    (wCoreAChecked14_c13)))))))))))))

private theorem wCoreAChecked15_c0 : (List.range' 5250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c1 : (List.range' 5275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c2 : (List.range' 5300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c3 : (List.range' 5325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c4 : (List.range' 5350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c5 : (List.range' 5375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c6 : (List.range' 5400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c7 : (List.range' 5425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c8 : (List.range' 5450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c9 : (List.range' 5475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c10 : (List.range' 5500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c11 : (List.range' 5525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c12 : (List.range' 5550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked15_c13 : (List.range' 5575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked15 : (List.range' 5250 350).all wCoreACheck=true :=
  FastTable.join _ 5250 25 325 wCoreAChecked15_c0
    (FastTable.join _ 5275 25 300 wCoreAChecked15_c1
    (FastTable.join _ 5300 25 275 wCoreAChecked15_c2
    (FastTable.join _ 5325 25 250 wCoreAChecked15_c3
    (FastTable.join _ 5350 25 225 wCoreAChecked15_c4
    (FastTable.join _ 5375 25 200 wCoreAChecked15_c5
    (FastTable.join _ 5400 25 175 wCoreAChecked15_c6
    (FastTable.join _ 5425 25 150 wCoreAChecked15_c7
    (FastTable.join _ 5450 25 125 wCoreAChecked15_c8
    (FastTable.join _ 5475 25 100 wCoreAChecked15_c9
    (FastTable.join _ 5500 25 75 wCoreAChecked15_c10
    (FastTable.join _ 5525 25 50 wCoreAChecked15_c11
    (FastTable.join _ 5550 25 25 wCoreAChecked15_c12
    (wCoreAChecked15_c13)))))))))))))

private theorem wCoreAChecked16_c0 : (List.range' 5600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c1 : (List.range' 5625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c2 : (List.range' 5650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c3 : (List.range' 5675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c4 : (List.range' 5700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c5 : (List.range' 5725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c6 : (List.range' 5750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c7 : (List.range' 5775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c8 : (List.range' 5800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c9 : (List.range' 5825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c10 : (List.range' 5850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c11 : (List.range' 5875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c12 : (List.range' 5900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked16_c13 : (List.range' 5925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked16 : (List.range' 5600 350).all wCoreACheck=true :=
  FastTable.join _ 5600 25 325 wCoreAChecked16_c0
    (FastTable.join _ 5625 25 300 wCoreAChecked16_c1
    (FastTable.join _ 5650 25 275 wCoreAChecked16_c2
    (FastTable.join _ 5675 25 250 wCoreAChecked16_c3
    (FastTable.join _ 5700 25 225 wCoreAChecked16_c4
    (FastTable.join _ 5725 25 200 wCoreAChecked16_c5
    (FastTable.join _ 5750 25 175 wCoreAChecked16_c6
    (FastTable.join _ 5775 25 150 wCoreAChecked16_c7
    (FastTable.join _ 5800 25 125 wCoreAChecked16_c8
    (FastTable.join _ 5825 25 100 wCoreAChecked16_c9
    (FastTable.join _ 5850 25 75 wCoreAChecked16_c10
    (FastTable.join _ 5875 25 50 wCoreAChecked16_c11
    (FastTable.join _ 5900 25 25 wCoreAChecked16_c12
    (wCoreAChecked16_c13)))))))))))))

private theorem wCoreAChecked17_c0 : (List.range' 5950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c1 : (List.range' 5975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c2 : (List.range' 6000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c3 : (List.range' 6025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c4 : (List.range' 6050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c5 : (List.range' 6075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c6 : (List.range' 6100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c7 : (List.range' 6125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c8 : (List.range' 6150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c9 : (List.range' 6175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c10 : (List.range' 6200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c11 : (List.range' 6225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c12 : (List.range' 6250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked17_c13 : (List.range' 6275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked17 : (List.range' 5950 350).all wCoreACheck=true :=
  FastTable.join _ 5950 25 325 wCoreAChecked17_c0
    (FastTable.join _ 5975 25 300 wCoreAChecked17_c1
    (FastTable.join _ 6000 25 275 wCoreAChecked17_c2
    (FastTable.join _ 6025 25 250 wCoreAChecked17_c3
    (FastTable.join _ 6050 25 225 wCoreAChecked17_c4
    (FastTable.join _ 6075 25 200 wCoreAChecked17_c5
    (FastTable.join _ 6100 25 175 wCoreAChecked17_c6
    (FastTable.join _ 6125 25 150 wCoreAChecked17_c7
    (FastTable.join _ 6150 25 125 wCoreAChecked17_c8
    (FastTable.join _ 6175 25 100 wCoreAChecked17_c9
    (FastTable.join _ 6200 25 75 wCoreAChecked17_c10
    (FastTable.join _ 6225 25 50 wCoreAChecked17_c11
    (FastTable.join _ 6250 25 25 wCoreAChecked17_c12
    (wCoreAChecked17_c13)))))))))))))

private theorem wCoreAChecked18_c0 : (List.range' 6300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c1 : (List.range' 6325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c2 : (List.range' 6350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c3 : (List.range' 6375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c4 : (List.range' 6400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c5 : (List.range' 6425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c6 : (List.range' 6450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c7 : (List.range' 6475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c8 : (List.range' 6500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c9 : (List.range' 6525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c10 : (List.range' 6550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c11 : (List.range' 6575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c12 : (List.range' 6600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked18_c13 : (List.range' 6625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked18 : (List.range' 6300 350).all wCoreACheck=true :=
  FastTable.join _ 6300 25 325 wCoreAChecked18_c0
    (FastTable.join _ 6325 25 300 wCoreAChecked18_c1
    (FastTable.join _ 6350 25 275 wCoreAChecked18_c2
    (FastTable.join _ 6375 25 250 wCoreAChecked18_c3
    (FastTable.join _ 6400 25 225 wCoreAChecked18_c4
    (FastTable.join _ 6425 25 200 wCoreAChecked18_c5
    (FastTable.join _ 6450 25 175 wCoreAChecked18_c6
    (FastTable.join _ 6475 25 150 wCoreAChecked18_c7
    (FastTable.join _ 6500 25 125 wCoreAChecked18_c8
    (FastTable.join _ 6525 25 100 wCoreAChecked18_c9
    (FastTable.join _ 6550 25 75 wCoreAChecked18_c10
    (FastTable.join _ 6575 25 50 wCoreAChecked18_c11
    (FastTable.join _ 6600 25 25 wCoreAChecked18_c12
    (wCoreAChecked18_c13)))))))))))))

private theorem wCoreAChecked19_c0 : (List.range' 6650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c1 : (List.range' 6675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c2 : (List.range' 6700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c3 : (List.range' 6725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c4 : (List.range' 6750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c5 : (List.range' 6775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c6 : (List.range' 6800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c7 : (List.range' 6825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c8 : (List.range' 6850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c9 : (List.range' 6875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c10 : (List.range' 6900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c11 : (List.range' 6925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c12 : (List.range' 6950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked19_c13 : (List.range' 6975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked19 : (List.range' 6650 350).all wCoreACheck=true :=
  FastTable.join _ 6650 25 325 wCoreAChecked19_c0
    (FastTable.join _ 6675 25 300 wCoreAChecked19_c1
    (FastTable.join _ 6700 25 275 wCoreAChecked19_c2
    (FastTable.join _ 6725 25 250 wCoreAChecked19_c3
    (FastTable.join _ 6750 25 225 wCoreAChecked19_c4
    (FastTable.join _ 6775 25 200 wCoreAChecked19_c5
    (FastTable.join _ 6800 25 175 wCoreAChecked19_c6
    (FastTable.join _ 6825 25 150 wCoreAChecked19_c7
    (FastTable.join _ 6850 25 125 wCoreAChecked19_c8
    (FastTable.join _ 6875 25 100 wCoreAChecked19_c9
    (FastTable.join _ 6900 25 75 wCoreAChecked19_c10
    (FastTable.join _ 6925 25 50 wCoreAChecked19_c11
    (FastTable.join _ 6950 25 25 wCoreAChecked19_c12
    (wCoreAChecked19_c13)))))))))))))


end
end ConvexUnfolding.SectionJ.Canonical
