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

private theorem wCoreAChecked20_c0 : (List.range' 7000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c1 : (List.range' 7025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c2 : (List.range' 7050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c3 : (List.range' 7075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c4 : (List.range' 7100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c5 : (List.range' 7125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c6 : (List.range' 7150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c7 : (List.range' 7175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c8 : (List.range' 7200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c9 : (List.range' 7225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c10 : (List.range' 7250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c11 : (List.range' 7275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c12 : (List.range' 7300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked20_c13 : (List.range' 7325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked20 : (List.range' 7000 350).all wCoreACheck=true :=
  FastTable.join _ 7000 25 325 wCoreAChecked20_c0
    (FastTable.join _ 7025 25 300 wCoreAChecked20_c1
    (FastTable.join _ 7050 25 275 wCoreAChecked20_c2
    (FastTable.join _ 7075 25 250 wCoreAChecked20_c3
    (FastTable.join _ 7100 25 225 wCoreAChecked20_c4
    (FastTable.join _ 7125 25 200 wCoreAChecked20_c5
    (FastTable.join _ 7150 25 175 wCoreAChecked20_c6
    (FastTable.join _ 7175 25 150 wCoreAChecked20_c7
    (FastTable.join _ 7200 25 125 wCoreAChecked20_c8
    (FastTable.join _ 7225 25 100 wCoreAChecked20_c9
    (FastTable.join _ 7250 25 75 wCoreAChecked20_c10
    (FastTable.join _ 7275 25 50 wCoreAChecked20_c11
    (FastTable.join _ 7300 25 25 wCoreAChecked20_c12
    (wCoreAChecked20_c13)))))))))))))

private theorem wCoreAChecked21_c0 : (List.range' 7350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c1 : (List.range' 7375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c2 : (List.range' 7400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c3 : (List.range' 7425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c4 : (List.range' 7450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c5 : (List.range' 7475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c6 : (List.range' 7500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c7 : (List.range' 7525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c8 : (List.range' 7550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c9 : (List.range' 7575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c10 : (List.range' 7600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c11 : (List.range' 7625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c12 : (List.range' 7650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked21_c13 : (List.range' 7675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked21 : (List.range' 7350 350).all wCoreACheck=true :=
  FastTable.join _ 7350 25 325 wCoreAChecked21_c0
    (FastTable.join _ 7375 25 300 wCoreAChecked21_c1
    (FastTable.join _ 7400 25 275 wCoreAChecked21_c2
    (FastTable.join _ 7425 25 250 wCoreAChecked21_c3
    (FastTable.join _ 7450 25 225 wCoreAChecked21_c4
    (FastTable.join _ 7475 25 200 wCoreAChecked21_c5
    (FastTable.join _ 7500 25 175 wCoreAChecked21_c6
    (FastTable.join _ 7525 25 150 wCoreAChecked21_c7
    (FastTable.join _ 7550 25 125 wCoreAChecked21_c8
    (FastTable.join _ 7575 25 100 wCoreAChecked21_c9
    (FastTable.join _ 7600 25 75 wCoreAChecked21_c10
    (FastTable.join _ 7625 25 50 wCoreAChecked21_c11
    (FastTable.join _ 7650 25 25 wCoreAChecked21_c12
    (wCoreAChecked21_c13)))))))))))))

private theorem wCoreAChecked22_c0 : (List.range' 7700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c1 : (List.range' 7725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c2 : (List.range' 7750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c3 : (List.range' 7775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c4 : (List.range' 7800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c5 : (List.range' 7825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c6 : (List.range' 7850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c7 : (List.range' 7875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c8 : (List.range' 7900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c9 : (List.range' 7925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c10 : (List.range' 7950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c11 : (List.range' 7975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c12 : (List.range' 8000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked22_c13 : (List.range' 8025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked22 : (List.range' 7700 350).all wCoreACheck=true :=
  FastTable.join _ 7700 25 325 wCoreAChecked22_c0
    (FastTable.join _ 7725 25 300 wCoreAChecked22_c1
    (FastTable.join _ 7750 25 275 wCoreAChecked22_c2
    (FastTable.join _ 7775 25 250 wCoreAChecked22_c3
    (FastTable.join _ 7800 25 225 wCoreAChecked22_c4
    (FastTable.join _ 7825 25 200 wCoreAChecked22_c5
    (FastTable.join _ 7850 25 175 wCoreAChecked22_c6
    (FastTable.join _ 7875 25 150 wCoreAChecked22_c7
    (FastTable.join _ 7900 25 125 wCoreAChecked22_c8
    (FastTable.join _ 7925 25 100 wCoreAChecked22_c9
    (FastTable.join _ 7950 25 75 wCoreAChecked22_c10
    (FastTable.join _ 7975 25 50 wCoreAChecked22_c11
    (FastTable.join _ 8000 25 25 wCoreAChecked22_c12
    (wCoreAChecked22_c13)))))))))))))

private theorem wCoreAChecked23_c0 : (List.range' 8050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c1 : (List.range' 8075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c2 : (List.range' 8100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c3 : (List.range' 8125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c4 : (List.range' 8150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c5 : (List.range' 8175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c6 : (List.range' 8200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c7 : (List.range' 8225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c8 : (List.range' 8250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c9 : (List.range' 8275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c10 : (List.range' 8300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c11 : (List.range' 8325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c12 : (List.range' 8350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked23_c13 : (List.range' 8375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked23 : (List.range' 8050 350).all wCoreACheck=true :=
  FastTable.join _ 8050 25 325 wCoreAChecked23_c0
    (FastTable.join _ 8075 25 300 wCoreAChecked23_c1
    (FastTable.join _ 8100 25 275 wCoreAChecked23_c2
    (FastTable.join _ 8125 25 250 wCoreAChecked23_c3
    (FastTable.join _ 8150 25 225 wCoreAChecked23_c4
    (FastTable.join _ 8175 25 200 wCoreAChecked23_c5
    (FastTable.join _ 8200 25 175 wCoreAChecked23_c6
    (FastTable.join _ 8225 25 150 wCoreAChecked23_c7
    (FastTable.join _ 8250 25 125 wCoreAChecked23_c8
    (FastTable.join _ 8275 25 100 wCoreAChecked23_c9
    (FastTable.join _ 8300 25 75 wCoreAChecked23_c10
    (FastTable.join _ 8325 25 50 wCoreAChecked23_c11
    (FastTable.join _ 8350 25 25 wCoreAChecked23_c12
    (wCoreAChecked23_c13)))))))))))))

private theorem wCoreAChecked24_c0 : (List.range' 8400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c1 : (List.range' 8425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c2 : (List.range' 8450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c3 : (List.range' 8475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c4 : (List.range' 8500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c5 : (List.range' 8525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c6 : (List.range' 8550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c7 : (List.range' 8575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c8 : (List.range' 8600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c9 : (List.range' 8625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c10 : (List.range' 8650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c11 : (List.range' 8675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c12 : (List.range' 8700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked24_c13 : (List.range' 8725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked24 : (List.range' 8400 350).all wCoreACheck=true :=
  FastTable.join _ 8400 25 325 wCoreAChecked24_c0
    (FastTable.join _ 8425 25 300 wCoreAChecked24_c1
    (FastTable.join _ 8450 25 275 wCoreAChecked24_c2
    (FastTable.join _ 8475 25 250 wCoreAChecked24_c3
    (FastTable.join _ 8500 25 225 wCoreAChecked24_c4
    (FastTable.join _ 8525 25 200 wCoreAChecked24_c5
    (FastTable.join _ 8550 25 175 wCoreAChecked24_c6
    (FastTable.join _ 8575 25 150 wCoreAChecked24_c7
    (FastTable.join _ 8600 25 125 wCoreAChecked24_c8
    (FastTable.join _ 8625 25 100 wCoreAChecked24_c9
    (FastTable.join _ 8650 25 75 wCoreAChecked24_c10
    (FastTable.join _ 8675 25 50 wCoreAChecked24_c11
    (FastTable.join _ 8700 25 25 wCoreAChecked24_c12
    (wCoreAChecked24_c13)))))))))))))

private theorem wCoreAChecked25_c0 : (List.range' 8750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c1 : (List.range' 8775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c2 : (List.range' 8800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c3 : (List.range' 8825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c4 : (List.range' 8850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c5 : (List.range' 8875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c6 : (List.range' 8900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c7 : (List.range' 8925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c8 : (List.range' 8950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c9 : (List.range' 8975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c10 : (List.range' 9000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c11 : (List.range' 9025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c12 : (List.range' 9050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked25_c13 : (List.range' 9075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked25 : (List.range' 8750 350).all wCoreACheck=true :=
  FastTable.join _ 8750 25 325 wCoreAChecked25_c0
    (FastTable.join _ 8775 25 300 wCoreAChecked25_c1
    (FastTable.join _ 8800 25 275 wCoreAChecked25_c2
    (FastTable.join _ 8825 25 250 wCoreAChecked25_c3
    (FastTable.join _ 8850 25 225 wCoreAChecked25_c4
    (FastTable.join _ 8875 25 200 wCoreAChecked25_c5
    (FastTable.join _ 8900 25 175 wCoreAChecked25_c6
    (FastTable.join _ 8925 25 150 wCoreAChecked25_c7
    (FastTable.join _ 8950 25 125 wCoreAChecked25_c8
    (FastTable.join _ 8975 25 100 wCoreAChecked25_c9
    (FastTable.join _ 9000 25 75 wCoreAChecked25_c10
    (FastTable.join _ 9025 25 50 wCoreAChecked25_c11
    (FastTable.join _ 9050 25 25 wCoreAChecked25_c12
    (wCoreAChecked25_c13)))))))))))))

private theorem wCoreAChecked26_c0 : (List.range' 9100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c1 : (List.range' 9125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c2 : (List.range' 9150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c3 : (List.range' 9175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c4 : (List.range' 9200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c5 : (List.range' 9225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c6 : (List.range' 9250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c7 : (List.range' 9275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c8 : (List.range' 9300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c9 : (List.range' 9325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c10 : (List.range' 9350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c11 : (List.range' 9375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c12 : (List.range' 9400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked26_c13 : (List.range' 9425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked26 : (List.range' 9100 350).all wCoreACheck=true :=
  FastTable.join _ 9100 25 325 wCoreAChecked26_c0
    (FastTable.join _ 9125 25 300 wCoreAChecked26_c1
    (FastTable.join _ 9150 25 275 wCoreAChecked26_c2
    (FastTable.join _ 9175 25 250 wCoreAChecked26_c3
    (FastTable.join _ 9200 25 225 wCoreAChecked26_c4
    (FastTable.join _ 9225 25 200 wCoreAChecked26_c5
    (FastTable.join _ 9250 25 175 wCoreAChecked26_c6
    (FastTable.join _ 9275 25 150 wCoreAChecked26_c7
    (FastTable.join _ 9300 25 125 wCoreAChecked26_c8
    (FastTable.join _ 9325 25 100 wCoreAChecked26_c9
    (FastTable.join _ 9350 25 75 wCoreAChecked26_c10
    (FastTable.join _ 9375 25 50 wCoreAChecked26_c11
    (FastTable.join _ 9400 25 25 wCoreAChecked26_c12
    (wCoreAChecked26_c13)))))))))))))

private theorem wCoreAChecked27_c0 : (List.range' 9450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c1 : (List.range' 9475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c2 : (List.range' 9500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c3 : (List.range' 9525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c4 : (List.range' 9550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c5 : (List.range' 9575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c6 : (List.range' 9600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c7 : (List.range' 9625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c8 : (List.range' 9650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c9 : (List.range' 9675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c10 : (List.range' 9700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c11 : (List.range' 9725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c12 : (List.range' 9750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked27_c13 : (List.range' 9775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked27 : (List.range' 9450 350).all wCoreACheck=true :=
  FastTable.join _ 9450 25 325 wCoreAChecked27_c0
    (FastTable.join _ 9475 25 300 wCoreAChecked27_c1
    (FastTable.join _ 9500 25 275 wCoreAChecked27_c2
    (FastTable.join _ 9525 25 250 wCoreAChecked27_c3
    (FastTable.join _ 9550 25 225 wCoreAChecked27_c4
    (FastTable.join _ 9575 25 200 wCoreAChecked27_c5
    (FastTable.join _ 9600 25 175 wCoreAChecked27_c6
    (FastTable.join _ 9625 25 150 wCoreAChecked27_c7
    (FastTable.join _ 9650 25 125 wCoreAChecked27_c8
    (FastTable.join _ 9675 25 100 wCoreAChecked27_c9
    (FastTable.join _ 9700 25 75 wCoreAChecked27_c10
    (FastTable.join _ 9725 25 50 wCoreAChecked27_c11
    (FastTable.join _ 9750 25 25 wCoreAChecked27_c12
    (wCoreAChecked27_c13)))))))))))))

private theorem wCoreAChecked28_c0 : (List.range' 9800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c1 : (List.range' 9825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c2 : (List.range' 9850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c3 : (List.range' 9875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c4 : (List.range' 9900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c5 : (List.range' 9925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c6 : (List.range' 9950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c7 : (List.range' 9975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c8 : (List.range' 10000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c9 : (List.range' 10025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c10 : (List.range' 10050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c11 : (List.range' 10075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c12 : (List.range' 10100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked28_c13 : (List.range' 10125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked28 : (List.range' 9800 350).all wCoreACheck=true :=
  FastTable.join _ 9800 25 325 wCoreAChecked28_c0
    (FastTable.join _ 9825 25 300 wCoreAChecked28_c1
    (FastTable.join _ 9850 25 275 wCoreAChecked28_c2
    (FastTable.join _ 9875 25 250 wCoreAChecked28_c3
    (FastTable.join _ 9900 25 225 wCoreAChecked28_c4
    (FastTable.join _ 9925 25 200 wCoreAChecked28_c5
    (FastTable.join _ 9950 25 175 wCoreAChecked28_c6
    (FastTable.join _ 9975 25 150 wCoreAChecked28_c7
    (FastTable.join _ 10000 25 125 wCoreAChecked28_c8
    (FastTable.join _ 10025 25 100 wCoreAChecked28_c9
    (FastTable.join _ 10050 25 75 wCoreAChecked28_c10
    (FastTable.join _ 10075 25 50 wCoreAChecked28_c11
    (FastTable.join _ 10100 25 25 wCoreAChecked28_c12
    (wCoreAChecked28_c13)))))))))))))

private theorem wCoreAChecked29_c0 : (List.range' 10150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c1 : (List.range' 10175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c2 : (List.range' 10200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c3 : (List.range' 10225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c4 : (List.range' 10250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c5 : (List.range' 10275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c6 : (List.range' 10300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c7 : (List.range' 10325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c8 : (List.range' 10350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c9 : (List.range' 10375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c10 : (List.range' 10400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c11 : (List.range' 10425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c12 : (List.range' 10450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked29_c13 : (List.range' 10475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked29 : (List.range' 10150 350).all wCoreACheck=true :=
  FastTable.join _ 10150 25 325 wCoreAChecked29_c0
    (FastTable.join _ 10175 25 300 wCoreAChecked29_c1
    (FastTable.join _ 10200 25 275 wCoreAChecked29_c2
    (FastTable.join _ 10225 25 250 wCoreAChecked29_c3
    (FastTable.join _ 10250 25 225 wCoreAChecked29_c4
    (FastTable.join _ 10275 25 200 wCoreAChecked29_c5
    (FastTable.join _ 10300 25 175 wCoreAChecked29_c6
    (FastTable.join _ 10325 25 150 wCoreAChecked29_c7
    (FastTable.join _ 10350 25 125 wCoreAChecked29_c8
    (FastTable.join _ 10375 25 100 wCoreAChecked29_c9
    (FastTable.join _ 10400 25 75 wCoreAChecked29_c10
    (FastTable.join _ 10425 25 50 wCoreAChecked29_c11
    (FastTable.join _ 10450 25 25 wCoreAChecked29_c12
    (wCoreAChecked29_c13)))))))))))))


end
end ConvexUnfolding.SectionJ.Canonical
