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

private theorem wCoreAChecked40_c0 : (List.range' 14000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c1 : (List.range' 14025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c2 : (List.range' 14050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c3 : (List.range' 14075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c4 : (List.range' 14100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c5 : (List.range' 14125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c6 : (List.range' 14150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c7 : (List.range' 14175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c8 : (List.range' 14200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c9 : (List.range' 14225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c10 : (List.range' 14250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c11 : (List.range' 14275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c12 : (List.range' 14300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked40_c13 : (List.range' 14325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked40 : (List.range' 14000 350).all wCoreACheck=true :=
  FastTable.join _ 14000 25 325 wCoreAChecked40_c0
    (FastTable.join _ 14025 25 300 wCoreAChecked40_c1
    (FastTable.join _ 14050 25 275 wCoreAChecked40_c2
    (FastTable.join _ 14075 25 250 wCoreAChecked40_c3
    (FastTable.join _ 14100 25 225 wCoreAChecked40_c4
    (FastTable.join _ 14125 25 200 wCoreAChecked40_c5
    (FastTable.join _ 14150 25 175 wCoreAChecked40_c6
    (FastTable.join _ 14175 25 150 wCoreAChecked40_c7
    (FastTable.join _ 14200 25 125 wCoreAChecked40_c8
    (FastTable.join _ 14225 25 100 wCoreAChecked40_c9
    (FastTable.join _ 14250 25 75 wCoreAChecked40_c10
    (FastTable.join _ 14275 25 50 wCoreAChecked40_c11
    (FastTable.join _ 14300 25 25 wCoreAChecked40_c12
    (wCoreAChecked40_c13)))))))))))))

private theorem wCoreAChecked41_c0 : (List.range' 14350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c1 : (List.range' 14375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c2 : (List.range' 14400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c3 : (List.range' 14425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c4 : (List.range' 14450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c5 : (List.range' 14475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c6 : (List.range' 14500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c7 : (List.range' 14525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c8 : (List.range' 14550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c9 : (List.range' 14575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c10 : (List.range' 14600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c11 : (List.range' 14625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c12 : (List.range' 14650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked41_c13 : (List.range' 14675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked41 : (List.range' 14350 350).all wCoreACheck=true :=
  FastTable.join _ 14350 25 325 wCoreAChecked41_c0
    (FastTable.join _ 14375 25 300 wCoreAChecked41_c1
    (FastTable.join _ 14400 25 275 wCoreAChecked41_c2
    (FastTable.join _ 14425 25 250 wCoreAChecked41_c3
    (FastTable.join _ 14450 25 225 wCoreAChecked41_c4
    (FastTable.join _ 14475 25 200 wCoreAChecked41_c5
    (FastTable.join _ 14500 25 175 wCoreAChecked41_c6
    (FastTable.join _ 14525 25 150 wCoreAChecked41_c7
    (FastTable.join _ 14550 25 125 wCoreAChecked41_c8
    (FastTable.join _ 14575 25 100 wCoreAChecked41_c9
    (FastTable.join _ 14600 25 75 wCoreAChecked41_c10
    (FastTable.join _ 14625 25 50 wCoreAChecked41_c11
    (FastTable.join _ 14650 25 25 wCoreAChecked41_c12
    (wCoreAChecked41_c13)))))))))))))

private theorem wCoreAChecked42_c0 : (List.range' 14700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c1 : (List.range' 14725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c2 : (List.range' 14750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c3 : (List.range' 14775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c4 : (List.range' 14800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c5 : (List.range' 14825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c6 : (List.range' 14850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c7 : (List.range' 14875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c8 : (List.range' 14900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c9 : (List.range' 14925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c10 : (List.range' 14950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c11 : (List.range' 14975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c12 : (List.range' 15000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked42_c13 : (List.range' 15025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked42 : (List.range' 14700 350).all wCoreACheck=true :=
  FastTable.join _ 14700 25 325 wCoreAChecked42_c0
    (FastTable.join _ 14725 25 300 wCoreAChecked42_c1
    (FastTable.join _ 14750 25 275 wCoreAChecked42_c2
    (FastTable.join _ 14775 25 250 wCoreAChecked42_c3
    (FastTable.join _ 14800 25 225 wCoreAChecked42_c4
    (FastTable.join _ 14825 25 200 wCoreAChecked42_c5
    (FastTable.join _ 14850 25 175 wCoreAChecked42_c6
    (FastTable.join _ 14875 25 150 wCoreAChecked42_c7
    (FastTable.join _ 14900 25 125 wCoreAChecked42_c8
    (FastTable.join _ 14925 25 100 wCoreAChecked42_c9
    (FastTable.join _ 14950 25 75 wCoreAChecked42_c10
    (FastTable.join _ 14975 25 50 wCoreAChecked42_c11
    (FastTable.join _ 15000 25 25 wCoreAChecked42_c12
    (wCoreAChecked42_c13)))))))))))))

private theorem wCoreAChecked43_c0 : (List.range' 15050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c1 : (List.range' 15075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c2 : (List.range' 15100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c3 : (List.range' 15125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c4 : (List.range' 15150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c5 : (List.range' 15175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c6 : (List.range' 15200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c7 : (List.range' 15225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c8 : (List.range' 15250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c9 : (List.range' 15275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c10 : (List.range' 15300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c11 : (List.range' 15325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c12 : (List.range' 15350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked43_c13 : (List.range' 15375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked43 : (List.range' 15050 350).all wCoreACheck=true :=
  FastTable.join _ 15050 25 325 wCoreAChecked43_c0
    (FastTable.join _ 15075 25 300 wCoreAChecked43_c1
    (FastTable.join _ 15100 25 275 wCoreAChecked43_c2
    (FastTable.join _ 15125 25 250 wCoreAChecked43_c3
    (FastTable.join _ 15150 25 225 wCoreAChecked43_c4
    (FastTable.join _ 15175 25 200 wCoreAChecked43_c5
    (FastTable.join _ 15200 25 175 wCoreAChecked43_c6
    (FastTable.join _ 15225 25 150 wCoreAChecked43_c7
    (FastTable.join _ 15250 25 125 wCoreAChecked43_c8
    (FastTable.join _ 15275 25 100 wCoreAChecked43_c9
    (FastTable.join _ 15300 25 75 wCoreAChecked43_c10
    (FastTable.join _ 15325 25 50 wCoreAChecked43_c11
    (FastTable.join _ 15350 25 25 wCoreAChecked43_c12
    (wCoreAChecked43_c13)))))))))))))

private theorem wCoreAChecked44_c0 : (List.range' 15400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c1 : (List.range' 15425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c2 : (List.range' 15450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c3 : (List.range' 15475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c4 : (List.range' 15500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c5 : (List.range' 15525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c6 : (List.range' 15550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c7 : (List.range' 15575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c8 : (List.range' 15600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c9 : (List.range' 15625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c10 : (List.range' 15650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c11 : (List.range' 15675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c12 : (List.range' 15700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked44_c13 : (List.range' 15725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked44 : (List.range' 15400 350).all wCoreACheck=true :=
  FastTable.join _ 15400 25 325 wCoreAChecked44_c0
    (FastTable.join _ 15425 25 300 wCoreAChecked44_c1
    (FastTable.join _ 15450 25 275 wCoreAChecked44_c2
    (FastTable.join _ 15475 25 250 wCoreAChecked44_c3
    (FastTable.join _ 15500 25 225 wCoreAChecked44_c4
    (FastTable.join _ 15525 25 200 wCoreAChecked44_c5
    (FastTable.join _ 15550 25 175 wCoreAChecked44_c6
    (FastTable.join _ 15575 25 150 wCoreAChecked44_c7
    (FastTable.join _ 15600 25 125 wCoreAChecked44_c8
    (FastTable.join _ 15625 25 100 wCoreAChecked44_c9
    (FastTable.join _ 15650 25 75 wCoreAChecked44_c10
    (FastTable.join _ 15675 25 50 wCoreAChecked44_c11
    (FastTable.join _ 15700 25 25 wCoreAChecked44_c12
    (wCoreAChecked44_c13)))))))))))))

private theorem wCoreAChecked45_c0 : (List.range' 15750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c1 : (List.range' 15775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c2 : (List.range' 15800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c3 : (List.range' 15825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c4 : (List.range' 15850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c5 : (List.range' 15875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c6 : (List.range' 15900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c7 : (List.range' 15925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c8 : (List.range' 15950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c9 : (List.range' 15975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c10 : (List.range' 16000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c11 : (List.range' 16025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c12 : (List.range' 16050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked45_c13 : (List.range' 16075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked45 : (List.range' 15750 350).all wCoreACheck=true :=
  FastTable.join _ 15750 25 325 wCoreAChecked45_c0
    (FastTable.join _ 15775 25 300 wCoreAChecked45_c1
    (FastTable.join _ 15800 25 275 wCoreAChecked45_c2
    (FastTable.join _ 15825 25 250 wCoreAChecked45_c3
    (FastTable.join _ 15850 25 225 wCoreAChecked45_c4
    (FastTable.join _ 15875 25 200 wCoreAChecked45_c5
    (FastTable.join _ 15900 25 175 wCoreAChecked45_c6
    (FastTable.join _ 15925 25 150 wCoreAChecked45_c7
    (FastTable.join _ 15950 25 125 wCoreAChecked45_c8
    (FastTable.join _ 15975 25 100 wCoreAChecked45_c9
    (FastTable.join _ 16000 25 75 wCoreAChecked45_c10
    (FastTable.join _ 16025 25 50 wCoreAChecked45_c11
    (FastTable.join _ 16050 25 25 wCoreAChecked45_c12
    (wCoreAChecked45_c13)))))))))))))

private theorem wCoreAChecked46_c0 : (List.range' 16100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c1 : (List.range' 16125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c2 : (List.range' 16150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c3 : (List.range' 16175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c4 : (List.range' 16200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c5 : (List.range' 16225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c6 : (List.range' 16250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c7 : (List.range' 16275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c8 : (List.range' 16300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c9 : (List.range' 16325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c10 : (List.range' 16350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c11 : (List.range' 16375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c12 : (List.range' 16400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked46_c13 : (List.range' 16425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked46 : (List.range' 16100 350).all wCoreACheck=true :=
  FastTable.join _ 16100 25 325 wCoreAChecked46_c0
    (FastTable.join _ 16125 25 300 wCoreAChecked46_c1
    (FastTable.join _ 16150 25 275 wCoreAChecked46_c2
    (FastTable.join _ 16175 25 250 wCoreAChecked46_c3
    (FastTable.join _ 16200 25 225 wCoreAChecked46_c4
    (FastTable.join _ 16225 25 200 wCoreAChecked46_c5
    (FastTable.join _ 16250 25 175 wCoreAChecked46_c6
    (FastTable.join _ 16275 25 150 wCoreAChecked46_c7
    (FastTable.join _ 16300 25 125 wCoreAChecked46_c8
    (FastTable.join _ 16325 25 100 wCoreAChecked46_c9
    (FastTable.join _ 16350 25 75 wCoreAChecked46_c10
    (FastTable.join _ 16375 25 50 wCoreAChecked46_c11
    (FastTable.join _ 16400 25 25 wCoreAChecked46_c12
    (wCoreAChecked46_c13)))))))))))))

private theorem wCoreAChecked47_c0 : (List.range' 16450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c1 : (List.range' 16475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c2 : (List.range' 16500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c3 : (List.range' 16525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c4 : (List.range' 16550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c5 : (List.range' 16575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c6 : (List.range' 16600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c7 : (List.range' 16625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c8 : (List.range' 16650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c9 : (List.range' 16675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c10 : (List.range' 16700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c11 : (List.range' 16725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c12 : (List.range' 16750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked47_c13 : (List.range' 16775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked47 : (List.range' 16450 350).all wCoreACheck=true :=
  FastTable.join _ 16450 25 325 wCoreAChecked47_c0
    (FastTable.join _ 16475 25 300 wCoreAChecked47_c1
    (FastTable.join _ 16500 25 275 wCoreAChecked47_c2
    (FastTable.join _ 16525 25 250 wCoreAChecked47_c3
    (FastTable.join _ 16550 25 225 wCoreAChecked47_c4
    (FastTable.join _ 16575 25 200 wCoreAChecked47_c5
    (FastTable.join _ 16600 25 175 wCoreAChecked47_c6
    (FastTable.join _ 16625 25 150 wCoreAChecked47_c7
    (FastTable.join _ 16650 25 125 wCoreAChecked47_c8
    (FastTable.join _ 16675 25 100 wCoreAChecked47_c9
    (FastTable.join _ 16700 25 75 wCoreAChecked47_c10
    (FastTable.join _ 16725 25 50 wCoreAChecked47_c11
    (FastTable.join _ 16750 25 25 wCoreAChecked47_c12
    (wCoreAChecked47_c13)))))))))))))

private theorem wCoreAChecked48_c0 : (List.range' 16800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c1 : (List.range' 16825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c2 : (List.range' 16850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c3 : (List.range' 16875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c4 : (List.range' 16900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c5 : (List.range' 16925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c6 : (List.range' 16950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c7 : (List.range' 16975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c8 : (List.range' 17000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c9 : (List.range' 17025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c10 : (List.range' 17050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c11 : (List.range' 17075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c12 : (List.range' 17100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked48_c13 : (List.range' 17125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked48 : (List.range' 16800 350).all wCoreACheck=true :=
  FastTable.join _ 16800 25 325 wCoreAChecked48_c0
    (FastTable.join _ 16825 25 300 wCoreAChecked48_c1
    (FastTable.join _ 16850 25 275 wCoreAChecked48_c2
    (FastTable.join _ 16875 25 250 wCoreAChecked48_c3
    (FastTable.join _ 16900 25 225 wCoreAChecked48_c4
    (FastTable.join _ 16925 25 200 wCoreAChecked48_c5
    (FastTable.join _ 16950 25 175 wCoreAChecked48_c6
    (FastTable.join _ 16975 25 150 wCoreAChecked48_c7
    (FastTable.join _ 17000 25 125 wCoreAChecked48_c8
    (FastTable.join _ 17025 25 100 wCoreAChecked48_c9
    (FastTable.join _ 17050 25 75 wCoreAChecked48_c10
    (FastTable.join _ 17075 25 50 wCoreAChecked48_c11
    (FastTable.join _ 17100 25 25 wCoreAChecked48_c12
    (wCoreAChecked48_c13)))))))))))))

private theorem wCoreAChecked49_c0 : (List.range' 17150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c1 : (List.range' 17175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c2 : (List.range' 17200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c3 : (List.range' 17225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c4 : (List.range' 17250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c5 : (List.range' 17275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c6 : (List.range' 17300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c7 : (List.range' 17325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c8 : (List.range' 17350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c9 : (List.range' 17375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c10 : (List.range' 17400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c11 : (List.range' 17425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c12 : (List.range' 17450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked49_c13 : (List.range' 17475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked49 : (List.range' 17150 350).all wCoreACheck=true :=
  FastTable.join _ 17150 25 325 wCoreAChecked49_c0
    (FastTable.join _ 17175 25 300 wCoreAChecked49_c1
    (FastTable.join _ 17200 25 275 wCoreAChecked49_c2
    (FastTable.join _ 17225 25 250 wCoreAChecked49_c3
    (FastTable.join _ 17250 25 225 wCoreAChecked49_c4
    (FastTable.join _ 17275 25 200 wCoreAChecked49_c5
    (FastTable.join _ 17300 25 175 wCoreAChecked49_c6
    (FastTable.join _ 17325 25 150 wCoreAChecked49_c7
    (FastTable.join _ 17350 25 125 wCoreAChecked49_c8
    (FastTable.join _ 17375 25 100 wCoreAChecked49_c9
    (FastTable.join _ 17400 25 75 wCoreAChecked49_c10
    (FastTable.join _ 17425 25 50 wCoreAChecked49_c11
    (FastTable.join _ 17450 25 25 wCoreAChecked49_c12
    (wCoreAChecked49_c13)))))))))))))


end
end ConvexUnfolding.SectionJ.Canonical
