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

private theorem wCoreAChecked50_c0 : (List.range' 17500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c1 : (List.range' 17525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c2 : (List.range' 17550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c3 : (List.range' 17575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c4 : (List.range' 17600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c5 : (List.range' 17625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c6 : (List.range' 17650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c7 : (List.range' 17675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c8 : (List.range' 17700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c9 : (List.range' 17725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c10 : (List.range' 17750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c11 : (List.range' 17775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c12 : (List.range' 17800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked50_c13 : (List.range' 17825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked50 : (List.range' 17500 350).all wCoreACheck=true :=
  FastTable.join _ 17500 25 325 wCoreAChecked50_c0
    (FastTable.join _ 17525 25 300 wCoreAChecked50_c1
    (FastTable.join _ 17550 25 275 wCoreAChecked50_c2
    (FastTable.join _ 17575 25 250 wCoreAChecked50_c3
    (FastTable.join _ 17600 25 225 wCoreAChecked50_c4
    (FastTable.join _ 17625 25 200 wCoreAChecked50_c5
    (FastTable.join _ 17650 25 175 wCoreAChecked50_c6
    (FastTable.join _ 17675 25 150 wCoreAChecked50_c7
    (FastTable.join _ 17700 25 125 wCoreAChecked50_c8
    (FastTable.join _ 17725 25 100 wCoreAChecked50_c9
    (FastTable.join _ 17750 25 75 wCoreAChecked50_c10
    (FastTable.join _ 17775 25 50 wCoreAChecked50_c11
    (FastTable.join _ 17800 25 25 wCoreAChecked50_c12
    (wCoreAChecked50_c13)))))))))))))

private theorem wCoreAChecked51_c0 : (List.range' 17850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c1 : (List.range' 17875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c2 : (List.range' 17900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c3 : (List.range' 17925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c4 : (List.range' 17950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c5 : (List.range' 17975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c6 : (List.range' 18000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c7 : (List.range' 18025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c8 : (List.range' 18050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c9 : (List.range' 18075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c10 : (List.range' 18100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c11 : (List.range' 18125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c12 : (List.range' 18150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked51_c13 : (List.range' 18175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked51 : (List.range' 17850 350).all wCoreACheck=true :=
  FastTable.join _ 17850 25 325 wCoreAChecked51_c0
    (FastTable.join _ 17875 25 300 wCoreAChecked51_c1
    (FastTable.join _ 17900 25 275 wCoreAChecked51_c2
    (FastTable.join _ 17925 25 250 wCoreAChecked51_c3
    (FastTable.join _ 17950 25 225 wCoreAChecked51_c4
    (FastTable.join _ 17975 25 200 wCoreAChecked51_c5
    (FastTable.join _ 18000 25 175 wCoreAChecked51_c6
    (FastTable.join _ 18025 25 150 wCoreAChecked51_c7
    (FastTable.join _ 18050 25 125 wCoreAChecked51_c8
    (FastTable.join _ 18075 25 100 wCoreAChecked51_c9
    (FastTable.join _ 18100 25 75 wCoreAChecked51_c10
    (FastTable.join _ 18125 25 50 wCoreAChecked51_c11
    (FastTable.join _ 18150 25 25 wCoreAChecked51_c12
    (wCoreAChecked51_c13)))))))))))))

private theorem wCoreAChecked52_c0 : (List.range' 18200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c1 : (List.range' 18225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c2 : (List.range' 18250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c3 : (List.range' 18275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c4 : (List.range' 18300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c5 : (List.range' 18325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c6 : (List.range' 18350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c7 : (List.range' 18375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c8 : (List.range' 18400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c9 : (List.range' 18425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c10 : (List.range' 18450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c11 : (List.range' 18475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c12 : (List.range' 18500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked52_c13 : (List.range' 18525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked52 : (List.range' 18200 350).all wCoreACheck=true :=
  FastTable.join _ 18200 25 325 wCoreAChecked52_c0
    (FastTable.join _ 18225 25 300 wCoreAChecked52_c1
    (FastTable.join _ 18250 25 275 wCoreAChecked52_c2
    (FastTable.join _ 18275 25 250 wCoreAChecked52_c3
    (FastTable.join _ 18300 25 225 wCoreAChecked52_c4
    (FastTable.join _ 18325 25 200 wCoreAChecked52_c5
    (FastTable.join _ 18350 25 175 wCoreAChecked52_c6
    (FastTable.join _ 18375 25 150 wCoreAChecked52_c7
    (FastTable.join _ 18400 25 125 wCoreAChecked52_c8
    (FastTable.join _ 18425 25 100 wCoreAChecked52_c9
    (FastTable.join _ 18450 25 75 wCoreAChecked52_c10
    (FastTable.join _ 18475 25 50 wCoreAChecked52_c11
    (FastTable.join _ 18500 25 25 wCoreAChecked52_c12
    (wCoreAChecked52_c13)))))))))))))

private theorem wCoreAChecked53_c0 : (List.range' 18550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c1 : (List.range' 18575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c2 : (List.range' 18600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c3 : (List.range' 18625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c4 : (List.range' 18650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c5 : (List.range' 18675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c6 : (List.range' 18700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c7 : (List.range' 18725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c8 : (List.range' 18750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c9 : (List.range' 18775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c10 : (List.range' 18800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c11 : (List.range' 18825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c12 : (List.range' 18850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked53_c13 : (List.range' 18875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked53 : (List.range' 18550 350).all wCoreACheck=true :=
  FastTable.join _ 18550 25 325 wCoreAChecked53_c0
    (FastTable.join _ 18575 25 300 wCoreAChecked53_c1
    (FastTable.join _ 18600 25 275 wCoreAChecked53_c2
    (FastTable.join _ 18625 25 250 wCoreAChecked53_c3
    (FastTable.join _ 18650 25 225 wCoreAChecked53_c4
    (FastTable.join _ 18675 25 200 wCoreAChecked53_c5
    (FastTable.join _ 18700 25 175 wCoreAChecked53_c6
    (FastTable.join _ 18725 25 150 wCoreAChecked53_c7
    (FastTable.join _ 18750 25 125 wCoreAChecked53_c8
    (FastTable.join _ 18775 25 100 wCoreAChecked53_c9
    (FastTable.join _ 18800 25 75 wCoreAChecked53_c10
    (FastTable.join _ 18825 25 50 wCoreAChecked53_c11
    (FastTable.join _ 18850 25 25 wCoreAChecked53_c12
    (wCoreAChecked53_c13)))))))))))))

private theorem wCoreAChecked54_c0 : (List.range' 18900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c1 : (List.range' 18925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c2 : (List.range' 18950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c3 : (List.range' 18975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c4 : (List.range' 19000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c5 : (List.range' 19025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c6 : (List.range' 19050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c7 : (List.range' 19075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c8 : (List.range' 19100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c9 : (List.range' 19125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c10 : (List.range' 19150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c11 : (List.range' 19175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c12 : (List.range' 19200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked54_c13 : (List.range' 19225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked54 : (List.range' 18900 350).all wCoreACheck=true :=
  FastTable.join _ 18900 25 325 wCoreAChecked54_c0
    (FastTable.join _ 18925 25 300 wCoreAChecked54_c1
    (FastTable.join _ 18950 25 275 wCoreAChecked54_c2
    (FastTable.join _ 18975 25 250 wCoreAChecked54_c3
    (FastTable.join _ 19000 25 225 wCoreAChecked54_c4
    (FastTable.join _ 19025 25 200 wCoreAChecked54_c5
    (FastTable.join _ 19050 25 175 wCoreAChecked54_c6
    (FastTable.join _ 19075 25 150 wCoreAChecked54_c7
    (FastTable.join _ 19100 25 125 wCoreAChecked54_c8
    (FastTable.join _ 19125 25 100 wCoreAChecked54_c9
    (FastTable.join _ 19150 25 75 wCoreAChecked54_c10
    (FastTable.join _ 19175 25 50 wCoreAChecked54_c11
    (FastTable.join _ 19200 25 25 wCoreAChecked54_c12
    (wCoreAChecked54_c13)))))))))))))

private theorem wCoreAChecked55_c0 : (List.range' 19250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c1 : (List.range' 19275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c2 : (List.range' 19300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c3 : (List.range' 19325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c4 : (List.range' 19350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c5 : (List.range' 19375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c6 : (List.range' 19400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c7 : (List.range' 19425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c8 : (List.range' 19450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c9 : (List.range' 19475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c10 : (List.range' 19500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c11 : (List.range' 19525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c12 : (List.range' 19550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked55_c13 : (List.range' 19575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked55 : (List.range' 19250 350).all wCoreACheck=true :=
  FastTable.join _ 19250 25 325 wCoreAChecked55_c0
    (FastTable.join _ 19275 25 300 wCoreAChecked55_c1
    (FastTable.join _ 19300 25 275 wCoreAChecked55_c2
    (FastTable.join _ 19325 25 250 wCoreAChecked55_c3
    (FastTable.join _ 19350 25 225 wCoreAChecked55_c4
    (FastTable.join _ 19375 25 200 wCoreAChecked55_c5
    (FastTable.join _ 19400 25 175 wCoreAChecked55_c6
    (FastTable.join _ 19425 25 150 wCoreAChecked55_c7
    (FastTable.join _ 19450 25 125 wCoreAChecked55_c8
    (FastTable.join _ 19475 25 100 wCoreAChecked55_c9
    (FastTable.join _ 19500 25 75 wCoreAChecked55_c10
    (FastTable.join _ 19525 25 50 wCoreAChecked55_c11
    (FastTable.join _ 19550 25 25 wCoreAChecked55_c12
    (wCoreAChecked55_c13)))))))))))))

private theorem wCoreAChecked56_c0 : (List.range' 19600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c1 : (List.range' 19625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c2 : (List.range' 19650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c3 : (List.range' 19675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c4 : (List.range' 19700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c5 : (List.range' 19725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c6 : (List.range' 19750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c7 : (List.range' 19775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c8 : (List.range' 19800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c9 : (List.range' 19825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c10 : (List.range' 19850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c11 : (List.range' 19875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c12 : (List.range' 19900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked56_c13 : (List.range' 19925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked56 : (List.range' 19600 350).all wCoreACheck=true :=
  FastTable.join _ 19600 25 325 wCoreAChecked56_c0
    (FastTable.join _ 19625 25 300 wCoreAChecked56_c1
    (FastTable.join _ 19650 25 275 wCoreAChecked56_c2
    (FastTable.join _ 19675 25 250 wCoreAChecked56_c3
    (FastTable.join _ 19700 25 225 wCoreAChecked56_c4
    (FastTable.join _ 19725 25 200 wCoreAChecked56_c5
    (FastTable.join _ 19750 25 175 wCoreAChecked56_c6
    (FastTable.join _ 19775 25 150 wCoreAChecked56_c7
    (FastTable.join _ 19800 25 125 wCoreAChecked56_c8
    (FastTable.join _ 19825 25 100 wCoreAChecked56_c9
    (FastTable.join _ 19850 25 75 wCoreAChecked56_c10
    (FastTable.join _ 19875 25 50 wCoreAChecked56_c11
    (FastTable.join _ 19900 25 25 wCoreAChecked56_c12
    (wCoreAChecked56_c13)))))))))))))

private theorem wCoreAChecked57_c0 : (List.range' 19950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c1 : (List.range' 19975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c2 : (List.range' 20000 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c3 : (List.range' 20025 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c4 : (List.range' 20050 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c5 : (List.range' 20075 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c6 : (List.range' 20100 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c7 : (List.range' 20125 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c8 : (List.range' 20150 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c9 : (List.range' 20175 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c10 : (List.range' 20200 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c11 : (List.range' 20225 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c12 : (List.range' 20250 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked57_c13 : (List.range' 20275 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked57 : (List.range' 19950 350).all wCoreACheck=true :=
  FastTable.join _ 19950 25 325 wCoreAChecked57_c0
    (FastTable.join _ 19975 25 300 wCoreAChecked57_c1
    (FastTable.join _ 20000 25 275 wCoreAChecked57_c2
    (FastTable.join _ 20025 25 250 wCoreAChecked57_c3
    (FastTable.join _ 20050 25 225 wCoreAChecked57_c4
    (FastTable.join _ 20075 25 200 wCoreAChecked57_c5
    (FastTable.join _ 20100 25 175 wCoreAChecked57_c6
    (FastTable.join _ 20125 25 150 wCoreAChecked57_c7
    (FastTable.join _ 20150 25 125 wCoreAChecked57_c8
    (FastTable.join _ 20175 25 100 wCoreAChecked57_c9
    (FastTable.join _ 20200 25 75 wCoreAChecked57_c10
    (FastTable.join _ 20225 25 50 wCoreAChecked57_c11
    (FastTable.join _ 20250 25 25 wCoreAChecked57_c12
    (wCoreAChecked57_c13)))))))))))))

private theorem wCoreAChecked58_c0 : (List.range' 20300 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c1 : (List.range' 20325 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c2 : (List.range' 20350 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c3 : (List.range' 20375 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c4 : (List.range' 20400 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c5 : (List.range' 20425 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c6 : (List.range' 20450 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c7 : (List.range' 20475 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c8 : (List.range' 20500 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c9 : (List.range' 20525 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c10 : (List.range' 20550 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c11 : (List.range' 20575 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c12 : (List.range' 20600 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked58_c13 : (List.range' 20625 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked58 : (List.range' 20300 350).all wCoreACheck=true :=
  FastTable.join _ 20300 25 325 wCoreAChecked58_c0
    (FastTable.join _ 20325 25 300 wCoreAChecked58_c1
    (FastTable.join _ 20350 25 275 wCoreAChecked58_c2
    (FastTable.join _ 20375 25 250 wCoreAChecked58_c3
    (FastTable.join _ 20400 25 225 wCoreAChecked58_c4
    (FastTable.join _ 20425 25 200 wCoreAChecked58_c5
    (FastTable.join _ 20450 25 175 wCoreAChecked58_c6
    (FastTable.join _ 20475 25 150 wCoreAChecked58_c7
    (FastTable.join _ 20500 25 125 wCoreAChecked58_c8
    (FastTable.join _ 20525 25 100 wCoreAChecked58_c9
    (FastTable.join _ 20550 25 75 wCoreAChecked58_c10
    (FastTable.join _ 20575 25 50 wCoreAChecked58_c11
    (FastTable.join _ 20600 25 25 wCoreAChecked58_c12
    (wCoreAChecked58_c13)))))))))))))

private theorem wCoreAChecked59_c0 : (List.range' 20650 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c1 : (List.range' 20675 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c2 : (List.range' 20700 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c3 : (List.range' 20725 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c4 : (List.range' 20750 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c5 : (List.range' 20775 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c6 : (List.range' 20800 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c7 : (List.range' 20825 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c8 : (List.range' 20850 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c9 : (List.range' 20875 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c10 : (List.range' 20900 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c11 : (List.range' 20925 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c12 : (List.range' 20950 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

private theorem wCoreAChecked59_c13 : (List.range' 20975 25).all wCoreACheck=true := by
  rw [← wCoreACheckF_eq]; decide +kernel

theorem wCoreAChecked59 : (List.range' 20650 350).all wCoreACheck=true :=
  FastTable.join _ 20650 25 325 wCoreAChecked59_c0
    (FastTable.join _ 20675 25 300 wCoreAChecked59_c1
    (FastTable.join _ 20700 25 275 wCoreAChecked59_c2
    (FastTable.join _ 20725 25 250 wCoreAChecked59_c3
    (FastTable.join _ 20750 25 225 wCoreAChecked59_c4
    (FastTable.join _ 20775 25 200 wCoreAChecked59_c5
    (FastTable.join _ 20800 25 175 wCoreAChecked59_c6
    (FastTable.join _ 20825 25 150 wCoreAChecked59_c7
    (FastTable.join _ 20850 25 125 wCoreAChecked59_c8
    (FastTable.join _ 20875 25 100 wCoreAChecked59_c9
    (FastTable.join _ 20900 25 75 wCoreAChecked59_c10
    (FastTable.join _ 20925 25 50 wCoreAChecked59_c11
    (FastTable.join _ 20950 25 25 wCoreAChecked59_c12
    (wCoreAChecked59_c13)))))))))))))


end
end ConvexUnfolding.SectionJ.Canonical
