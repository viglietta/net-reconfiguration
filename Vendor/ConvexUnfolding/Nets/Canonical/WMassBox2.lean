module

public import ConvexUnfolding.Nets.Canonical.WSourceMass
public import ConvexUnfolding.Nets.Canonical.WRowFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-mass box checks in blocks 10 through 14
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WMassBox

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem check80 : (List.range' 1280 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check81 : (List.range' 1296 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check82 : (List.range' 1312 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check83 : (List.range' 1328 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check84 : (List.range' 1344 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check85 : (List.range' 1360 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check86 : (List.range' 1376 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check87 : (List.range' 1392 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group10 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1408) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 1296
  · exact List.all_eq_true.mp check80 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 1312
  · exact List.all_eq_true.mp check81 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 1328
  · exact List.all_eq_true.mp check82 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 1344
  · exact List.all_eq_true.mp check83 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 1360
  · exact List.all_eq_true.mp check84 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 1376
  · exact List.all_eq_true.mp check85 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 1392
  · exact List.all_eq_true.mp check86 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check87 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check88 : (List.range' 1408 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check89 : (List.range' 1424 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check90 : (List.range' 1440 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check91 : (List.range' 1456 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check92 : (List.range' 1472 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check93 : (List.range' 1488 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check94 : (List.range' 1504 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check95 : (List.range' 1520 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group11 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1536) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 1424
  · exact List.all_eq_true.mp check88 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 1440
  · exact List.all_eq_true.mp check89 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 1456
  · exact List.all_eq_true.mp check90 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 1472
  · exact List.all_eq_true.mp check91 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 1488
  · exact List.all_eq_true.mp check92 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 1504
  · exact List.all_eq_true.mp check93 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 1520
  · exact List.all_eq_true.mp check94 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check95 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check96 : (List.range' 1536 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check97 : (List.range' 1552 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check98 : (List.range' 1568 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check99 : (List.range' 1584 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check100 : (List.range' 1600 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check101 : (List.range' 1616 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check102 : (List.range' 1632 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check103 : (List.range' 1648 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group12 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1664) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 1552
  · exact List.all_eq_true.mp check96 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 1568
  · exact List.all_eq_true.mp check97 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 1584
  · exact List.all_eq_true.mp check98 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 1600
  · exact List.all_eq_true.mp check99 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 1616
  · exact List.all_eq_true.mp check100 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 1632
  · exact List.all_eq_true.mp check101 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 1648
  · exact List.all_eq_true.mp check102 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check103 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check104 : (List.range' 1664 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check105 : (List.range' 1680 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check106 : (List.range' 1696 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check107 : (List.range' 1712 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check108 : (List.range' 1728 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check109 : (List.range' 1744 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check110 : (List.range' 1760 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check111 : (List.range' 1776 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group13 (i : Nat) (hl : 1664 ≤ i) (hh : i < 1792) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 1680
  · exact List.all_eq_true.mp check104 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 1696
  · exact List.all_eq_true.mp check105 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 1712
  · exact List.all_eq_true.mp check106 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 1728
  · exact List.all_eq_true.mp check107 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 1744
  · exact List.all_eq_true.mp check108 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 1760
  · exact List.all_eq_true.mp check109 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 1776
  · exact List.all_eq_true.mp check110 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check111 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check112 : (List.range' 1792 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check113 : (List.range' 1808 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check114 : (List.range' 1824 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check115 : (List.range' 1840 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check116 : (List.range' 1856 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check117 : (List.range' 1872 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check118 : (List.range' 1888 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check119 : (List.range' 1904 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group14 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1920) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 1808
  · exact List.all_eq_true.mp check112 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 1824
  · exact List.all_eq_true.mp check113 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 1840
  · exact List.all_eq_true.mp check114 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 1856
  · exact List.all_eq_true.mp check115 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 1872
  · exact List.all_eq_true.mp check116 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 1888
  · exact List.all_eq_true.mp check117 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 1904
  · exact List.all_eq_true.mp check118 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check119 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WMassBox
