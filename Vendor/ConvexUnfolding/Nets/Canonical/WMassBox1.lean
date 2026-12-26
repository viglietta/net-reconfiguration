module

public import ConvexUnfolding.Nets.Canonical.WSourceMass
public import ConvexUnfolding.Nets.Canonical.WRowFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-mass box checks in blocks 5 through 9
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WMassBox

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem check40 : (List.range' 640 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check41 : (List.range' 656 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check42 : (List.range' 672 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check43 : (List.range' 688 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check44 : (List.range' 704 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check45 : (List.range' 720 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check46 : (List.range' 736 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check47 : (List.range' 752 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group5 (i : Nat) (hl : 640 ≤ i) (hh : i < 768) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 656
  · exact List.all_eq_true.mp check40 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 672
  · exact List.all_eq_true.mp check41 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 688
  · exact List.all_eq_true.mp check42 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 704
  · exact List.all_eq_true.mp check43 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 720
  · exact List.all_eq_true.mp check44 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 736
  · exact List.all_eq_true.mp check45 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 752
  · exact List.all_eq_true.mp check46 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check47 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check48 : (List.range' 768 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check49 : (List.range' 784 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check50 : (List.range' 800 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check51 : (List.range' 816 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check52 : (List.range' 832 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check53 : (List.range' 848 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check54 : (List.range' 864 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check55 : (List.range' 880 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group6 (i : Nat) (hl : 768 ≤ i) (hh : i < 896) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 784
  · exact List.all_eq_true.mp check48 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 800
  · exact List.all_eq_true.mp check49 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 816
  · exact List.all_eq_true.mp check50 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 832
  · exact List.all_eq_true.mp check51 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 848
  · exact List.all_eq_true.mp check52 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 864
  · exact List.all_eq_true.mp check53 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 880
  · exact List.all_eq_true.mp check54 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check55 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check56 : (List.range' 896 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check57 : (List.range' 912 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check58 : (List.range' 928 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check59 : (List.range' 944 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check60 : (List.range' 960 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check61 : (List.range' 976 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check62 : (List.range' 992 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check63 : (List.range' 1008 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group7 (i : Nat) (hl : 896 ≤ i) (hh : i < 1024) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 912
  · exact List.all_eq_true.mp check56 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 928
  · exact List.all_eq_true.mp check57 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 944
  · exact List.all_eq_true.mp check58 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 960
  · exact List.all_eq_true.mp check59 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 976
  · exact List.all_eq_true.mp check60 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 992
  · exact List.all_eq_true.mp check61 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 1008
  · exact List.all_eq_true.mp check62 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check63 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check64 : (List.range' 1024 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check65 : (List.range' 1040 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check66 : (List.range' 1056 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check67 : (List.range' 1072 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check68 : (List.range' 1088 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check69 : (List.range' 1104 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check70 : (List.range' 1120 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check71 : (List.range' 1136 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group8 (i : Nat) (hl : 1024 ≤ i) (hh : i < 1152) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 1040
  · exact List.all_eq_true.mp check64 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 1056
  · exact List.all_eq_true.mp check65 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 1072
  · exact List.all_eq_true.mp check66 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 1088
  · exact List.all_eq_true.mp check67 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 1104
  · exact List.all_eq_true.mp check68 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 1120
  · exact List.all_eq_true.mp check69 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 1136
  · exact List.all_eq_true.mp check70 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check71 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check72 : (List.range' 1152 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check73 : (List.range' 1168 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check74 : (List.range' 1184 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check75 : (List.range' 1200 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check76 : (List.range' 1216 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check77 : (List.range' 1232 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check78 : (List.range' 1248 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check79 : (List.range' 1264 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group9 (i : Nat) (hl : 1152 ≤ i) (hh : i < 1280) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 1168
  · exact List.all_eq_true.mp check72 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 1184
  · exact List.all_eq_true.mp check73 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 1200
  · exact List.all_eq_true.mp check74 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 1216
  · exact List.all_eq_true.mp check75 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 1232
  · exact List.all_eq_true.mp check76 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 1248
  · exact List.all_eq_true.mp check77 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 1264
  · exact List.all_eq_true.mp check78 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check79 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WMassBox
