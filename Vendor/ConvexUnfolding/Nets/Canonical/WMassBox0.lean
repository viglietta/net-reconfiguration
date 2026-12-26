module

public import ConvexUnfolding.Nets.Canonical.WSourceMass
public import ConvexUnfolding.Nets.Canonical.WRowFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-mass box checks in blocks 0 through 4
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WMassBox

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem check0 : (List.range' 0 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check1 : (List.range' 16 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check2 : (List.range' 32 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check3 : (List.range' 48 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check4 : (List.range' 64 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check5 : (List.range' 80 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check6 : (List.range' 96 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check7 : (List.range' 112 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group0 (i : Nat) (hl : 0 ≤ i) (hh : i < 128) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 16
  · exact List.all_eq_true.mp check0 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 32
  · exact List.all_eq_true.mp check1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 48
  · exact List.all_eq_true.mp check2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 64
  · exact List.all_eq_true.mp check3 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 80
  · exact List.all_eq_true.mp check4 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 96
  · exact List.all_eq_true.mp check5 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 112
  · exact List.all_eq_true.mp check6 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check7 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check8 : (List.range' 128 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check9 : (List.range' 144 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check10 : (List.range' 160 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check11 : (List.range' 176 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check12 : (List.range' 192 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check13 : (List.range' 208 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check14 : (List.range' 224 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check15 : (List.range' 240 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group1 (i : Nat) (hl : 128 ≤ i) (hh : i < 256) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 144
  · exact List.all_eq_true.mp check8 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 160
  · exact List.all_eq_true.mp check9 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 176
  · exact List.all_eq_true.mp check10 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 192
  · exact List.all_eq_true.mp check11 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 208
  · exact List.all_eq_true.mp check12 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 224
  · exact List.all_eq_true.mp check13 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 240
  · exact List.all_eq_true.mp check14 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check15 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check16 : (List.range' 256 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check17 : (List.range' 272 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check18 : (List.range' 288 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check19 : (List.range' 304 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check20 : (List.range' 320 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check21 : (List.range' 336 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check22 : (List.range' 352 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check23 : (List.range' 368 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group2 (i : Nat) (hl : 256 ≤ i) (hh : i < 384) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 272
  · exact List.all_eq_true.mp check16 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 288
  · exact List.all_eq_true.mp check17 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 304
  · exact List.all_eq_true.mp check18 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 320
  · exact List.all_eq_true.mp check19 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 336
  · exact List.all_eq_true.mp check20 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 352
  · exact List.all_eq_true.mp check21 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 368
  · exact List.all_eq_true.mp check22 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check23 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check24 : (List.range' 384 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check25 : (List.range' 400 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check26 : (List.range' 416 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check27 : (List.range' 432 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check28 : (List.range' 448 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check29 : (List.range' 464 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check30 : (List.range' 480 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check31 : (List.range' 496 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group3 (i : Nat) (hl : 384 ≤ i) (hh : i < 512) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 400
  · exact List.all_eq_true.mp check24 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 416
  · exact List.all_eq_true.mp check25 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 432
  · exact List.all_eq_true.mp check26 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 448
  · exact List.all_eq_true.mp check27 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 464
  · exact List.all_eq_true.mp check28 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 480
  · exact List.all_eq_true.mp check29 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 496
  · exact List.all_eq_true.mp check30 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check31 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check32 : (List.range' 512 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check33 : (List.range' 528 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check34 : (List.range' 544 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check35 : (List.range' 560 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check36 : (List.range' 576 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check37 : (List.range' 592 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check38 : (List.range' 608 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check39 : (List.range' 624 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group4 (i : Nat) (hl : 512 ≤ i) (hh : i < 640) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 528
  · exact List.all_eq_true.mp check32 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 544
  · exact List.all_eq_true.mp check33 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 560
  · exact List.all_eq_true.mp check34 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 576
  · exact List.all_eq_true.mp check35 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 592
  · exact List.all_eq_true.mp check36 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 608
  · exact List.all_eq_true.mp check37 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 624
  · exact List.all_eq_true.mp check38 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check39 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WMassBox
