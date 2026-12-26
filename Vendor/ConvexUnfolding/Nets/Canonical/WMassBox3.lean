module

public import ConvexUnfolding.Nets.Canonical.WSourceMass
public import ConvexUnfolding.Nets.Canonical.WRowFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-mass box checks in blocks 15 through 19
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WMassBox

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem check120 : (List.range' 1920 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check121 : (List.range' 1936 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check122 : (List.range' 1952 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check123 : (List.range' 1968 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check124 : (List.range' 1984 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check125 : (List.range' 2000 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check126 : (List.range' 2016 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check127 : (List.range' 2032 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group15 (i : Nat) (hl : 1920 ≤ i) (hh : i < 2048) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 1936
  · exact List.all_eq_true.mp check120 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 1952
  · exact List.all_eq_true.mp check121 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 1968
  · exact List.all_eq_true.mp check122 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 1984
  · exact List.all_eq_true.mp check123 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 2000
  · exact List.all_eq_true.mp check124 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 2016
  · exact List.all_eq_true.mp check125 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 2032
  · exact List.all_eq_true.mp check126 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check127 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check128 : (List.range' 2048 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check129 : (List.range' 2064 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check130 : (List.range' 2080 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check131 : (List.range' 2096 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check132 : (List.range' 2112 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check133 : (List.range' 2128 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check134 : (List.range' 2144 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check135 : (List.range' 2160 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group16 (i : Nat) (hl : 2048 ≤ i) (hh : i < 2176) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 2064
  · exact List.all_eq_true.mp check128 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 2080
  · exact List.all_eq_true.mp check129 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 2096
  · exact List.all_eq_true.mp check130 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 2112
  · exact List.all_eq_true.mp check131 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 2128
  · exact List.all_eq_true.mp check132 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 2144
  · exact List.all_eq_true.mp check133 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 2160
  · exact List.all_eq_true.mp check134 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check135 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check136 : (List.range' 2176 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check137 : (List.range' 2192 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check138 : (List.range' 2208 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check139 : (List.range' 2224 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check140 : (List.range' 2240 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check141 : (List.range' 2256 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check142 : (List.range' 2272 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check143 : (List.range' 2288 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group17 (i : Nat) (hl : 2176 ≤ i) (hh : i < 2304) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 2192
  · exact List.all_eq_true.mp check136 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 2208
  · exact List.all_eq_true.mp check137 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 2224
  · exact List.all_eq_true.mp check138 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 2240
  · exact List.all_eq_true.mp check139 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 2256
  · exact List.all_eq_true.mp check140 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 2272
  · exact List.all_eq_true.mp check141 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 2288
  · exact List.all_eq_true.mp check142 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check143 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check144 : (List.range' 2304 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check145 : (List.range' 2320 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check146 : (List.range' 2336 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check147 : (List.range' 2352 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check148 : (List.range' 2368 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check149 : (List.range' 2384 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check150 : (List.range' 2400 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check151 : (List.range' 2416 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group18 (i : Nat) (hl : 2304 ≤ i) (hh : i < 2432) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 2320
  · exact List.all_eq_true.mp check144 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 2336
  · exact List.all_eq_true.mp check145 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 2352
  · exact List.all_eq_true.mp check146 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : i < 2368
  · exact List.all_eq_true.mp check147 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 2384
  · exact List.all_eq_true.mp check148 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : i < 2400
  · exact List.all_eq_true.mp check149 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : i < 2416
  · exact List.all_eq_true.mp check150 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check151 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem check152 : (List.range' 2432 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check153 : (List.range' 2448 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check154 : (List.range' 2464 16).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem check155 : (List.range' 2480 3).all
    (fun i => rowCertOK (massRowPoly (etaLo (etaRec i)))) = true := by rw [← Frac.etaRecF_eq]; decide +kernel

theorem group19 (i : Nat) (hl : 2432 ≤ i) (hh : i < 2483) :
    rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 2448
  · exact List.all_eq_true.mp check152 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i < 2464
  · exact List.all_eq_true.mp check153 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : i < 2480
  · exact List.all_eq_true.mp check154 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp check155 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WMassBox
