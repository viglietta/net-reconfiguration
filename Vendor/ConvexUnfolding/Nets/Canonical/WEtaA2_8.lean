module

public import ConvexUnfolding.Nets.Canonical.WFieldA2
public import ConvexUnfolding.Nets.Canonical.WFieldA2T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 2, eta-row block 8

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot2

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta128 : (List.range' 2048 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta129 : (List.range' 2064 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta130 : (List.range' 2080 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta131 : (List.range' 2096 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta132 : (List.range' 2112 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta133 : (List.range' 2128 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta134 : (List.range' 2144 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta135 : (List.range' 2160 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta136 : (List.range' 2176 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta137 : (List.range' 2192 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta138 : (List.range' 2208 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta139 : (List.range' 2224 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta140 : (List.range' 2240 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta141 : (List.range' 2256 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta142 : (List.range' 2272 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta143 : (List.range' 2288 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem etaGroup8 (j : Nat) (hl : 2048 ≤ j) (hh : j < 2304) :
    boundedRowTest fcA value 1750 2 (etaRec j).1 (etaLo (etaRec j) 2) = true := by
  by_cases h0 : j < 2064
  · exact List.all_eq_true.mp eta128 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 2080
  · exact List.all_eq_true.mp eta129 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 2096
  · exact List.all_eq_true.mp eta130 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 2112
  · exact List.all_eq_true.mp eta131 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 2128
  · exact List.all_eq_true.mp eta132 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 2144
  · exact List.all_eq_true.mp eta133 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 2160
  · exact List.all_eq_true.mp eta134 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 2176
  · exact List.all_eq_true.mp eta135 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 2192
  · exact List.all_eq_true.mp eta136 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 2208
  · exact List.all_eq_true.mp eta137 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 2224
  · exact List.all_eq_true.mp eta138 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : j < 2240
  · exact List.all_eq_true.mp eta139 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 2256
  · exact List.all_eq_true.mp eta140 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : j < 2272
  · exact List.all_eq_true.mp eta141 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : j < 2288
  · exact List.all_eq_true.mp eta142 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta143 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot2

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot2.etaGroup8
