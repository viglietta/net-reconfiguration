module

public import ConvexUnfolding.Nets.Canonical.WFieldA0
public import ConvexUnfolding.Nets.Canonical.WFieldA0T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 0, eta-row block 5

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot0

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta80 : (List.range' 1280 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta81 : (List.range' 1296 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta82 : (List.range' 1312 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta83 : (List.range' 1328 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta84 : (List.range' 1344 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta85 : (List.range' 1360 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta86 : (List.range' 1376 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta87 : (List.range' 1392 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta88 : (List.range' 1408 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta89 : (List.range' 1424 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta90 : (List.range' 1440 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta91 : (List.range' 1456 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta92 : (List.range' 1472 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta93 : (List.range' 1488 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta94 : (List.range' 1504 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta95 : (List.range' 1520 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem etaGroup5 (j : Nat) (hl : 1280 ≤ j) (hh : j < 1536) :
    boundedRowTest fcA value 1750 0 (etaRec j).1 (etaLo (etaRec j) 0) = true := by
  by_cases h0 : j < 1296
  · exact List.all_eq_true.mp eta80 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 1312
  · exact List.all_eq_true.mp eta81 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 1328
  · exact List.all_eq_true.mp eta82 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 1344
  · exact List.all_eq_true.mp eta83 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 1360
  · exact List.all_eq_true.mp eta84 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 1376
  · exact List.all_eq_true.mp eta85 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 1392
  · exact List.all_eq_true.mp eta86 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 1408
  · exact List.all_eq_true.mp eta87 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 1424
  · exact List.all_eq_true.mp eta88 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 1440
  · exact List.all_eq_true.mp eta89 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 1456
  · exact List.all_eq_true.mp eta90 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : j < 1472
  · exact List.all_eq_true.mp eta91 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 1488
  · exact List.all_eq_true.mp eta92 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : j < 1504
  · exact List.all_eq_true.mp eta93 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : j < 1520
  · exact List.all_eq_true.mp eta94 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta95 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot0

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot0.etaGroup5
