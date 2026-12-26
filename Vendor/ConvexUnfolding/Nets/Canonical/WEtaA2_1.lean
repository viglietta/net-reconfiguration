module

public import ConvexUnfolding.Nets.Canonical.WFieldA2
public import ConvexUnfolding.Nets.Canonical.WFieldA2T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 2, eta-row block 1

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot2

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta16 : (List.range' 256 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta17 : (List.range' 272 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta18 : (List.range' 288 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta19 : (List.range' 304 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta20 : (List.range' 320 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta21 : (List.range' 336 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta22 : (List.range' 352 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta23 : (List.range' 368 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta24 : (List.range' 384 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta25 : (List.range' 400 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta26 : (List.range' 416 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta27 : (List.range' 432 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta28 : (List.range' 448 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta29 : (List.range' 464 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta30 : (List.range' 480 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta31 : (List.range' 496 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem etaGroup1 (j : Nat) (hl : 256 ≤ j) (hh : j < 512) :
    boundedRowTest fcA value 1750 2 (etaRec j).1 (etaLo (etaRec j) 2) = true := by
  by_cases h0 : j < 272
  · exact List.all_eq_true.mp eta16 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 288
  · exact List.all_eq_true.mp eta17 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 304
  · exact List.all_eq_true.mp eta18 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 320
  · exact List.all_eq_true.mp eta19 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 336
  · exact List.all_eq_true.mp eta20 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 352
  · exact List.all_eq_true.mp eta21 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 368
  · exact List.all_eq_true.mp eta22 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 384
  · exact List.all_eq_true.mp eta23 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 400
  · exact List.all_eq_true.mp eta24 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 416
  · exact List.all_eq_true.mp eta25 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 432
  · exact List.all_eq_true.mp eta26 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : j < 448
  · exact List.all_eq_true.mp eta27 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 464
  · exact List.all_eq_true.mp eta28 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : j < 480
  · exact List.all_eq_true.mp eta29 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : j < 496
  · exact List.all_eq_true.mp eta30 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta31 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot2

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot2.etaGroup1
