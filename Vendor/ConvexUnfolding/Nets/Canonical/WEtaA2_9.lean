module

public import ConvexUnfolding.Nets.Canonical.WFieldA2
public import ConvexUnfolding.Nets.Canonical.WFieldA2T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 2, eta-row block 9

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot2

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta144 : (List.range' 2304 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta145 : (List.range' 2320 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta146 : (List.range' 2336 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta147 : (List.range' 2352 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta148 : (List.range' 2368 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta149 : (List.range' 2384 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta150 : (List.range' 2400 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta151 : (List.range' 2416 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta152 : (List.range' 2432 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta153 : (List.range' 2448 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta154 : (List.range' 2464 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta155 : (List.range' 2480 3).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem etaGroup9 (j : Nat) (hl : 2304 ≤ j) (hh : j < 2483) :
    boundedRowTest fcA value 1750 2 (etaRec j).1 (etaLo (etaRec j) 2) = true := by
  by_cases h0 : j < 2320
  · exact List.all_eq_true.mp eta144 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 2336
  · exact List.all_eq_true.mp eta145 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 2352
  · exact List.all_eq_true.mp eta146 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 2368
  · exact List.all_eq_true.mp eta147 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 2384
  · exact List.all_eq_true.mp eta148 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 2400
  · exact List.all_eq_true.mp eta149 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 2416
  · exact List.all_eq_true.mp eta150 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 2432
  · exact List.all_eq_true.mp eta151 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 2448
  · exact List.all_eq_true.mp eta152 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 2464
  · exact List.all_eq_true.mp eta153 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 2480
  · exact List.all_eq_true.mp eta154 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta155 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot2

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot2.etaGroup9
