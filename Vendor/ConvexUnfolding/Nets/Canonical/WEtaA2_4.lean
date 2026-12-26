module

public import ConvexUnfolding.Nets.Canonical.WFieldA2
public import ConvexUnfolding.Nets.Canonical.WFieldA2T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 2, eta-row block 4

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot2

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta64 : (List.range' 1024 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta65 : (List.range' 1040 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta66 : (List.range' 1056 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta67 : (List.range' 1072 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta68 : (List.range' 1088 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta69 : (List.range' 1104 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta70 : (List.range' 1120 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta71 : (List.range' 1136 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta72 : (List.range' 1152 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta73 : (List.range' 1168 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta74 : (List.range' 1184 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta75 : (List.range' 1200 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta76 : (List.range' 1216 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta77 : (List.range' 1232 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta78 : (List.range' 1248 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta79 : (List.range' 1264 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem etaGroup4 (j : Nat) (hl : 1024 ≤ j) (hh : j < 1280) :
    boundedRowTest fcA value 1750 2 (etaRec j).1 (etaLo (etaRec j) 2) = true := by
  by_cases h0 : j < 1040
  · exact List.all_eq_true.mp eta64 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 1056
  · exact List.all_eq_true.mp eta65 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 1072
  · exact List.all_eq_true.mp eta66 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 1088
  · exact List.all_eq_true.mp eta67 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 1104
  · exact List.all_eq_true.mp eta68 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 1120
  · exact List.all_eq_true.mp eta69 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 1136
  · exact List.all_eq_true.mp eta70 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 1152
  · exact List.all_eq_true.mp eta71 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 1168
  · exact List.all_eq_true.mp eta72 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 1184
  · exact List.all_eq_true.mp eta73 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 1200
  · exact List.all_eq_true.mp eta74 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : j < 1216
  · exact List.all_eq_true.mp eta75 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 1232
  · exact List.all_eq_true.mp eta76 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : j < 1248
  · exact List.all_eq_true.mp eta77 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : j < 1264
  · exact List.all_eq_true.mp eta78 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta79 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot2

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot2.etaGroup4
