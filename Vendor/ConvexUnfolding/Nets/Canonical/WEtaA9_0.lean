module

public import ConvexUnfolding.Nets.Canonical.WFieldA9
public import ConvexUnfolding.Nets.Canonical.WFieldA9T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 9, eta-row block 0

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot9

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta0 : (List.range' 0 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta1 : (List.range' 16 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta2 : (List.range' 32 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta3 : (List.range' 48 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta4 : (List.range' 64 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta5 : (List.range' 80 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta6 : (List.range' 96 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta7 : (List.range' 112 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta8 : (List.range' 128 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta9 : (List.range' 144 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta10 : (List.range' 160 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta11 : (List.range' 176 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta12 : (List.range' 192 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta13 : (List.range' 208 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta14 : (List.range' 224 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta15 : (List.range' 240 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem etaGroup0 (j : Nat) (hl : 0 ≤ j) (hh : j < 256) :
    boundedRowTest fcA value 1750 9 (etaRec j).1 (etaLo (etaRec j) 9) = true := by
  by_cases h0 : j < 16
  · exact List.all_eq_true.mp eta0 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 32
  · exact List.all_eq_true.mp eta1 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 48
  · exact List.all_eq_true.mp eta2 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 64
  · exact List.all_eq_true.mp eta3 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 80
  · exact List.all_eq_true.mp eta4 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 96
  · exact List.all_eq_true.mp eta5 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 112
  · exact List.all_eq_true.mp eta6 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 128
  · exact List.all_eq_true.mp eta7 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 144
  · exact List.all_eq_true.mp eta8 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 160
  · exact List.all_eq_true.mp eta9 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 176
  · exact List.all_eq_true.mp eta10 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : j < 192
  · exact List.all_eq_true.mp eta11 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 208
  · exact List.all_eq_true.mp eta12 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : j < 224
  · exact List.all_eq_true.mp eta13 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : j < 240
  · exact List.all_eq_true.mp eta14 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta15 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot9

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot9.etaGroup0
