module

public import ConvexUnfolding.Nets.Canonical.WFieldA0
public import ConvexUnfolding.Nets.Canonical.WFieldA0T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 0, eta-row block 3

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot0

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta48 : (List.range' 768 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta49 : (List.range' 784 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta50 : (List.range' 800 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta51 : (List.range' 816 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta52 : (List.range' 832 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta53 : (List.range' 848 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta54 : (List.range' 864 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta55 : (List.range' 880 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta56 : (List.range' 896 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta57 : (List.range' 912 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta58 : (List.range' 928 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta59 : (List.range' 944 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta60 : (List.range' 960 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta61 : (List.range' 976 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta62 : (List.range' 992 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta63 : (List.range' 1008 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem etaGroup3 (j : Nat) (hl : 768 ≤ j) (hh : j < 1024) :
    boundedRowTest fcA value 1750 0 (etaRec j).1 (etaLo (etaRec j) 0) = true := by
  by_cases h0 : j < 784
  · exact List.all_eq_true.mp eta48 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 800
  · exact List.all_eq_true.mp eta49 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 816
  · exact List.all_eq_true.mp eta50 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 832
  · exact List.all_eq_true.mp eta51 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 848
  · exact List.all_eq_true.mp eta52 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 864
  · exact List.all_eq_true.mp eta53 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 880
  · exact List.all_eq_true.mp eta54 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 896
  · exact List.all_eq_true.mp eta55 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 912
  · exact List.all_eq_true.mp eta56 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 928
  · exact List.all_eq_true.mp eta57 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 944
  · exact List.all_eq_true.mp eta58 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : j < 960
  · exact List.all_eq_true.mp eta59 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 976
  · exact List.all_eq_true.mp eta60 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : j < 992
  · exact List.all_eq_true.mp eta61 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : j < 1008
  · exact List.all_eq_true.mp eta62 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta63 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot0

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot0.etaGroup3
