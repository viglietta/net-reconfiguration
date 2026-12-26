module

public import ConvexUnfolding.Nets.Canonical.WFieldA0
public import ConvexUnfolding.Nets.Canonical.WFieldA0T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 0, eta-row block 7

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot0

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta112 : (List.range' 1792 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta113 : (List.range' 1808 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta114 : (List.range' 1824 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta115 : (List.range' 1840 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta116 : (List.range' 1856 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta117 : (List.range' 1872 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta118 : (List.range' 1888 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta119 : (List.range' 1904 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta120 : (List.range' 1920 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta121 : (List.range' 1936 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta122 : (List.range' 1952 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta123 : (List.range' 1968 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta124 : (List.range' 1984 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta125 : (List.range' 2000 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta126 : (List.range' 2016 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem eta127 : (List.range' 2032 16).all (fun i =>
    boundedRowTest fcA value 1750 0 (etaRec i).1 (etaLo (etaRec i) 0)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 0 _ (by decide +kernel)

theorem etaGroup7 (j : Nat) (hl : 1792 ≤ j) (hh : j < 2048) :
    boundedRowTest fcA value 1750 0 (etaRec j).1 (etaLo (etaRec j) 0) = true := by
  by_cases h0 : j < 1808
  · exact List.all_eq_true.mp eta112 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 1824
  · exact List.all_eq_true.mp eta113 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 1840
  · exact List.all_eq_true.mp eta114 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 1856
  · exact List.all_eq_true.mp eta115 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 1872
  · exact List.all_eq_true.mp eta116 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 1888
  · exact List.all_eq_true.mp eta117 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 1904
  · exact List.all_eq_true.mp eta118 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 1920
  · exact List.all_eq_true.mp eta119 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 1936
  · exact List.all_eq_true.mp eta120 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 1952
  · exact List.all_eq_true.mp eta121 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 1968
  · exact List.all_eq_true.mp eta122 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : j < 1984
  · exact List.all_eq_true.mp eta123 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 2000
  · exact List.all_eq_true.mp eta124 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : j < 2016
  · exact List.all_eq_true.mp eta125 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : j < 2032
  · exact List.all_eq_true.mp eta126 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta127 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot0

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot0.etaGroup7
