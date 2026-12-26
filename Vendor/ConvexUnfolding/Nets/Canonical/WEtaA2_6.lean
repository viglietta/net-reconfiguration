module

public import ConvexUnfolding.Nets.Canonical.WFieldA2
public import ConvexUnfolding.Nets.Canonical.WFieldA2T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 2, eta-row block 6

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot2

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta96 : (List.range' 1536 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta97 : (List.range' 1552 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta98 : (List.range' 1568 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta99 : (List.range' 1584 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta100 : (List.range' 1600 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta101 : (List.range' 1616 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta102 : (List.range' 1632 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta103 : (List.range' 1648 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta104 : (List.range' 1664 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta105 : (List.range' 1680 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta106 : (List.range' 1696 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta107 : (List.range' 1712 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta108 : (List.range' 1728 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta109 : (List.range' 1744 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta110 : (List.range' 1760 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem eta111 : (List.range' 1776 16).all (fun i =>
    boundedRowTest fcA value 1750 2 (etaRec i).1 (etaLo (etaRec i) 2)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 2 _ (by decide +kernel)

theorem etaGroup6 (j : Nat) (hl : 1536 ≤ j) (hh : j < 1792) :
    boundedRowTest fcA value 1750 2 (etaRec j).1 (etaLo (etaRec j) 2) = true := by
  by_cases h0 : j < 1552
  · exact List.all_eq_true.mp eta96 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 1568
  · exact List.all_eq_true.mp eta97 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 1584
  · exact List.all_eq_true.mp eta98 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 1600
  · exact List.all_eq_true.mp eta99 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 1616
  · exact List.all_eq_true.mp eta100 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 1632
  · exact List.all_eq_true.mp eta101 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 1648
  · exact List.all_eq_true.mp eta102 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 1664
  · exact List.all_eq_true.mp eta103 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 1680
  · exact List.all_eq_true.mp eta104 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 1696
  · exact List.all_eq_true.mp eta105 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 1712
  · exact List.all_eq_true.mp eta106 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : j < 1728
  · exact List.all_eq_true.mp eta107 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 1744
  · exact List.all_eq_true.mp eta108 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : j < 1760
  · exact List.all_eq_true.mp eta109 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : j < 1776
  · exact List.all_eq_true.mp eta110 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta111 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot2

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot2.etaGroup6
