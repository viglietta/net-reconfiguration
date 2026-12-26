module

public import ConvexUnfolding.Nets.Canonical.WFieldA9
public import ConvexUnfolding.Nets.Canonical.WFieldA9T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A slot 9, eta-row block 2

Generated. Every numerical comparison
is checked in Lean; the candidate table is bound to the inherited run.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot9

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta32 : (List.range' 512 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta33 : (List.range' 528 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta34 : (List.range' 544 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta35 : (List.range' 560 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta36 : (List.range' 576 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta37 : (List.range' 592 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta38 : (List.range' 608 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta39 : (List.range' 624 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta40 : (List.range' 640 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta41 : (List.range' 656 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta42 : (List.range' 672 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta43 : (List.range' 688 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta44 : (List.range' 704 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta45 : (List.range' 720 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta46 : (List.range' 736 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem eta47 : (List.range' 752 16).all (fun i =>
    boundedRowTest fcA value 1750 9 (etaRec i).1 (etaLo (etaRec i) 9)) = true :=
  Frac.etaBlock_of_F fcA valueF _ valueF_ok 1750 9 _ (by decide +kernel)

theorem etaGroup2 (j : Nat) (hl : 512 ≤ j) (hh : j < 768) :
    boundedRowTest fcA value 1750 9 (etaRec j).1 (etaLo (etaRec j) 9) = true := by
  by_cases h0 : j < 528
  · exact List.all_eq_true.mp eta32 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : j < 544
  · exact List.all_eq_true.mp eta33 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : j < 560
  · exact List.all_eq_true.mp eta34 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : j < 576
  · exact List.all_eq_true.mp eta35 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : j < 592
  · exact List.all_eq_true.mp eta36 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : j < 608
  · exact List.all_eq_true.mp eta37 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : j < 624
  · exact List.all_eq_true.mp eta38 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : j < 640
  · exact List.all_eq_true.mp eta39 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : j < 656
  · exact List.all_eq_true.mp eta40 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : j < 672
  · exact List.all_eq_true.mp eta41 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : j < 688
  · exact List.all_eq_true.mp eta42 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : j < 704
  · exact List.all_eq_true.mp eta43 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : j < 720
  · exact List.all_eq_true.mp eta44 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : j < 736
  · exact List.all_eq_true.mp eta45 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : j < 752
  · exact List.all_eq_true.mp eta46 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp eta47 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.WSlot9

#print axioms ConvexUnfolding.SectionJ.Canonical.WSlot9.etaGroup2
