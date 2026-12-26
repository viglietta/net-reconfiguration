module

public import ConvexUnfolding.Nets.Canonical.WFieldA10
public import ConvexUnfolding.Nets.Canonical.WFieldA10T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.WSourceMass

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Assembly A, slot 10, eta checks 5 through 9
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot10

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta80 : (List.range' 1280 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta81 : (List.range' 1296 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta82 : (List.range' 1312 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta83 : (List.range' 1328 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta84 : (List.range' 1344 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta85 : (List.range' 1360 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta86 : (List.range' 1376 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta87 : (List.range' 1392 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta88 : (List.range' 1408 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta89 : (List.range' 1424 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta90 : (List.range' 1440 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta91 : (List.range' 1456 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta92 : (List.range' 1472 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta93 : (List.range' 1488 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta94 : (List.range' 1504 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta95 : (List.range' 1520 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup5 (j : Nat) (hl : 1280 ≤ j) (hh : j < 1536) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

theorem eta96 : (List.range' 1536 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta97 : (List.range' 1552 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta98 : (List.range' 1568 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta99 : (List.range' 1584 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta100 : (List.range' 1600 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta101 : (List.range' 1616 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta102 : (List.range' 1632 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta103 : (List.range' 1648 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta104 : (List.range' 1664 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta105 : (List.range' 1680 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta106 : (List.range' 1696 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta107 : (List.range' 1712 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta108 : (List.range' 1728 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta109 : (List.range' 1744 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta110 : (List.range' 1760 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta111 : (List.range' 1776 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup6 (j : Nat) (hl : 1536 ≤ j) (hh : j < 1792) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

theorem eta112 : (List.range' 1792 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta113 : (List.range' 1808 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta114 : (List.range' 1824 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta115 : (List.range' 1840 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta116 : (List.range' 1856 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta117 : (List.range' 1872 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta118 : (List.range' 1888 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta119 : (List.range' 1904 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta120 : (List.range' 1920 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta121 : (List.range' 1936 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta122 : (List.range' 1952 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta123 : (List.range' 1968 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta124 : (List.range' 1984 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta125 : (List.range' 2000 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta126 : (List.range' 2016 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta127 : (List.range' 2032 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup7 (j : Nat) (hl : 1792 ≤ j) (hh : j < 2048) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

theorem eta128 : (List.range' 2048 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta129 : (List.range' 2064 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta130 : (List.range' 2080 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta131 : (List.range' 2096 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta132 : (List.range' 2112 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta133 : (List.range' 2128 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta134 : (List.range' 2144 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta135 : (List.range' 2160 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta136 : (List.range' 2176 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta137 : (List.range' 2192 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta138 : (List.range' 2208 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta139 : (List.range' 2224 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta140 : (List.range' 2240 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta141 : (List.range' 2256 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta142 : (List.range' 2272 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta143 : (List.range' 2288 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup8 (j : Nat) (hl : 2048 ≤ j) (hh : j < 2304) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

theorem eta144 : (List.range' 2304 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta145 : (List.range' 2320 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta146 : (List.range' 2336 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta147 : (List.range' 2352 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta148 : (List.range' 2368 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta149 : (List.range' 2384 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta150 : (List.range' 2400 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta151 : (List.range' 2416 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta152 : (List.range' 2432 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta153 : (List.range' 2448 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta154 : (List.range' 2464 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta155 : (List.range' 2480 3).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup9 (j : Nat) (hl : 2304 ≤ j) (hh : j < 2483) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

end ConvexUnfolding.SectionJ.Canonical.WSlot10
