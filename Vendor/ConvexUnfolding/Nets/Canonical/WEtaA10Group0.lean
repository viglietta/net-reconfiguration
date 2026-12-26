module

public import ConvexUnfolding.Nets.Canonical.WFieldA10
public import ConvexUnfolding.Nets.Canonical.WFieldA10T
public import ConvexUnfolding.Nets.Canonical.WRowFast
public import ConvexUnfolding.Nets.Canonical.WSourceMass

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Assembly A, slot 10, eta checks 0 through 4
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WSlot10

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta0 : (List.range' 0 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta1 : (List.range' 16 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta2 : (List.range' 32 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta3 : (List.range' 48 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta4 : (List.range' 64 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta5 : (List.range' 80 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta6 : (List.range' 96 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta7 : (List.range' 112 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta8 : (List.range' 128 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta9 : (List.range' 144 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta10 : (List.range' 160 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta11 : (List.range' 176 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta12 : (List.range' 192 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta13 : (List.range' 208 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta14 : (List.range' 224 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta15 : (List.range' 240 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup0 (j : Nat) (hl : 0 ≤ j) (hh : j < 256) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

theorem eta16 : (List.range' 256 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta17 : (List.range' 272 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta18 : (List.range' 288 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta19 : (List.range' 304 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta20 : (List.range' 320 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta21 : (List.range' 336 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta22 : (List.range' 352 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta23 : (List.range' 368 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta24 : (List.range' 384 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta25 : (List.range' 400 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta26 : (List.range' 416 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta27 : (List.range' 432 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta28 : (List.range' 448 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta29 : (List.range' 464 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta30 : (List.range' 480 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta31 : (List.range' 496 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup1 (j : Nat) (hl : 256 ≤ j) (hh : j < 512) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

theorem eta32 : (List.range' 512 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta33 : (List.range' 528 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta34 : (List.range' 544 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta35 : (List.range' 560 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta36 : (List.range' 576 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta37 : (List.range' 592 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta38 : (List.range' 608 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta39 : (List.range' 624 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta40 : (List.range' 640 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta41 : (List.range' 656 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta42 : (List.range' 672 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta43 : (List.range' 688 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta44 : (List.range' 704 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta45 : (List.range' 720 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta46 : (List.range' 736 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta47 : (List.range' 752 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup2 (j : Nat) (hl : 512 ≤ j) (hh : j < 768) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

theorem eta48 : (List.range' 768 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta49 : (List.range' 784 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta50 : (List.range' 800 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta51 : (List.range' 816 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta52 : (List.range' 832 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta53 : (List.range' 848 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta54 : (List.range' 864 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta55 : (List.range' 880 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta56 : (List.range' 896 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta57 : (List.range' 912 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta58 : (List.range' 928 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta59 : (List.range' 944 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta60 : (List.range' 960 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta61 : (List.range' 976 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta62 : (List.range' 992 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta63 : (List.range' 1008 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup3 (j : Nat) (hl : 768 ≤ j) (hh : j < 1024) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

theorem eta64 : (List.range' 1024 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta65 : (List.range' 1040 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta66 : (List.range' 1056 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta67 : (List.range' 1072 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta68 : (List.range' 1088 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta69 : (List.range' 1104 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta70 : (List.range' 1120 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta71 : (List.range' 1136 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta72 : (List.range' 1152 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta73 : (List.range' 1168 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta74 : (List.range' 1184 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta75 : (List.range' 1200 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta76 : (List.range' 1216 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta77 : (List.range' 1232 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta78 : (List.range' 1248 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem eta79 : (List.range' 1264 16).all (fun i =>
    boundedRowTest fcA value 1750 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true :=
  Frac.etaBlock10_of_F fcA valueF _ valueF_ok 1750 _ (by decide +kernel)

theorem etaGroup4 (j : Nat) (hl : 1024 ≤ j) (hh : j < 1280) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

end ConvexUnfolding.SectionJ.Canonical.WSlot10
