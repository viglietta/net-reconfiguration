module
public import ConvexUnfolding.Nets.TheoremT.MixedAxisSample
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows00
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows01
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows02
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows03
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows04
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows05
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows06
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows07
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows08
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows09
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows10
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows11
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows12
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows13
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows14
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows15
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows16
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows17
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows18
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows19
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows20
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows21
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows22
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows23
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows24
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows25
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows26
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows27
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows28
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows29
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows30
public import ConvexUnfolding.Nets.TheoremT.MixedAxisRows31

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Coverage of all 7,977 fixed triangle placements for each of the five
source face shapes. The 113 shared-root cases are retained explicitly.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
private theorem at_row {a n i : Nat} (lo : a≤i) (hi : i<a+n)
    (h : (List.range' a n).all rowCheck=true) : rowCheck i=true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨lo,hi⟩)

private theorem segment_24_152 (i : Nat) (hl : 24≤i) (hu : i<152) : rowCheck i=true := by
  by_cases hc : i<88
  · exact at_row (by omega) (by omega) rows_24_64
  · exact at_row (by omega) (by omega) rows_88_64

private theorem segment_0_152 (i : Nat) (hl : 0≤i) (hu : i<152) : rowCheck i=true := by
  by_cases hc : i<24
  · exact at_row (by omega) (by omega) rows_0_24
  · exact segment_24_152 i (by omega) (by omega)

private theorem segment_152_280 (i : Nat) (hl : 152≤i) (hu : i<280) : rowCheck i=true := by
  by_cases hc : i<216
  · exact at_row (by omega) (by omega) rows_152_64
  · exact at_row (by omega) (by omega) rows_216_64

private theorem segment_280_408 (i : Nat) (hl : 280≤i) (hu : i<408) : rowCheck i=true := by
  by_cases hc : i<344
  · exact at_row (by omega) (by omega) rows_280_64
  · exact at_row (by omega) (by omega) rows_344_64

private theorem segment_152_408 (i : Nat) (hl : 152≤i) (hu : i<408) : rowCheck i=true := by
  by_cases hc : i<280
  · exact segment_152_280 i (by omega) (by omega)
  · exact segment_280_408 i (by omega) (by omega)

private theorem segment_0_408 (i : Nat) (hl : 0≤i) (hu : i<408) : rowCheck i=true := by
  by_cases hc : i<152
  · exact segment_0_152 i (by omega) (by omega)
  · exact segment_152_408 i (by omega) (by omega)

private theorem segment_408_536 (i : Nat) (hl : 408≤i) (hu : i<536) : rowCheck i=true := by
  by_cases hc : i<472
  · exact at_row (by omega) (by omega) rows_408_64
  · exact at_row (by omega) (by omega) rows_472_64

private theorem segment_536_585 (i : Nat) (hl : 536≤i) (hu : i<585) : rowCheck i=true := by
  by_cases hc : i<561
  · exact at_row (by omega) (by omega) rows_536_25
  · exact at_row (by omega) (by omega) rows_561_24

private theorem segment_408_585 (i : Nat) (hl : 408≤i) (hu : i<585) : rowCheck i=true := by
  by_cases hc : i<536
  · exact segment_408_536 i (by omega) (by omega)
  · exact segment_536_585 i (by omega) (by omega)

private theorem segment_585_713 (i : Nat) (hl : 585≤i) (hu : i<713) : rowCheck i=true := by
  by_cases hc : i<649
  · exact at_row (by omega) (by omega) rows_585_64
  · exact at_row (by omega) (by omega) rows_649_64

private theorem segment_713_841 (i : Nat) (hl : 713≤i) (hu : i<841) : rowCheck i=true := by
  by_cases hc : i<777
  · exact at_row (by omega) (by omega) rows_713_64
  · exact at_row (by omega) (by omega) rows_777_64

private theorem segment_585_841 (i : Nat) (hl : 585≤i) (hu : i<841) : rowCheck i=true := by
  by_cases hc : i<713
  · exact segment_585_713 i (by omega) (by omega)
  · exact segment_713_841 i (by omega) (by omega)

private theorem segment_408_841 (i : Nat) (hl : 408≤i) (hu : i<841) : rowCheck i=true := by
  by_cases hc : i<585
  · exact segment_408_585 i (by omega) (by omega)
  · exact segment_585_841 i (by omega) (by omega)

private theorem segment_0_841 (i : Nat) (hl : 0≤i) (hu : i<841) : rowCheck i=true := by
  by_cases hc : i<408
  · exact segment_0_408 i (by omega) (by omega)
  · exact segment_408_841 i (by omega) (by omega)

private theorem segment_841_969 (i : Nat) (hl : 841≤i) (hu : i<969) : rowCheck i=true := by
  by_cases hc : i<905
  · exact at_row (by omega) (by omega) rows_841_64
  · exact at_row (by omega) (by omega) rows_905_64

private theorem segment_969_1097 (i : Nat) (hl : 969≤i) (hu : i<1097) : rowCheck i=true := by
  by_cases hc : i<1033
  · exact at_row (by omega) (by omega) rows_969_64
  · exact at_row (by omega) (by omega) rows_1033_64

private theorem segment_841_1097 (i : Nat) (hl : 841≤i) (hu : i<1097) : rowCheck i=true := by
  by_cases hc : i<969
  · exact segment_841_969 i (by omega) (by omega)
  · exact segment_969_1097 i (by omega) (by omega)

private theorem segment_1097_1225 (i : Nat) (hl : 1097≤i) (hu : i<1225) : rowCheck i=true := by
  by_cases hc : i<1161
  · exact at_row (by omega) (by omega) rows_1097_64
  · exact at_row (by omega) (by omega) rows_1161_64

private theorem segment_1225_1353 (i : Nat) (hl : 1225≤i) (hu : i<1353) : rowCheck i=true := by
  by_cases hc : i<1289
  · exact at_row (by omega) (by omega) rows_1225_64
  · exact at_row (by omega) (by omega) rows_1289_64

private theorem segment_1097_1353 (i : Nat) (hl : 1097≤i) (hu : i<1353) : rowCheck i=true := by
  by_cases hc : i<1225
  · exact segment_1097_1225 i (by omega) (by omega)
  · exact segment_1225_1353 i (by omega) (by omega)

private theorem segment_841_1353 (i : Nat) (hl : 841≤i) (hu : i<1353) : rowCheck i=true := by
  by_cases hc : i<1097
  · exact segment_841_1097 i (by omega) (by omega)
  · exact segment_1097_1353 i (by omega) (by omega)

private theorem segment_1353_1481 (i : Nat) (hl : 1353≤i) (hu : i<1481) : rowCheck i=true := by
  by_cases hc : i<1417
  · exact at_row (by omega) (by omega) rows_1353_64
  · exact at_row (by omega) (by omega) rows_1417_64

private theorem segment_1481_1609 (i : Nat) (hl : 1481≤i) (hu : i<1609) : rowCheck i=true := by
  by_cases hc : i<1545
  · exact at_row (by omega) (by omega) rows_1481_64
  · exact at_row (by omega) (by omega) rows_1545_64

private theorem segment_1353_1609 (i : Nat) (hl : 1353≤i) (hu : i<1609) : rowCheck i=true := by
  by_cases hc : i<1481
  · exact segment_1353_1481 i (by omega) (by omega)
  · exact segment_1481_1609 i (by omega) (by omega)

private theorem segment_1609_1737 (i : Nat) (hl : 1609≤i) (hu : i<1737) : rowCheck i=true := by
  by_cases hc : i<1673
  · exact at_row (by omega) (by omega) rows_1609_64
  · exact at_row (by omega) (by omega) rows_1673_64

private theorem segment_1737_1865 (i : Nat) (hl : 1737≤i) (hu : i<1865) : rowCheck i=true := by
  by_cases hc : i<1801
  · exact at_row (by omega) (by omega) rows_1737_64
  · exact at_row (by omega) (by omega) rows_1801_64

private theorem segment_1609_1865 (i : Nat) (hl : 1609≤i) (hu : i<1865) : rowCheck i=true := by
  by_cases hc : i<1737
  · exact segment_1609_1737 i (by omega) (by omega)
  · exact segment_1737_1865 i (by omega) (by omega)

private theorem segment_1353_1865 (i : Nat) (hl : 1353≤i) (hu : i<1865) : rowCheck i=true := by
  by_cases hc : i<1609
  · exact segment_1353_1609 i (by omega) (by omega)
  · exact segment_1609_1865 i (by omega) (by omega)

private theorem segment_841_1865 (i : Nat) (hl : 841≤i) (hu : i<1865) : rowCheck i=true := by
  by_cases hc : i<1353
  · exact segment_841_1353 i (by omega) (by omega)
  · exact segment_1353_1865 i (by omega) (by omega)

private theorem segment_0_1865 (i : Nat) (hl : 0≤i) (hu : i<1865) : rowCheck i=true := by
  by_cases hc : i<841
  · exact segment_0_841 i (by omega) (by omega)
  · exact segment_841_1865 i (by omega) (by omega)

private theorem segment_1865_1993 (i : Nat) (hl : 1865≤i) (hu : i<1993) : rowCheck i=true := by
  by_cases hc : i<1929
  · exact at_row (by omega) (by omega) rows_1865_64
  · exact at_row (by omega) (by omega) rows_1929_64

private theorem segment_1993_2121 (i : Nat) (hl : 1993≤i) (hu : i<2121) : rowCheck i=true := by
  by_cases hc : i<2057
  · exact at_row (by omega) (by omega) rows_1993_64
  · exact at_row (by omega) (by omega) rows_2057_64

private theorem segment_1865_2121 (i : Nat) (hl : 1865≤i) (hu : i<2121) : rowCheck i=true := by
  by_cases hc : i<1993
  · exact segment_1865_1993 i (by omega) (by omega)
  · exact segment_1993_2121 i (by omega) (by omega)

private theorem segment_2121_2249 (i : Nat) (hl : 2121≤i) (hu : i<2249) : rowCheck i=true := by
  by_cases hc : i<2185
  · exact at_row (by omega) (by omega) rows_2121_64
  · exact at_row (by omega) (by omega) rows_2185_64

private theorem segment_2249_2377 (i : Nat) (hl : 2249≤i) (hu : i<2377) : rowCheck i=true := by
  by_cases hc : i<2313
  · exact at_row (by omega) (by omega) rows_2249_64
  · exact at_row (by omega) (by omega) rows_2313_64

private theorem segment_2121_2377 (i : Nat) (hl : 2121≤i) (hu : i<2377) : rowCheck i=true := by
  by_cases hc : i<2249
  · exact segment_2121_2249 i (by omega) (by omega)
  · exact segment_2249_2377 i (by omega) (by omega)

private theorem segment_1865_2377 (i : Nat) (hl : 1865≤i) (hu : i<2377) : rowCheck i=true := by
  by_cases hc : i<2121
  · exact segment_1865_2121 i (by omega) (by omega)
  · exact segment_2121_2377 i (by omega) (by omega)

private theorem segment_2377_2505 (i : Nat) (hl : 2377≤i) (hu : i<2505) : rowCheck i=true := by
  by_cases hc : i<2441
  · exact at_row (by omega) (by omega) rows_2377_64
  · exact at_row (by omega) (by omega) rows_2441_64

private theorem segment_2505_2633 (i : Nat) (hl : 2505≤i) (hu : i<2633) : rowCheck i=true := by
  by_cases hc : i<2569
  · exact at_row (by omega) (by omega) rows_2505_64
  · exact at_row (by omega) (by omega) rows_2569_64

private theorem segment_2377_2633 (i : Nat) (hl : 2377≤i) (hu : i<2633) : rowCheck i=true := by
  by_cases hc : i<2505
  · exact segment_2377_2505 i (by omega) (by omega)
  · exact segment_2505_2633 i (by omega) (by omega)

private theorem segment_2633_2761 (i : Nat) (hl : 2633≤i) (hu : i<2761) : rowCheck i=true := by
  by_cases hc : i<2697
  · exact at_row (by omega) (by omega) rows_2633_64
  · exact at_row (by omega) (by omega) rows_2697_64

private theorem segment_2761_2889 (i : Nat) (hl : 2761≤i) (hu : i<2889) : rowCheck i=true := by
  by_cases hc : i<2825
  · exact at_row (by omega) (by omega) rows_2761_64
  · exact at_row (by omega) (by omega) rows_2825_64

private theorem segment_2633_2889 (i : Nat) (hl : 2633≤i) (hu : i<2889) : rowCheck i=true := by
  by_cases hc : i<2761
  · exact segment_2633_2761 i (by omega) (by omega)
  · exact segment_2761_2889 i (by omega) (by omega)

private theorem segment_2377_2889 (i : Nat) (hl : 2377≤i) (hu : i<2889) : rowCheck i=true := by
  by_cases hc : i<2633
  · exact segment_2377_2633 i (by omega) (by omega)
  · exact segment_2633_2889 i (by omega) (by omega)

private theorem segment_1865_2889 (i : Nat) (hl : 1865≤i) (hu : i<2889) : rowCheck i=true := by
  by_cases hc : i<2377
  · exact segment_1865_2377 i (by omega) (by omega)
  · exact segment_2377_2889 i (by omega) (by omega)

private theorem segment_2889_3017 (i : Nat) (hl : 2889≤i) (hu : i<3017) : rowCheck i=true := by
  by_cases hc : i<2953
  · exact at_row (by omega) (by omega) rows_2889_64
  · exact at_row (by omega) (by omega) rows_2953_64

private theorem segment_3017_3145 (i : Nat) (hl : 3017≤i) (hu : i<3145) : rowCheck i=true := by
  by_cases hc : i<3081
  · exact at_row (by omega) (by omega) rows_3017_64
  · exact at_row (by omega) (by omega) rows_3081_64

private theorem segment_2889_3145 (i : Nat) (hl : 2889≤i) (hu : i<3145) : rowCheck i=true := by
  by_cases hc : i<3017
  · exact segment_2889_3017 i (by omega) (by omega)
  · exact segment_3017_3145 i (by omega) (by omega)

private theorem segment_3145_3273 (i : Nat) (hl : 3145≤i) (hu : i<3273) : rowCheck i=true := by
  by_cases hc : i<3209
  · exact at_row (by omega) (by omega) rows_3145_64
  · exact at_row (by omega) (by omega) rows_3209_64

private theorem segment_3273_3401 (i : Nat) (hl : 3273≤i) (hu : i<3401) : rowCheck i=true := by
  by_cases hc : i<3337
  · exact at_row (by omega) (by omega) rows_3273_64
  · exact at_row (by omega) (by omega) rows_3337_64

private theorem segment_3145_3401 (i : Nat) (hl : 3145≤i) (hu : i<3401) : rowCheck i=true := by
  by_cases hc : i<3273
  · exact segment_3145_3273 i (by omega) (by omega)
  · exact segment_3273_3401 i (by omega) (by omega)

private theorem segment_2889_3401 (i : Nat) (hl : 2889≤i) (hu : i<3401) : rowCheck i=true := by
  by_cases hc : i<3145
  · exact segment_2889_3145 i (by omega) (by omega)
  · exact segment_3145_3401 i (by omega) (by omega)

private theorem segment_3401_3529 (i : Nat) (hl : 3401≤i) (hu : i<3529) : rowCheck i=true := by
  by_cases hc : i<3465
  · exact at_row (by omega) (by omega) rows_3401_64
  · exact at_row (by omega) (by omega) rows_3465_64

private theorem segment_3529_3657 (i : Nat) (hl : 3529≤i) (hu : i<3657) : rowCheck i=true := by
  by_cases hc : i<3593
  · exact at_row (by omega) (by omega) rows_3529_64
  · exact at_row (by omega) (by omega) rows_3593_64

private theorem segment_3401_3657 (i : Nat) (hl : 3401≤i) (hu : i<3657) : rowCheck i=true := by
  by_cases hc : i<3529
  · exact segment_3401_3529 i (by omega) (by omega)
  · exact segment_3529_3657 i (by omega) (by omega)

private theorem segment_3657_3785 (i : Nat) (hl : 3657≤i) (hu : i<3785) : rowCheck i=true := by
  by_cases hc : i<3721
  · exact at_row (by omega) (by omega) rows_3657_64
  · exact at_row (by omega) (by omega) rows_3721_64

private theorem segment_3785_3913 (i : Nat) (hl : 3785≤i) (hu : i<3913) : rowCheck i=true := by
  by_cases hc : i<3849
  · exact at_row (by omega) (by omega) rows_3785_64
  · exact at_row (by omega) (by omega) rows_3849_64

private theorem segment_3657_3913 (i : Nat) (hl : 3657≤i) (hu : i<3913) : rowCheck i=true := by
  by_cases hc : i<3785
  · exact segment_3657_3785 i (by omega) (by omega)
  · exact segment_3785_3913 i (by omega) (by omega)

private theorem segment_3401_3913 (i : Nat) (hl : 3401≤i) (hu : i<3913) : rowCheck i=true := by
  by_cases hc : i<3657
  · exact segment_3401_3657 i (by omega) (by omega)
  · exact segment_3657_3913 i (by omega) (by omega)

private theorem segment_2889_3913 (i : Nat) (hl : 2889≤i) (hu : i<3913) : rowCheck i=true := by
  by_cases hc : i<3401
  · exact segment_2889_3401 i (by omega) (by omega)
  · exact segment_3401_3913 i (by omega) (by omega)

private theorem segment_1865_3913 (i : Nat) (hl : 1865≤i) (hu : i<3913) : rowCheck i=true := by
  by_cases hc : i<2889
  · exact segment_1865_2889 i (by omega) (by omega)
  · exact segment_2889_3913 i (by omega) (by omega)

private theorem segment_0_3913 (i : Nat) (hl : 0≤i) (hu : i<3913) : rowCheck i=true := by
  by_cases hc : i<1865
  · exact segment_0_1865 i (by omega) (by omega)
  · exact segment_1865_3913 i (by omega) (by omega)

private theorem segment_3913_4041 (i : Nat) (hl : 3913≤i) (hu : i<4041) : rowCheck i=true := by
  by_cases hc : i<3977
  · exact at_row (by omega) (by omega) rows_3913_64
  · exact at_row (by omega) (by omega) rows_3977_64

private theorem segment_4041_4169 (i : Nat) (hl : 4041≤i) (hu : i<4169) : rowCheck i=true := by
  by_cases hc : i<4105
  · exact at_row (by omega) (by omega) rows_4041_64
  · exact at_row (by omega) (by omega) rows_4105_64

private theorem segment_3913_4169 (i : Nat) (hl : 3913≤i) (hu : i<4169) : rowCheck i=true := by
  by_cases hc : i<4041
  · exact segment_3913_4041 i (by omega) (by omega)
  · exact segment_4041_4169 i (by omega) (by omega)

private theorem segment_4169_4297 (i : Nat) (hl : 4169≤i) (hu : i<4297) : rowCheck i=true := by
  by_cases hc : i<4233
  · exact at_row (by omega) (by omega) rows_4169_64
  · exact at_row (by omega) (by omega) rows_4233_64

private theorem segment_4297_4425 (i : Nat) (hl : 4297≤i) (hu : i<4425) : rowCheck i=true := by
  by_cases hc : i<4361
  · exact at_row (by omega) (by omega) rows_4297_64
  · exact at_row (by omega) (by omega) rows_4361_64

private theorem segment_4169_4425 (i : Nat) (hl : 4169≤i) (hu : i<4425) : rowCheck i=true := by
  by_cases hc : i<4297
  · exact segment_4169_4297 i (by omega) (by omega)
  · exact segment_4297_4425 i (by omega) (by omega)

private theorem segment_3913_4425 (i : Nat) (hl : 3913≤i) (hu : i<4425) : rowCheck i=true := by
  by_cases hc : i<4169
  · exact segment_3913_4169 i (by omega) (by omega)
  · exact segment_4169_4425 i (by omega) (by omega)

private theorem segment_4425_4553 (i : Nat) (hl : 4425≤i) (hu : i<4553) : rowCheck i=true := by
  by_cases hc : i<4489
  · exact at_row (by omega) (by omega) rows_4425_64
  · exact at_row (by omega) (by omega) rows_4489_64

private theorem segment_4553_4681 (i : Nat) (hl : 4553≤i) (hu : i<4681) : rowCheck i=true := by
  by_cases hc : i<4617
  · exact at_row (by omega) (by omega) rows_4553_64
  · exact at_row (by omega) (by omega) rows_4617_64

private theorem segment_4425_4681 (i : Nat) (hl : 4425≤i) (hu : i<4681) : rowCheck i=true := by
  by_cases hc : i<4553
  · exact segment_4425_4553 i (by omega) (by omega)
  · exact segment_4553_4681 i (by omega) (by omega)

private theorem segment_4681_4809 (i : Nat) (hl : 4681≤i) (hu : i<4809) : rowCheck i=true := by
  by_cases hc : i<4745
  · exact at_row (by omega) (by omega) rows_4681_64
  · exact at_row (by omega) (by omega) rows_4745_64

private theorem segment_4809_4937 (i : Nat) (hl : 4809≤i) (hu : i<4937) : rowCheck i=true := by
  by_cases hc : i<4873
  · exact at_row (by omega) (by omega) rows_4809_64
  · exact at_row (by omega) (by omega) rows_4873_64

private theorem segment_4681_4937 (i : Nat) (hl : 4681≤i) (hu : i<4937) : rowCheck i=true := by
  by_cases hc : i<4809
  · exact segment_4681_4809 i (by omega) (by omega)
  · exact segment_4809_4937 i (by omega) (by omega)

private theorem segment_4425_4937 (i : Nat) (hl : 4425≤i) (hu : i<4937) : rowCheck i=true := by
  by_cases hc : i<4681
  · exact segment_4425_4681 i (by omega) (by omega)
  · exact segment_4681_4937 i (by omega) (by omega)

private theorem segment_3913_4937 (i : Nat) (hl : 3913≤i) (hu : i<4937) : rowCheck i=true := by
  by_cases hc : i<4425
  · exact segment_3913_4425 i (by omega) (by omega)
  · exact segment_4425_4937 i (by omega) (by omega)

private theorem segment_4937_5065 (i : Nat) (hl : 4937≤i) (hu : i<5065) : rowCheck i=true := by
  by_cases hc : i<5001
  · exact at_row (by omega) (by omega) rows_4937_64
  · exact at_row (by omega) (by omega) rows_5001_64

private theorem segment_5065_5193 (i : Nat) (hl : 5065≤i) (hu : i<5193) : rowCheck i=true := by
  by_cases hc : i<5129
  · exact at_row (by omega) (by omega) rows_5065_64
  · exact at_row (by omega) (by omega) rows_5129_64

private theorem segment_4937_5193 (i : Nat) (hl : 4937≤i) (hu : i<5193) : rowCheck i=true := by
  by_cases hc : i<5065
  · exact segment_4937_5065 i (by omega) (by omega)
  · exact segment_5065_5193 i (by omega) (by omega)

private theorem segment_5193_5321 (i : Nat) (hl : 5193≤i) (hu : i<5321) : rowCheck i=true := by
  by_cases hc : i<5257
  · exact at_row (by omega) (by omega) rows_5193_64
  · exact at_row (by omega) (by omega) rows_5257_64

private theorem segment_5321_5449 (i : Nat) (hl : 5321≤i) (hu : i<5449) : rowCheck i=true := by
  by_cases hc : i<5385
  · exact at_row (by omega) (by omega) rows_5321_64
  · exact at_row (by omega) (by omega) rows_5385_64

private theorem segment_5193_5449 (i : Nat) (hl : 5193≤i) (hu : i<5449) : rowCheck i=true := by
  by_cases hc : i<5321
  · exact segment_5193_5321 i (by omega) (by omega)
  · exact segment_5321_5449 i (by omega) (by omega)

private theorem segment_4937_5449 (i : Nat) (hl : 4937≤i) (hu : i<5449) : rowCheck i=true := by
  by_cases hc : i<5193
  · exact segment_4937_5193 i (by omega) (by omega)
  · exact segment_5193_5449 i (by omega) (by omega)

private theorem segment_5449_5577 (i : Nat) (hl : 5449≤i) (hu : i<5577) : rowCheck i=true := by
  by_cases hc : i<5513
  · exact at_row (by omega) (by omega) rows_5449_64
  · exact at_row (by omega) (by omega) rows_5513_64

private theorem segment_5577_5705 (i : Nat) (hl : 5577≤i) (hu : i<5705) : rowCheck i=true := by
  by_cases hc : i<5641
  · exact at_row (by omega) (by omega) rows_5577_64
  · exact at_row (by omega) (by omega) rows_5641_64

private theorem segment_5449_5705 (i : Nat) (hl : 5449≤i) (hu : i<5705) : rowCheck i=true := by
  by_cases hc : i<5577
  · exact segment_5449_5577 i (by omega) (by omega)
  · exact segment_5577_5705 i (by omega) (by omega)

private theorem segment_5705_5833 (i : Nat) (hl : 5705≤i) (hu : i<5833) : rowCheck i=true := by
  by_cases hc : i<5769
  · exact at_row (by omega) (by omega) rows_5705_64
  · exact at_row (by omega) (by omega) rows_5769_64

private theorem segment_5833_5961 (i : Nat) (hl : 5833≤i) (hu : i<5961) : rowCheck i=true := by
  by_cases hc : i<5897
  · exact at_row (by omega) (by omega) rows_5833_64
  · exact at_row (by omega) (by omega) rows_5897_64

private theorem segment_5705_5961 (i : Nat) (hl : 5705≤i) (hu : i<5961) : rowCheck i=true := by
  by_cases hc : i<5833
  · exact segment_5705_5833 i (by omega) (by omega)
  · exact segment_5833_5961 i (by omega) (by omega)

private theorem segment_5449_5961 (i : Nat) (hl : 5449≤i) (hu : i<5961) : rowCheck i=true := by
  by_cases hc : i<5705
  · exact segment_5449_5705 i (by omega) (by omega)
  · exact segment_5705_5961 i (by omega) (by omega)

private theorem segment_4937_5961 (i : Nat) (hl : 4937≤i) (hu : i<5961) : rowCheck i=true := by
  by_cases hc : i<5449
  · exact segment_4937_5449 i (by omega) (by omega)
  · exact segment_5449_5961 i (by omega) (by omega)

private theorem segment_3913_5961 (i : Nat) (hl : 3913≤i) (hu : i<5961) : rowCheck i=true := by
  by_cases hc : i<4937
  · exact segment_3913_4937 i (by omega) (by omega)
  · exact segment_4937_5961 i (by omega) (by omega)

private theorem segment_5961_6089 (i : Nat) (hl : 5961≤i) (hu : i<6089) : rowCheck i=true := by
  by_cases hc : i<6025
  · exact at_row (by omega) (by omega) rows_5961_64
  · exact at_row (by omega) (by omega) rows_6025_64

private theorem segment_6089_6217 (i : Nat) (hl : 6089≤i) (hu : i<6217) : rowCheck i=true := by
  by_cases hc : i<6153
  · exact at_row (by omega) (by omega) rows_6089_64
  · exact at_row (by omega) (by omega) rows_6153_64

private theorem segment_5961_6217 (i : Nat) (hl : 5961≤i) (hu : i<6217) : rowCheck i=true := by
  by_cases hc : i<6089
  · exact segment_5961_6089 i (by omega) (by omega)
  · exact segment_6089_6217 i (by omega) (by omega)

private theorem segment_6217_6345 (i : Nat) (hl : 6217≤i) (hu : i<6345) : rowCheck i=true := by
  by_cases hc : i<6281
  · exact at_row (by omega) (by omega) rows_6217_64
  · exact at_row (by omega) (by omega) rows_6281_64

private theorem segment_6345_6473 (i : Nat) (hl : 6345≤i) (hu : i<6473) : rowCheck i=true := by
  by_cases hc : i<6409
  · exact at_row (by omega) (by omega) rows_6345_64
  · exact at_row (by omega) (by omega) rows_6409_64

private theorem segment_6217_6473 (i : Nat) (hl : 6217≤i) (hu : i<6473) : rowCheck i=true := by
  by_cases hc : i<6345
  · exact segment_6217_6345 i (by omega) (by omega)
  · exact segment_6345_6473 i (by omega) (by omega)

private theorem segment_5961_6473 (i : Nat) (hl : 5961≤i) (hu : i<6473) : rowCheck i=true := by
  by_cases hc : i<6217
  · exact segment_5961_6217 i (by omega) (by omega)
  · exact segment_6217_6473 i (by omega) (by omega)

private theorem segment_6473_6601 (i : Nat) (hl : 6473≤i) (hu : i<6601) : rowCheck i=true := by
  by_cases hc : i<6537
  · exact at_row (by omega) (by omega) rows_6473_64
  · exact at_row (by omega) (by omega) rows_6537_64

private theorem segment_6601_6729 (i : Nat) (hl : 6601≤i) (hu : i<6729) : rowCheck i=true := by
  by_cases hc : i<6665
  · exact at_row (by omega) (by omega) rows_6601_64
  · exact at_row (by omega) (by omega) rows_6665_64

private theorem segment_6473_6729 (i : Nat) (hl : 6473≤i) (hu : i<6729) : rowCheck i=true := by
  by_cases hc : i<6601
  · exact segment_6473_6601 i (by omega) (by omega)
  · exact segment_6601_6729 i (by omega) (by omega)

private theorem segment_6729_6857 (i : Nat) (hl : 6729≤i) (hu : i<6857) : rowCheck i=true := by
  by_cases hc : i<6793
  · exact at_row (by omega) (by omega) rows_6729_64
  · exact at_row (by omega) (by omega) rows_6793_64

private theorem segment_6857_6985 (i : Nat) (hl : 6857≤i) (hu : i<6985) : rowCheck i=true := by
  by_cases hc : i<6921
  · exact at_row (by omega) (by omega) rows_6857_64
  · exact at_row (by omega) (by omega) rows_6921_64

private theorem segment_6729_6985 (i : Nat) (hl : 6729≤i) (hu : i<6985) : rowCheck i=true := by
  by_cases hc : i<6857
  · exact segment_6729_6857 i (by omega) (by omega)
  · exact segment_6857_6985 i (by omega) (by omega)

private theorem segment_6473_6985 (i : Nat) (hl : 6473≤i) (hu : i<6985) : rowCheck i=true := by
  by_cases hc : i<6729
  · exact segment_6473_6729 i (by omega) (by omega)
  · exact segment_6729_6985 i (by omega) (by omega)

private theorem segment_5961_6985 (i : Nat) (hl : 5961≤i) (hu : i<6985) : rowCheck i=true := by
  by_cases hc : i<6473
  · exact segment_5961_6473 i (by omega) (by omega)
  · exact segment_6473_6985 i (by omega) (by omega)

private theorem segment_6985_7113 (i : Nat) (hl : 6985≤i) (hu : i<7113) : rowCheck i=true := by
  by_cases hc : i<7049
  · exact at_row (by omega) (by omega) rows_6985_64
  · exact at_row (by omega) (by omega) rows_7049_64

private theorem segment_7113_7241 (i : Nat) (hl : 7113≤i) (hu : i<7241) : rowCheck i=true := by
  by_cases hc : i<7177
  · exact at_row (by omega) (by omega) rows_7113_64
  · exact at_row (by omega) (by omega) rows_7177_64

private theorem segment_6985_7241 (i : Nat) (hl : 6985≤i) (hu : i<7241) : rowCheck i=true := by
  by_cases hc : i<7113
  · exact segment_6985_7113 i (by omega) (by omega)
  · exact segment_7113_7241 i (by omega) (by omega)

private theorem segment_7241_7369 (i : Nat) (hl : 7241≤i) (hu : i<7369) : rowCheck i=true := by
  by_cases hc : i<7305
  · exact at_row (by omega) (by omega) rows_7241_64
  · exact at_row (by omega) (by omega) rows_7305_64

private theorem segment_7369_7497 (i : Nat) (hl : 7369≤i) (hu : i<7497) : rowCheck i=true := by
  by_cases hc : i<7433
  · exact at_row (by omega) (by omega) rows_7369_64
  · exact at_row (by omega) (by omega) rows_7433_64

private theorem segment_7241_7497 (i : Nat) (hl : 7241≤i) (hu : i<7497) : rowCheck i=true := by
  by_cases hc : i<7369
  · exact segment_7241_7369 i (by omega) (by omega)
  · exact segment_7369_7497 i (by omega) (by omega)

private theorem segment_6985_7497 (i : Nat) (hl : 6985≤i) (hu : i<7497) : rowCheck i=true := by
  by_cases hc : i<7241
  · exact segment_6985_7241 i (by omega) (by omega)
  · exact segment_7241_7497 i (by omega) (by omega)

private theorem segment_7497_7625 (i : Nat) (hl : 7497≤i) (hu : i<7625) : rowCheck i=true := by
  by_cases hc : i<7561
  · exact at_row (by omega) (by omega) rows_7497_64
  · exact at_row (by omega) (by omega) rows_7561_64

private theorem segment_7625_7753 (i : Nat) (hl : 7625≤i) (hu : i<7753) : rowCheck i=true := by
  by_cases hc : i<7689
  · exact at_row (by omega) (by omega) rows_7625_64
  · exact at_row (by omega) (by omega) rows_7689_64

private theorem segment_7497_7753 (i : Nat) (hl : 7497≤i) (hu : i<7753) : rowCheck i=true := by
  by_cases hc : i<7625
  · exact segment_7497_7625 i (by omega) (by omega)
  · exact segment_7625_7753 i (by omega) (by omega)

private theorem segment_7753_7881 (i : Nat) (hl : 7753≤i) (hu : i<7881) : rowCheck i=true := by
  by_cases hc : i<7817
  · exact at_row (by omega) (by omega) rows_7753_64
  · exact at_row (by omega) (by omega) rows_7817_64

private theorem segment_7881_7977 (i : Nat) (hl : 7881≤i) (hu : i<7977) : rowCheck i=true := by
  by_cases hc : i<7945
  · exact at_row (by omega) (by omega) rows_7881_64
  · exact at_row (by omega) (by omega) rows_7945_32

private theorem segment_7753_7977 (i : Nat) (hl : 7753≤i) (hu : i<7977) : rowCheck i=true := by
  by_cases hc : i<7881
  · exact segment_7753_7881 i (by omega) (by omega)
  · exact segment_7881_7977 i (by omega) (by omega)

private theorem segment_7497_7977 (i : Nat) (hl : 7497≤i) (hu : i<7977) : rowCheck i=true := by
  by_cases hc : i<7753
  · exact segment_7497_7753 i (by omega) (by omega)
  · exact segment_7753_7977 i (by omega) (by omega)

private theorem segment_6985_7977 (i : Nat) (hl : 6985≤i) (hu : i<7977) : rowCheck i=true := by
  by_cases hc : i<7497
  · exact segment_6985_7497 i (by omega) (by omega)
  · exact segment_7497_7977 i (by omega) (by omega)

private theorem segment_5961_7977 (i : Nat) (hl : 5961≤i) (hu : i<7977) : rowCheck i=true := by
  by_cases hc : i<6985
  · exact segment_5961_6985 i (by omega) (by omega)
  · exact segment_6985_7977 i (by omega) (by omega)

private theorem segment_3913_7977 (i : Nat) (hl : 3913≤i) (hu : i<7977) : rowCheck i=true := by
  by_cases hc : i<5961
  · exact segment_3913_5961 i (by omega) (by omega)
  · exact segment_5961_7977 i (by omega) (by omega)

private theorem segment_0_7977 (i : Nat) (hl : 0≤i) (hu : i<7977) : rowCheck i=true := by
  by_cases hc : i<3913
  · exact segment_0_3913 i (by omega) (by omega)
  · exact segment_3913_7977 i (by omega) (by omega)

theorem mixed_row_checked (i k : Nat) (hi : i<7977) (hk : k<5) : oneCheck i k=true := by
  have h : rowCheck i=true := segment_0_7977 i (by omega) (by omega)
  exact List.all_eq_true.mp h k (by simp; omega)

#print axioms mixed_row_checked
end ConvexUnfolding.SectionK.MixedFaces
