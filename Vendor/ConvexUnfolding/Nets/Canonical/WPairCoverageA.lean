module

public import ConvexUnfolding.Nets.Canonical.WPairSweepACheck0
public import ConvexUnfolding.Nets.Canonical.WPairSweepACheck1
public import ConvexUnfolding.Nets.Canonical.WPairSweepACheck2
public import ConvexUnfolding.Nets.Canonical.WPairSweepACheck3
public import ConvexUnfolding.Nets.Canonical.WPairSweepACheck4

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Sweep witnesses for the fixed canonical W layout

Each packed row contains sixteen axis-or-core codes per word. The checking
proof also validates the sort permutation and each of the bounding boxes.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.IdentCore
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem wSweepA_certificate (i : Nat) (hi : i<1750) :
    wOrdered fcA FastSweep.sweep 1750 i=true ∧ wNearRow fcA FastSweep.sweep coreA 21839 i=true := by
  by_cases h0 : i<64
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked0 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h1 : i<128
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked1 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h2 : i<192
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked2 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h3 : i<256
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked3 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h4 : i<320
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked4 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h5 : i<384
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked5 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h6 : i<448
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked6 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h7 : i<512
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked7 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h8 : i<576
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked8 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h9 : i<640
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked9 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h10 : i<704
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked10 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h11 : i<768
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked11 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h12 : i<832
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked12 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h13 : i<896
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked13 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h14 : i<960
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked14 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h15 : i<1024
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked15 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h16 : i<1088
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked16 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h17 : i<1152
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked17 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h18 : i<1216
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked18 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h19 : i<1280
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked19 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h20 : i<1344
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked20 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h21 : i<1408
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked21 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h22 : i<1472
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked22 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h23 : i<1536
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked23 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h24 : i<1600
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked24 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h25 : i<1664
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked25 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h26 : i<1728
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked26 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  by_cases h27 : i<1750
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepAChecked27 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  omega

theorem w_pair_coverage_a (a b : Nat) (ha : a<1750) (hb : b<1750) (hne : a≠b) :
    WCovered fcA coreA 21839 a b :=
  w_sweep_complete fcA FastSweep.sweep coreA 1750 21839 (fun i hi => (wSweepA_certificate i hi).1)
    (fun i hi => (wSweepA_certificate i hi).2) a b ha hb hne

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_pair_coverage_a
