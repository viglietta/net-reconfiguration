module

public import ConvexUnfolding.Nets.Canonical.WPairSweepBCheck0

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

theorem wSweepB_certificate (i : Nat) (hi : i<49) :
    wOrdered fcB wSweepB 49 i=true ∧ wNearRow fcB wSweepB coreB 363 i=true := by
  by_cases h0 : i<49
  · exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wSweepBChecked0 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  omega

theorem w_pair_coverage_b (a b : Nat) (ha : a<49) (hb : b<49) (hne : a≠b) :
    WCovered fcB coreB 363 a b :=
  w_sweep_complete fcB wSweepB coreB 49 363 (fun i hi => (wSweepB_certificate i hi).1)
    (fun i hi => (wSweepB_certificate i hi).2) a b ha hb hne

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_pair_coverage_b
