module

public import ConvexUnfolding.Nets.Canonical.WPairSweepBData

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

theorem wSweepBChecked0 : (List.range' 0 49).all (fun i =>
    wOrdered fcB wSweepB 49 i && wNearRow fcB wSweepB coreB 363 i)=true := by decide +kernel


end
end ConvexUnfolding.SectionJ.Canonical
