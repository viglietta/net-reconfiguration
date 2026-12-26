module
public import ConvexUnfolding.Nets.Canonical.WFastSweepPilot
public import ConvexUnfolding.Nets.Canonical.WPairSweepDense1
public import ConvexUnfolding.Nets.Canonical.WPairSweepDense2
public import ConvexUnfolding.Nets.Canonical.WPairSweepDense3
public import ConvexUnfolding.Nets.Canonical.WPairSweepDense4
public import ConvexUnfolding.Nets.Canonical.WPairSweepDense5
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Finite sweep comparisons are grouped by their number of nearby rank pairs. -/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.IdentCore
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem wSweepAChecked0 : (List.range' 0 64).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := FastSweep.firstBand

end
end ConvexUnfolding.SectionJ.Canonical
