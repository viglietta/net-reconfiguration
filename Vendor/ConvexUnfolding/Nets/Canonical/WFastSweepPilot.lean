module
public import ConvexUnfolding.Nets.Canonical.WFastSweepData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0. -/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.FastSweep
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.IdentCore
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem firstBand : (List.range' 0 64).all (fun i =>
  wOrdered fcA sweep 1750 i && wNearRow fcA sweep coreA 21839 i)=true := by decide +kernel

end
end ConvexUnfolding.SectionJ.Canonical.FastSweep
