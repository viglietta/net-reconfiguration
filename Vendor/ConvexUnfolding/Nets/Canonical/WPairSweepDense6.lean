module
public import ConvexUnfolding.Nets.Canonical.WFastSweepFast
public import ConvexUnfolding.Nets.Canonical.WFastNearPilot
public import ConvexUnfolding.Nets.Canonical.WSweepRowFast
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Finite sweep comparisons are grouped by their number of nearby rank pairs. -/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.IdentCore
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem interval384 : (List.range' 384 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 384 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval394 : (List.range' 394 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 394 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval404 : (List.range' 404 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 404 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval414 : (List.range' 414 6).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 414 6 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval420 : (List.range' 420 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 420 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval430 : (List.range' 430 10).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 430 10 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

private theorem interval440 : (List.range' 440 8).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 440 8 (by decide)
  rw [← FastSweep.sweepF_eq, ← SweepFast.rowF_eq, ← SweepFast.nearF_eq]; decide +kernel

theorem wSweepAChecked6 : (List.range' 384 64).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range'_1.mp hi
  by_cases bound : i<394
  · exact List.all_eq_true.mp interval384 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<404
  · exact List.all_eq_true.mp interval394 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<414
  · exact List.all_eq_true.mp interval404 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<420
  · exact List.all_eq_true.mp interval414 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<430
  · exact List.all_eq_true.mp interval420 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases bound : i<440
  · exact List.all_eq_true.mp interval430 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp interval440 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end
end ConvexUnfolding.SectionJ.Canonical
